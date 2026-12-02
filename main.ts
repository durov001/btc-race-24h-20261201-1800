// BTC Race 24h Range-Recovery Rider -- v5 (consultant fixes)
//
// Selective range-recovery with a runner, for make.fun btc-race-24h-20261201-1800.
// One to three campaigns per 24h window. Each campaign is a full-size long entered
// ONLY on a confirmed recovery structure -- failed breakdown, reclaim of support,
// higher low -- never on a plain "X% below high + bounce" (that trigger failed
// 3 of 3 times live in our earlier dip-hunter entries).
//
//   FLAT -> BREAKDOWN -> RECLAIMED -> IN1 -> IN2 -> FLAT
//                   \-> FAILED (reclaim failed; kill-switch watches here)
//
// Entry: tranche 1 (55% of equity) on the reclaim, when there is >=110 bps of
// room to the 3h high and the reclaim is STILL valid (close above the broken
// support with the bounce intact -- a failed reclaim is never bought, even
// though falling prices create more "room"). Tranche 2 (rest of cash) only
// after a second higher low confirms, and never while halted / kill-switched.
// Exit (runner-only, fix 8): there is no fixed partial target -- the +150 bps
// partial was incoherent with a 110 bps room filter (R < 1 on the base case),
// so the runner is the only exit. ONE live stop (fix 9): a single exitStop
// that starts at the structural stop (100 bps below the confirmed recovery
// low) and ratchets up monotonically (fix 11) -- max(structural stop,
// peak-200 bps, blended-entry+50 bps once peak gain reaches +150 bps). It
// never lowers, so no trade exits below breakeven once peak gain >= +150 bps.
// Reference price (fix 9): ALL gains and the breakeven floor are measured
// from the BLENDED entry -- the volume-weighted cost basis of the filled
// tranches (position cost / qty, fees included) -- except the tranche-2
// +20 bps gate, which is measured from the tranche-1 fill (the only entry
// that exists when it fires). The structural stop is anchored to the
// confirmed recovery low and never moves.
// Kill-switch: a failed reclaim followed by two consecutive 15-minute closes
// below the broken support disables new longs for the rest of the window; the
// monitor is retained across invested and post-exit states, so a stop-out no
// longer bypasses it, and if it fires while a position is open the position
// is flattened (fix 10). Halt after two stopped campaigns or 2.5% equity
// drawdown -- that is a NEW-RISK halt, not a hard drawdown cap: an exit loss
// realised at the next open can push realised drawdown past 2.5% before the
// latch sees it. Guardrail trade: one predeclared minimal ($10) completed
// round trip if no trade has filled by bar 1380, so a no-setup window still
// clears the >=1-trade guardrail; it is phase-independent when inventory is
// zero and retries rejections.
//
// Fill-confirmed state (fix 2): NO phase, flag or counter changes when an
// order is submitted -- only when its fill is confirmed in a later batch.
// A rejected buy leaves the bot in its pre-order state (it may retry while
// the setup stays valid); a rejected exit leaves the position managed and
// the exit is retried on the next bar while its condition holds. Pending
// orders are tracked by client_id against batch.fills and reconciled with
// the actual position (state.positions) before any transition.
//
// Deterministic: a pure function of the bars and hello. No clock, no environment,
// no randomness. Per-bar work is O(lookback) over a bounded close history.
//
// v5 parameters -- see work/builder/BACKTEST_REPORT.md for the rolling-window
// evidence (53 rolling 24h windows, Binance BTCUSDT 1m, aligned simulator):
// the v5 fixes are logic fixes, not a parameter sweep; room stays 110 bps and
// the trail distance stays 200 bps. Dev window (kit): the kit's local grade
// is the ground truth.

import { runBars } from './vendor/makefun-bars.ts';
import type { BarsState, Batch, OrderInput } from './vendor/makefun-bars.ts';

const SYMBOL = 'CBBTC';

// ---------------------------------------------------------------- parameters
const HI_LOOK = 180; // 3h reference high (bars)
const SUP_LOOK = 240; // support lookback (bars)
const MIN_HISTORY = 120; // arm once 2h of history exists (partial lookbacks before)
const DIP_BPS = 150; // arm: close >=1.5% below the 3h high
const RANGE_MIN_BPS = 120; // need a real range: 3h high vs 4h low >=1.2%
const BREAK_BPS = 30; // breakdown: close >=30 bps below prior support (decisive)
const BOUNCE_BPS = 50; // reclaim must bounce >=50 bps off the trough
const ROOM_BPS = 110; // tranche 1 needs >=110 bps room to the 3h high
const T1_BPS = 5500; // tranche 1: 55% of equity
const PULLBACK_BPS = 30; // pullback depth that defines a higher low
const HL_MARGIN_BPS = 10; // higher low must sit >=10 bps above the trough
const CONFIRM_BPS = 30; // close >=30 bps off the pullback low to confirm
const T2_GAIN_BPS = 20; // tranche 2 needs close >=20 bps above tranche-1 entry
// No partial-profit target: the runner is the only exit (fix 8). The +150 bps
// partial was incoherent with a 110 bps room filter (real risk ~170-180 bps
// to the structural stop vs +124 bps net banked: R ~ 0.70).
const TRAIL_WIDE_AT_BPS = 150; // breakeven floor activates once peak gain reaches this
const TRAIL_WIDE_BPS = 200; // trail distance from the peak for a proven move
const BREAKEVEN_FLOOR_BPS = 50; // once peak gain >= 150, the stop never sits below blended entry +50 bps
const STOP_BPS = 100; // hard stop below the confirmed recovery low
const MAX_CAMPAIGNS = 3;
const HALT_DD_BPS = 250; // halt new entries after 2.5% equity drawdown
const HALT_STOPS = 2; // halt after two stopped campaigns
const NO_ENTRY_AFTER = 1320; // no new campaigns after bar 1320
const GUARDRAIL_BAR = 1380; // guardrail trade fires at this scored bar
const GUARDRAIL_USD = 10; // guardrail trade size, USDC
const RECLAIM_TIMEOUT = 120; // bars before an unresolved structure resets
const MAX_SLIPPAGE_BPS = 300; // campaign orders (fills run ~21 bps at worst depth)
const GUARDRAIL_SLIPPAGE_BPS = 500;
const START_EQUITY_USD = 1000;

type Phase = 'FLAT' | 'BREAKDOWN' | 'RECLAIMED' | 'FAILED' | 'IN1' | 'IN2';

// ---------------------------------------------------------------- bot state
const closes: number[] = [];
let phase: Phase = 'FLAT';
let scoredBars = 0; // scored batches seen (excludes any warm-up)
let filledTrades = 0; // filled orders (the harness's own flattens excluded)
let campaigns = 0;
let stopped = 0;
let halted = false;
let kill = false;
let breakLevel = 0; // the broken support level of the current structure
let trough = 0; // lowest close of the breakdown
let troughBar = -1;
let reclaimBar = -1;
let below15 = 0; // consecutive 15m closes below the broken support
let entryPx = 0; // tranche-1 FILL price (cost basis per unit, fees included)
let blendPx = 0; // blended entry: position cost / qty over all filled tranches
let entryLow = 0; // confirmed recovery low (fixed at entry)
let peakPx = 0; // highest close since entry (runner anchor)
let postPeak = 0; // highest close since entry (tranche-2 tracking)
let postPull = 0; // lowest close since postPeak
let exitStop = 0; // the ONE live stop: structural stop ratcheted up only (fix 9/11)
let guardrailDone = false;
let guardrailPendingSell = false;
let guardrailQty = 0n; // qty filled by the guardrail buy (its sell targets this)
let peakEquity = START_EQUITY_USD;
// Kill-switch monitor (fix 4): armed on a failed reclaim and retained across
// invested / post-exit states until a fresh reclaim, a timeout, or kill.
let killLevel = 0; // broken support of the failed structure (0 = monitor idle)
let killTrough = 0; // trough of the failed structure (bounce reference)
let killArmBar = -1; // bar index where the monitor was armed
// Pending orders awaiting a fill verdict (fix 2): client_id -> order record.
// State changes only on confirmed fills; rejections roll the bot back to its
// pre-order state. At most one campaign order is in flight at a time (the
// state machine submits one order per bar, and a fill verdict arrives on the
// next bar), plus at most one guardrail order.
type PendingKind = 't1' | 't2' | 'exit' | 'kill' | 'guard-buy' | 'guard-sell';
interface PendingOrder {
  kind: PendingKind;
  decClose: number; // decision close of the bar that submitted the order
}
const pending = new Map<string, PendingOrder>();
let orderSeq = 0; // deterministic client_id counter (never reused in a run)

function bpsDiff(a: number, b: number): number {
  return ((a - b) / b) * 10000;
}

function sliceMax(from: number, to: number): number {
  let m = -Infinity;
  for (let i = from; i <= to; i++) if (closes[i]! > m) m = closes[i]!;
  return m;
}

function sliceMin(from: number, to: number): number {
  let m = Infinity;
  for (let i = from; i <= to; i++) if (closes[i]! < m) m = closes[i]!;
  return m;
}

// Blended entry (fix 9): the position's cost basis per unit, fees included,
// from state.positions (cost / qty). After tranche 1 it is the tranche-1 fill;
// after tranche 2 it is the volume-weighted average of both fills.
function blendEntryPx(state: BarsState): number {
  const pos = state.positions.get(SYMBOL);
  const sym = state.symbols.get(SYMBOL);
  if (pos === undefined || sym === undefined || pos.qty === 0n) return 0;
  return (Number(pos.cost) * 10 ** sym.qty_scale) / (Number(pos.qty) * 1e6);
}

function isPending(kind: PendingKind): boolean {
  for (const p of pending.values()) if (p.kind === kind) return true;
  return false;
}

function submitBuy(orders: OrderInput[], kind: PendingKind, notionUsd: number, slippageBps: number, decClose: number): void {
  const id = `${kind}-${++orderSeq}`;
  orders.push({
    side: 'buy',
    symbol: SYMBOL,
    notional_quote_units: BigInt(Math.floor(notionUsd * 1e6)),
    max_slippage_bps: slippageBps,
    client_id: id,
  });
  pending.set(id, { kind, decClose });
}

function submitSell(orders: OrderInput[], kind: PendingKind, qty: bigint, slippageBps: number, decClose: number): void {
  const id = `${kind}-${++orderSeq}`;
  orders.push({ side: 'sell', symbol: SYMBOL, qty, max_slippage_bps: slippageBps, client_id: id });
  pending.set(id, { kind, decClose });
}

// Arm the kill-switch monitor on a failed reclaim (fix 4). Re-arming with the
// same level keeps the consecutive-close count; a new structure resets it.
function armKillMonitor(level: number, troughPx: number, bar: number): void {
  if (level <= 0) return;
  if (killLevel !== level) below15 = 0;
  killLevel = level;
  killTrough = troughPx;
  killArmBar = bar;
}

// ---------------------------------------------------------------- the bot
await runBars({
  onBatch(state: BarsState, batch: Batch): OrderInput[] {
    // Reconcile this batch's fills against pending orders FIRST (fix 2).
    // No phase, flag or counter changed at submit time; it changes here, on a
    // confirmed fill. A rejection needs no rollback -- the bot is still in
    // its pre-order state and re-evaluates on the next bar. barIdx is the
    // index the current bar will take once its close is pushed.
    const barIdx = closes.length;
    for (const f of batch.fills) {
      if (f.status === 'filled' && !f.client_id.startsWith('_')) filledTrades++;
      const p = pending.get(f.client_id);
      if (p === undefined) continue; // harness closes, or not ours
      pending.delete(f.client_id);
      if (f.status === 'rejected') continue; // pre-order state stands; retry while valid
      const heldQty = state.positions.get(SYMBOL)?.qty ?? 0n;
      if (p.kind === 't1') {
        // Tranche 1 confirmed: the campaign exists now, priced off the real
        // fill (cost basis, fees included) -- not the decision close.
        entryPx = blendEntryPx(state);
        blendPx = entryPx;
        entryLow = trough;
        peakPx = entryPx;
        postPeak = entryPx;
        postPull = entryPx;
        exitStop = entryLow * (1 - STOP_BPS / 10000);
        phase = 'IN1';
        campaigns++;
      } else if (p.kind === 't2') {
        // Tranche 2 confirmed: re-anchor the runner to the add's decision
        // close (the trail measures from the highest close since the add)
        // and re-price the blend off the filled tranches.
        blendPx = blendEntryPx(state);
        peakPx = p.decClose;
        postPeak = p.decClose;
        postPull = p.decClose;
        phase = 'IN2';
      } else if (p.kind === 'exit' || p.kind === 'kill') {
        if (heldQty === 0n) {
          // A stop counts as "stopped" only when the exit fired at the
          // structural stop (the ratchet never lifted it above it); a trail
          // or kill exit does not spend the two-stop budget.
          const structuralExit = exitStop <= entryLow * (1 - STOP_BPS / 10000);
          if (p.kind === 'exit' && structuralExit) stopped++;
          phase = 'FLAT';
          // The reclaim failed under us (stop-out at the structural stop):
          // keep the kill-switch monitor armed across the exit (fix 4)
          // unless it is already watching this level. A trail exit is not
          // a failed reclaim -- the move ran and retraced -- so it does not
          // arm the monitor.
          if (p.kind === 'exit' && structuralExit) armKillMonitor(breakLevel, trough, barIdx);
        }
        // else: partial fill (not expected from this harness): stay invested;
        // the exit condition re-fires next bar for the remainder.
      } else if (p.kind === 'guard-buy') {
        guardrailDone = true;
        guardrailPendingSell = true;
        guardrailQty = BigInt(f.qty);
      } else if (p.kind === 'guard-sell') {
        if (heldQty === 0n) guardrailPendingSell = false;
      }
    }
    if (state.warmingUp) return [];

    const bar = batch.bars.find((b) => b.symbol === SYMBOL);
    if (bar === undefined) return []; // CBBTC absent this minute: no new close
    scoredBars++;
    const priceScale = state.symbols.get(SYMBOL)?.price_scale ?? 5;
    const c = Number(bar.c) / 10 ** priceScale;
    closes.push(c);
    const i = closes.length - 1;

    // Mark equity / drawdown at this close.
    const equity = Number(state.equity) / 1e6;
    if (equity > peakEquity) peakEquity = equity;

    // Drawdown halt (fix 3): latched EVERY scored bar, before any order
    // decision, in every phase -- an exit loss realised at the next open can
    // push drawdown through 2.5% while already FLAT. This halts NEW risk
    // only; it is not a hard drawdown cap.
    if (((peakEquity - equity) / START_EQUITY_USD) * 10000 >= HALT_DD_BPS) halted = true;
    if (stopped >= HALT_STOPS) halted = true;

    if (phase === 'IN1' || phase === 'IN2') {
      if (c > peakPx) peakPx = c;
    }
    if (phase === 'IN1') {
      if (c > postPeak) {
        postPeak = c;
        postPull = c;
      } else if (c < postPull) {
        postPull = c;
      }
    }

    const orders: OrderInput[] = [];
    if (i < MIN_HISTORY || scoredBars >= 1440) return orders;

    const hi = sliceMax(Math.max(0, i - HI_LOOK + 1), i);
    const lo = sliceMin(Math.max(0, i - SUP_LOOK + 1), i);
    const is15mClose = Math.floor(bar.t / 60000) % 15 === 0;

    // Kill-switch monitor (fix 4/10): retained across invested and post-exit
    // states, not just inside FAILED. Counts consecutive completed 15-minute
    // closes below the failed structure's broken support -- merely below it,
    // not 30 bps below it. A fresh reclaim repairs the failure; an
    // unresolved failure expires with the structure.
    if (killLevel > 0) {
      if (c > killLevel && bpsDiff(c, killTrough) >= BOUNCE_BPS) {
        killLevel = 0;
        below15 = 0;
      } else if (is15mClose) {
        if (c < killLevel) {
          below15++;
          if (below15 >= 2) {
            kill = true;
            if (phase === 'FAILED') phase = 'FLAT';
          }
        } else {
          below15 = 0;
        }
      }
      if (killLevel > 0 && i - killArmBar > RECLAIM_TIMEOUT) {
        killLevel = 0;
        below15 = 0;
      }
    }

    if (phase === 'FLAT') {
      // scoredBars counts bars seen (1-based here); Python's 0-based bar i
      // maps to scoredBars = i + 1, so "i <= 1320" is scoredBars <= 1321.
      if (!halted && !kill && campaigns < MAX_CAMPAIGNS && scoredBars <= NO_ENTRY_AFTER + 1) {
        const rangeBps = bpsDiff(hi, lo);
        const dipBps = bpsDiff(hi, c);
        if (rangeBps >= RANGE_MIN_BPS && dipBps >= DIP_BPS) {
          // Previous support: the low over the window ending 60 bars ago
          // (a level that held >=1h); early in the window, all history.
          const prevSup = sliceMin(Math.max(0, i - SUP_LOOK), Math.max(1, i - 59));
          if (c < prevSup * (1 - BREAK_BPS / 10000)) {
            phase = 'BREAKDOWN';
            breakLevel = prevSup;
            trough = c;
            troughBar = i;
            killLevel = 0; // a new structure supersedes any old failed one
            below15 = 0;
          }
        }
      }
    } else if (phase === 'BREAKDOWN') {
      if (c < trough) {
        trough = c;
        troughBar = i;
      }
      if (c > breakLevel && bpsDiff(c, trough) >= BOUNCE_BPS) {
        phase = 'RECLAIMED';
        reclaimBar = i;
        below15 = 0;
      }
      if (phase === 'BREAKDOWN' && i - troughBar > RECLAIM_TIMEOUT) phase = 'FLAT';
    } else if (phase === 'FAILED') {
      // Reclaim failed: the kill-switch monitor (above) counts the 15-minute
      // closes below the broken support. A fresh reclaim re-arms the
      // structure; otherwise it expires with the structure.
      if (c > breakLevel && bpsDiff(c, trough) >= BOUNCE_BPS) {
        phase = 'RECLAIMED';
        reclaimBar = i;
        below15 = 0;
        killLevel = 0; // the failure is repaired; the monitor stands down
      }
      if (phase === 'FAILED' && i - reclaimBar > RECLAIM_TIMEOUT) phase = 'FLAT';
    } else if (phase === 'RECLAIMED') {
      // Invalidation FIRST (fix 1): a failed or expired reclaim is never
      // bought. Falling prices create more "room", so the room check alone
      // would buy a dead reclaim.
      if (c < trough * (1 - BREAK_BPS / 10000)) {
        phase = 'FAILED'; // reclaim failed; the kill-switch monitor arms from here
        armKillMonitor(breakLevel, trough, i);
      } else if (i - reclaimBar > RECLAIM_TIMEOUT) {
        phase = 'FLAT';
      } else if (
        c > breakLevel && bpsDiff(c, trough) >= BOUNCE_BPS && // reclaim still valid NOW
        !halted && !kill && campaigns < MAX_CAMPAIGNS &&
        scoredBars <= NO_ENTRY_AFTER + 1 && bpsDiff(hi, c) >= ROOM_BPS &&
        !isPending('t1')
      ) {
        // Tranche 1 fires ON the reclaim, sized 55% -- but only with room to
        // the 3h high and only while the reclaim is still valid.
        const eq = equity;
        let notion = (eq * T1_BPS) / 10000;
        const cash = Number(state.cash) / 1e6;
        const room = Number(state.weightRoom(SYMBOL)) / 1e6;
        notion = Math.min(notion, cash, room);
        if (notion >= 1) {
          // Submit only: entry state is set when the fill confirms (fix 2).
          submitBuy(orders, 't1', notion, MAX_SLIPPAGE_BPS, c);
        }
      }
    } else if (phase === 'IN1' || phase === 'IN2') {
      // If no position is held here, the entry buy was rejected (e.g. a gap
      // over max slippage) or the harness flattened at end-of-data: abandon
      // the phantom campaign instead of running exit logic on an empty
      // position. (With fill-confirmed state a rejected T1 leaves phase at
      // RECLAIMED, so this is a belt-and-braces reconciliation.)
      const heldQty = state.positions.get(SYMBOL)?.qty ?? 0n;
      if (heldQty === 0n) {
        phase = 'FLAT';
      } else {
        // The reclaim has failed under us if price is back below the
        // recovery low: arm the kill-switch monitor (fix 4) even though the
        // hard stop has not fired yet. The failure threshold is the same as
        // the pre-entry one (30 bps below the trough), so a shallow dip
        // that merely tags the low does not arm it.
        if (c < entryLow * (1 - BREAK_BPS / 10000)) armKillMonitor(breakLevel, trough, i);
        // The ONE live stop (fix 9/11): the structural stop, ratcheted up
        // only -- max(structural, peak-200 bps, blended-entry+50 bps once
        // peak gain >= +150 bps). It never lowers, so no trade exits below
        // breakeven once peak gain >= +150 bps.
        const structuralStop = entryLow * (1 - STOP_BPS / 10000);
        let candidate = Math.max(structuralStop, peakPx * (1 - TRAIL_WIDE_BPS / 10000));
        if (blendPx > 0 && bpsDiff(peakPx, blendPx) >= TRAIL_WIDE_AT_BPS) {
          candidate = Math.max(candidate, blendPx * (1 + BREAKEVEN_FLOOR_BPS / 10000));
        }
        if (candidate > exitStop) exitStop = candidate;
        if (kill && !isPending('kill') && !isPending('exit')) {
          // Kill-switch fired while invested: flatten now (fix 10).
          submitSell(orders, 'kill', heldQty, MAX_SLIPPAGE_BPS, c);
        } else if (c < exitStop && !isPending('exit') && !isPending('kill')) {
          // Single live stop: structural stop, trail, or breakeven floor --
          // whichever the ratchet has reached. A rejected exit stays managed
          // and is retried next bar while the condition holds (fix 2).
          submitSell(orders, 'exit', heldQty, MAX_SLIPPAGE_BPS, c);
        } else if (
          phase === 'IN1' && !halted && !kill &&
          Number(state.cash) >= 1e6 &&
          (bpsDiff(postPeak, postPull) >= PULLBACK_BPS) &&
          postPull > entryLow * (1 + HL_MARGIN_BPS / 10000) &&
          c > postPull * (1 + CONFIRM_BPS / 10000) &&
          c >= entryPx * (1 + T2_GAIN_BPS / 10000) &&
          !isPending('t2')
        ) {
          // Tranche 2: a second higher low after entry -- the pullback held
          // above the recovery low and price recovered off it. Measured from
          // the tranche-1 fill (the only entry that exists when it fires);
          // never while halted or kill-switched (fix 3).
          const cash = Number(state.cash) / 1e6;
          const room = Number(state.weightRoom(SYMBOL)) / 1e6;
          const notion = Math.min(cash, room);
          if (notion >= 1) {
            // Submit only: IN2 + the re-anchored runner apply on fill (fix 2).
            submitBuy(orders, 't2', notion, MAX_SLIPPAGE_BPS, c);
          }
        }
      }
    }

    // Guardrail trade (fix 5): phase-independent when inventory is zero -- a
    // late unresolved FAILED structure no longer suppresses it -- and
    // fill-confirmed, so a rejected buy retries while bars remain and a
    // rejected sell retries while the position is held. The buy is capped at
    // scored bar 1438 so a filled buy always leaves a bar for the sell
    // (buy fills at 1439's open, sell submits at 1439, fills at 1440's open);
    // the harness end-flatten covers any sell that never gets a bar.
    const heldNow = state.positions.get(SYMBOL)?.qty ?? 0n;
    if (guardrailPendingSell) {
      if (heldNow === 0n) {
        guardrailPendingSell = false; // position flat: the guardrail units were sold with it
      } else if (
        phase !== 'IN1' && phase !== 'IN2' &&
        !isPending('guard-sell') && !isPending('exit') && !isPending('kill')
      ) {
        const sellQty = guardrailQty < heldNow ? guardrailQty : heldNow;
        if (sellQty > 0n) submitSell(orders, 'guard-sell', sellQty, GUARDRAIL_SLIPPAGE_BPS, c);
      }
    } else if (
      !guardrailDone && filledTrades === 0 && scoredBars > GUARDRAIL_BAR && scoredBars <= 1438 &&
      heldNow === 0n && pending.size === 0 && phase !== 'IN1' && phase !== 'IN2'
    ) {
      submitBuy(orders, 'guard-buy', GUARDRAIL_USD, GUARDRAIL_SLIPPAGE_BPS, c);
    }

    return orders;
  },
});
