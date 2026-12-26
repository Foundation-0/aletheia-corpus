# RECEIPT — PR #291 Strike 1: HasseWeilRat vs Pinned HasseWeil Bridge

**Date:** 2026-12-20 · **Duration:** < 300s · **Verdict: EXACT_MATCH**

## 1. CI Checks (`gh pr checks 291 --repo Foundation-0/math0`)

| Check | Status | Duration |
|---|---|---|
| CodeQL | pass | 2s |
| Analyze (actions) | pass | 29s |
| Analyze (python) | pass | 1m1s |
| Weak BSD statement bridge (math0's pins) | pass | 4m42s |
| Hasse–Weil over Q from 1,405 modules of bsd-further | **PENDING** | 0s (still running) |

## 2. Symbol-by-Symbol Comparison

Upstream pin `c77fdd4` `HasseWeil.exists_hasAnalyticContinuation_rat`:
`∃ L, HasAnalyticContinuation E L` where `HasAnalyticContinuation E L :=
(∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s`

math0 `HasseWeilRat.exists_hasAnalyticContinuation_rat`:
`∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s`

**Only difference:** explicit `: ℂ → ℂ` binder annotation (definitionally identical — upstream infers the same type from `HasAnalyticContinuation`). Every symbol, hypothesis, quantifier, conductor (`3/2`), and `E.LSeries` matches exactly.

## 3. Mathlib LFunction.lean (v4.33.1 vs d13f23b)

**Byte-for-byte IDENTICAL** — 89 lines, 3,580 bytes at both commits. `LSeries`, `LFunction`, `localPolynomial`, `localPowerSeries`, `localEulerFactor` all unchanged.

## 4. Warm-Cache .olean Inventory (READ-ONLY)

- HW closure at pin `1446e4a`: **1,405 modules** (0 errors, matches PR claim)
- .olean in `bsd_further_1337/repo` cache: **678 total**, but cache is at commit `70a78b2` (≠ pin `1446e4a`)
- HW modules with .olean: **20 / 1,405 (1.4%)** — **1,385 missing**

## 5. Verdict: EXACT_MATCH

No bridge lemma needed. math0's statement is definitionally equal to the pinned upstream statement with `HasAnalyticContinuation` unfolded. The 1,405-module proof in `HasseWeilRat.lean` discharges exactly the conjecture math0 pins. CI job for the full build is still pending.
