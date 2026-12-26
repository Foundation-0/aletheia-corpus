# STRIKE 1 — HasseWeilRat vs Pinned formal-conjectures HasseWeil: Detailed Bridge Report

**Task:** Focused `math0#291` Strike 1 — statement bridge & CI check
**Date:** 2026-12-20
**Verdict: EXACT_MATCH**

---

## 1. Live PR #291 CI Checks

Command: `gh pr checks 291 --repo Foundation-0/math0`

| Check | Status | Duration | URL |
|---|---|---|---|
| CodeQL | pass | 2s | runs/156111652968 |
| Analyze (actions) | pass | 29s | runs/50593236360/job/156111536470 |
| Analyze (python) | pass | 1m1s | runs/50593236360/job/156111536791 |
| Weak BSD statement bridge (math0's pins) | pass | 4m42s | runs/50593236401/job/156111536627 |
| Hasse–Weil over Q from 1,405 modules of bsd-further | **pending** | 0s | runs/50593236401/job/156111536924 |

The `bridge` job (Weak BSD statement bridge) **passed** in 4m42s. The `hasse-weil` job (full 1,405-module build) was **still pending** at time of check — it had not started or not reported yet.

---

## 2. Symbol-by-Symbol Comparison

### 2.1 Upstream pinned statement (formal-conjectures @ `c77fdd4`)

File: `FormalConjectures/Wikipedia/HasseWeil.lean` (114 lines, fetched via `gh api`)

```lean
namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}

def HasAnalyticContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

@[category research solved, AMS 11 14]
theorem exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L, HasAnalyticContinuation E L := by
  sorry
```

### 2.2 math0's statement (PR #291)

File: `studies/bsd-further-transfers/hasse-weil/HasseWeilRat.lean` (78 lines)

```lean
namespace Math0.HasseWeilRat

public theorem exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s := by
  obtain ⟨A, hA, hp⟩ := RankCircuits.LT.modularity E inferInstance
  obtain ⟨L, hL, hseries, _⟩ := BSD.RADCOM.C09.Energy.Elliptic.continuation hA hp
  exact ⟨L, fun z => hL.1.analyticAt z, fun s hs => by
    rw [hseries s hs, WeierstrassCurve.LSeries, atlas_tune E A hp]⟩
```

### 2.3 Comparison Table

| # | Symbol / Component | Upstream (pinned) | math0 (PR #291) | Match? |
|---|---|---|---|---|
| 1 | Theorem name | `exists_hasAnalyticContinuation_rat` | `exists_hasAnalyticContinuation_rat` | YES |
| 2 | Curve binder | `(E : WeierstrassCurve ℚ)` | `(E : WeierstrassCurve ℚ)` | YES |
| 3 | Typeclass | `[E.IsElliptic]` | `[E.IsElliptic]` | YES |
| 4 | Existential | `∃ L, HasAnalyticContinuation E L` | `∃ L : ℂ → ℂ, ...` | YES* |
| 5 | Analyticity | `∀ z, AnalyticAt ℂ L z` | `∀ z, AnalyticAt ℂ L z` | YES |
| 6 | Convergence bound | `3 / 2 < s.re` | `3 / 2 < s.re` | YES |
| 7 | Series equality | `L s = E.LSeries s` | `L s = E.LSeries s` | YES |
| 8 | Quantifier over s | `∀ s : ℂ, ...` | `∀ s : ℂ, ...` | YES |
| 9 | `LSeries` definition | Mathlib `WeierstrassCurve.LSeries` | Mathlib `WeierstrassCurve.LSeries` | YES** |

\* The only syntactic difference: math0 writes `∃ L : ℂ → ℂ` with an explicit type annotation, while upstream writes `∃ L` and lets the type be inferred from `HasAnalyticContinuation E L` (which expects `L : ℂ → ℂ`). These are **definitionally identical** — the binder type is the same `ℂ → ℂ` in both cases. Unfolding upstream's `HasAnalyticContinuation E L` gives exactly `(∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s`, which is character-for-character what math0 writes.

\*\* `LFunction.lean` (which defines `LSeries`, `LFunction`, `localPolynomial`, `localPowerSeries`, `localEulerFactor`) is **byte-for-byte identical** (89 lines, 3,580 bytes) between Mathlib `v4.33.1` (math0/bridge pin) and Mathlib `d13f23b` (bsd-further pin). Verified by fetching both versions via `gh api` and running `diff`.

### 2.4 Conductor / Gamma factor / sign check

The Hasse–Weil conjecture over ℚ as stated by both parties concerns only the **analytic continuation** of the L-series. Neither statement includes:
- A conductor (the conjecture is about continuation, not the functional equation)
- A Gamma factor (no completed L-function appears)
- A sign (no functional equation is stated)

Both statements are purely: "there exists an entire function agreeing with `E.LSeries` on `Re(s) > 3/2`." The convergence bound `3/2` is identical in both.

---

## 3. Mathlib `LFunction.lean` Cross-Version Check

| Commit | Lines | Bytes | SHA (implied by diff) |
|---|---|---|---|
| `v4.33.1` (math0/bridge) | 89 | 3,580 | identical |
| `d13f23b` (bsd-further) | 89 | 3,580 | identical |

`diff` output: **no differences**. The file defines:
- `WeierstrassCurve.localPolynomial` — local polynomial at a discrete valuation ring
- `WeierstrassCurve.localPowerSeries` — inverse power series of the local polynomial
- `WeierstrassCurve.localEulerFactor` — arithmetic function from the power series
- `WeierstrassCurve.LFunction` — Euler product over height-one primes
- `WeierstrassCurve.LSeries` — `LSeries ((↑) ∘ W.LFunction) s`

All five definitions are unchanged between the two Mathlib commits. The README's claim ("byte-for-byte the same at both commits") is **confirmed**.

---

## 4. Warm-Cache .olean Inventory (STRICTLY READ-ONLY)

### 4.1 Module list derivation

Replicated `verify_pr291.py`'s exact import-closure algorithm (byte-level comment stripping, header-ends-at-first-non-import, `public`/`private`/`meta` modifiers, `import all` syntax) against the pinned bsd-further checkout at `1446e4a2e8e4e4ca21710aa47ace935c2db14e9f`.

**Result: 1,405 modules, 0 errors** — exactly matching the PR claim.

### 4.2 Cache state

| Metric | Value |
|---|---|
| HW modules at pin `1446e4a` | 1,405 |
| Total .olean in `bsd_further_1337/repo/.lake/build/lib/lean/` | 678 |
| Cache repo commit | `70a78b2925d32469550818a2f29574467ac3d6a2` (≠ pin `1446e4a`) |
| HW modules with .olean in cache | **20 / 1,405 (1.4%)** |
| HW modules missing .olean | **1,385** |

### 4.3 Critical caveat

The `bsd_further_1337/repo` checkout is at commit `70a78b2`, which is **different** from the pinned `1446e4a`. The 678 cached .olean files were built from a different source tree. Even the 20 that happen to share module names may have incompatible interfaces. **This cache cannot be used to avoid a fresh build of the 1,405 modules.**

---

## 5. Bridge Feasibility Verdict

### EXACT_MATCH

math0's `HasseWeilRat.exists_hasAnalyticContinuation_rat` is **definitionally equal** to the pinned upstream `HasseWeil.exists_hasAnalyticContinuation_rat` with the definition `HasAnalyticContinuation E L` unfolded. The only syntactic difference is an explicit `: ℂ → ℂ` type annotation on the existential binder, which does not change the type.

**No bridge lemma is needed.** The statement math0 proves is exactly the statement math0 pins.

### Why not BRIDGEABLE_EQUIV or STATEMENT_MISMATCH?

- **Not BRIDGEABLE_EQUIV:** No equivalence lemma is required because the statements are already definitionally identical after unfolding. There is no gap to bridge.
- **Not STATEMENT_MISMATCH:** Every symbol, type, hypothesis, quantifier, and constant matches. The `LSeries` definition beneath is byte-identical across both Mathlib pins.

### Verification status

Since the verdict is EXACT_MATCH (not BRIDGEABLE_EQUIV), no additional Lean verification of a bridge lemma is required. The existing `Check.lean` in the hasse-weil package already restates the theorem with Mathlib-only terms and checks axioms, and the CI `bridge` job passed in 4m42s. The `hasse-weil` CI job (full 1,405-module build) was still pending at time of check.

---

## Appendix: Files Read

| File | Lines | Purpose |
|---|---|---|
| `pr291_repo/studies/bsd-further-transfers/hasse-weil/HasseWeilRat.lean` | 78 | math0's HW proof |
| `pr291_repo/studies/bsd-further-transfers/bridge/WeakBSDBridge.lean` | 145 | Weak BSD bridge (separate concern) |
| `fetch/fc_HasseWeil.lean` | 114 | Pinned upstream HasseWeil @ c77fdd4 |
| `pr291_repo/studies/bsd-further-transfers/README.md` | 157 | Study documentation |
| `pr291_repo/studies/bsd-further-transfers/hasse-weil/Check.lean` | 19 | Axiom/type check |
| `pr291_repo/studies/bsd-further-transfers/hasse-weil/lake-manifest.json` | 106 | Dependency pins |
| `/tmp/LFunction_v4331.lean` | 89 | Mathlib LFunction @ v4.33.1 |
| `/tmp/LFunction_d13f23b.lean` | 89 | Mathlib LFunction @ d13f23b |
| `verify_pr291.py` | 268 | Independent verification script |
