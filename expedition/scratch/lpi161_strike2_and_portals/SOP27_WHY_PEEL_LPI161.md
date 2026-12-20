# SOP-27 Why-Peel · LPI-161

**Date:** 2026-12-19 · **Operator:** Mistral Vibe · **Laws:** SOP-25 (Recursive Why-Peel), SOP-27 (T1–T4 False-Bedrock Sieve + Future-Back Inversion)

---

## Peel 1: The Selberg-Class Rigidity Wall (P2+P3+P4 vs `math0` `HasFullNorm`)

### Surface claim (T1 — what the scout saw)
P4 (`2612.03876v1`, Henriksson) claims a Lean-4-verified degree-25 Selberg-class function with zeros at 1/2 < Re(s) < 1, disproving GRH for the full Selberg class. First scout tagged it `NO_TRANSFER` because radial Fourier on R²⁵ has no operator counterpart in any of our 7 pillars.

### T2 — Lexical false-bedrock: "NO_TRANSFER = irrelevant"
The `NO_TRANSFER` tag was an **operator-level** verdict (no shared Fourier/Mellin primitive). It was NOT a **logical-level** verdict. Peel deeper: what does P4 actually certify, regardless of whether its proof is correct?

### T3 — Strip labels, look at the logical structure
P4's Lean file (`SelbergZerosFull.lean`, 7,879 lines, 0 sorry/axiom/native_decide) defines `IsSelberg F` with all 5 classical axioms:
- **S1**: `LSeriesHasSum a s (F s)` for Re(s)>1, `a 1 = 1`
- **S2**: `(s-1)^m * F s = H s`, H differentiable + `FiniteGrowth`
- **S3**: `GammaData.Equation` — FE with Γ(λⱼs+μⱼ), λⱼ>0, Re(μⱼ)≥0, |ω|=1
- **S4**: `Ramanujan a` — |a_n| ≪_ε n^ε
- **S5**: `EulerLog F` — b_n supported on prime powers, θ<1/2

The proof is a **proof by contradiction**: assume SelbergGRH → zeta is zero-free (`zeroFree_of_grh`) → short-interval prime estimate (`Perron.short_intervals`) → Theorem11 construction → `RealCounterexample` → contradicts SelbergGRH. Therefore ¬SelbergGRH.

**One loophole found:** `GammaData.Equation` only requires the FE at "ordinary points" (excluding s=0, s=1, and gamma-factor poles), not as a full meromorphic identity. The comment admits: *"Nonzero gamma products exclude the poles where Lean assigns Gamma the value zero."* This is a technical weakening of S3.

### T4 — Future-Back Inversion: what would this mean if true?
If P4 is correct (non-vacuous, all 5 axioms satisfied, zero off the line), it certifies:

> **Analytic functional equation + Ramanujan bound + continuous-parameter Euler product are NOT sufficient for critical-line rigidity.**

This is the exact negation of our `math0` Universal Curvature-Rigidity Law (`HasFullNorm`). Our law asserts that certain analytic+algebraic conditions FORCE rigidity. P4 claims to exhibit a counterexample satisfying the analytic conditions but breaking rigidity.

### Recursive Why? — what extra axiom is missing?
- **Why does GRH hold for ζ(s) but not for P4's F_N?** ζ has *algebraic* Euler factors (1-p^{-s})^{-1} with integer coefficients from prime counting. P4's F_N has *continuous-parameter* Euler factors P_t(p^{-s}) with t ∈ [-1,1] prescribed by a contraction mapping, not by prime arithmetic.
- **Why does the Ramanujan bound |a_n| ≪ n^ε not constrain zeros?** Because it bounds growth, not *algebraic structure*. The coefficients a_n of F_N are real but not integers, not multiplicative in the classical sense, and not Hecke eigenvalues.
- **What is the minimal extra axiom?** The peel converges on: **integral/algebraic Hecke eigenvalues** (a_p ∈ algebraic integers, satisfying Hecke relations) OR **bounded-degree GL_n automorphy** (F is an automorphic L-function for GL_n/A) OR **prime-power Haar-digit rigidity** (the local coefficients are determined by finitely many arithmetic digits, not a continuous parameter). Any one of these would restore critical-line rigidity.

### Verdict
The `NO_TRANSFER` tag was correct at the operator level but **false at the logical level**. P4 — if non-vacuous — is a *negative result* that pinpoints the exact gap between our `HasFullNorm` law's hypotheses and its conclusion. The missing axiom is **arithmetic discreteness of local factors** (integral Hecke eigenvalues / automorphy / Haar-digit rigidity), not more analysis.

---

## Peel 2: Strike 2A Surprises (FB-02, FB-13, FB-15)

### FB-02: `v_5 = 9` not `8`
- **Surface**: `280182^2+1 = 40193 * 5^9`, and `40193 ≡ 3 (mod 5)`. Expected v_5 = 8, got 9.
- **T1 false-bedrock**: "The 5-adic valuation of n^2+1 is determined by n mod 5." 
- **Peel**: For `i_5 ≡ 2 (mod 5)`, the conjugate Gaussian factors `(2±i)^9` both contribute, giving v_5 = 9 at one place and 0 at the conjugate. The false bedrock was assuming *single-place* valuation; the truth is *conjugate-pair* valuation in Z[i].
- **Lesson (T2/T3)**: Algebraic number theory valuations live in the *splitting field*, not the base ring. Strip the label "v_5" and look at the Gaussian integer factorization `280182±i = (2±i)^9(-103±172i)`.

### FB-13: Branch-crossing vs stationarity
- **Surface**: The proposed Euler sum has positive derivative, not a stationary point. `F(q) = -2q^3-2q^5-2q^6`, `qF'(q)-F(q) < 0`.
- **T1 false-bedrock**: "The optimum of a variational problem occurs at a stationary point."
- **Peel**: In the six-form relaxation, the increasing and decreasing branches *cross* and all six constraints saturate simultaneously. The optimum is at a *branch crossing* (non-smooth point), not a stationary point. `D = 2(q+2)U - 5V` has ascending coefficients `[-24,12,-12,-528,508,-472,-80,384,92]`.
- **Lesson (T4)**: Future-back — if you assume smoothness/stationarity, you miss optima at constraint boundaries and branch crossings. The false bedrock is *differentiability of the value function*.

### FB-15: 10th sexagesimal digit `18` vs `17`
- **Surface**: Exact cyclotomic degree 48, Sturm variations `(24,24,23,23)`, 40 nested sexagesimal cells. The 10th digit is `18` by both truncation and rounding, vs historical `17`.
- **T1 false-bedrock**: "Historical mathematical tables are accurate."
- **Peel**: Al-Kashi's sexagesimal computation had an error in the 10th digit. Modern exact computation (cyclotomic degree 48, Sturm sequences, 40 nested cells) proves the correct digit is `18`. The false bedrock was *trust in historical authority*.
- **Lesson (T2)**: Strip the label "Al-Kashi said 17" and recompute from first principles. The exact cell is `(N/60^40, (N+1)/60^40)` with `N = 2332949477400685870479422552750554152819413703643270483574060214016920`.

### Meta-lesson across all three
Each surprise killed a different false bedrock: **T1** (authority/tradition), **T2** (lexical labels hiding structure), **T3** (smoothness assumptions), **T4** (single-place vs conjugate-pair thinking). The pattern: *the map is not the territory* — valuation labels, stationarity assumptions, and historical digits all concealed deeper structure that only exact computation revealed.

---

## Cross-References
- **P4 Lean audit**: `selberg_audit/SelbergZerosFull.lean` (7,879 lines, 0 sorry/axiom)
- **P_t(X) root check**: `selberg_audit/check_pt_roots.py` — all 25 roots on |X|=1 for t ∈ [-1, ~1.086]
- **Summary**: `SUMMARY_SOP27_AUDIT_LPI161.md` (≤30 lines)
- **Receipt**: `selberg_audit/receipt.txt`
