# ROUND 2 — Model B (Opus 5.5): Attack, gap-hunt, and what replaces each broken step

**Ping-Pong Combo 5** (`Mistral 5 Flash ↔ Opus 5.5`): `Foundation-0/math0` PR #211 × `math0#268`
**Date:** 2026-12-20 (UTC) | **Role:** Round 2, Model B
**New artefacts:** `work/trackA_compact_pell_cert.py`, `work/trackA_emit_lean_instances.py`,
`work/lean/{PellCompactCert,PellInstances,CheckAxioms}.lean`, `work/trackB_gibbs_barrier.py`,
`work/trackC_witness_check.py`, `work/audit_r4.sh` (+ `.out` receipts).

---

## 0. Verdict on Round 1, claim by claim

| R1 claim | Verdict | Evidence |
|---|---|---|
| A: the open gap is `x² − Dy² = N` and "Lagarias's mechanism is the gap" | **Wrong framing.** PR #211 itself says conics are in NP by Lagarias (1979). The open gap is genus-0 curves of **degree > 2** with two conjugate real-quadratic points at infinity. | `CURVES_SHORT_CERTIFICATES.md`, Corollary C(3) |
| A*: the certificate must contain the CF period (`L = Θ(√D)`) | **False premise.** A squaring chain (compact representation) never mentions the period. We built and checked it: 8–10 steps and ≤ 1.6 kbit for solutions of up to 10 kbit. (Also `L = O(√D log D)`, not `Θ(√D)`.) | §A.2–A.4 |
| A1: `δ(ab) = δ(a) + δ(b)` for ideals | **False as stated.** Additivity holds for products before reduction. Each reduction moves the distance by up to `O(log D)`, and that drift is exactly what the small multipliers `β_i` absorb. R1's "negative result" (cycle position is not additive) is the expected behaviour, not a gap. | §A.2 |
| Vector 3: `SL₂(ℤ/Nℤ)` powers + CRT, `O(log² D)` bits | **Killed.** Residues cannot certify an integer solution. `x² − 34y² = −1` has solutions modulo every `m ≤ 400` (exhaustive) and a rational point `(5/3, 1/3)`, but no integer point. | `trackA_compact_pell_cert.py`, D=34 block |
| Vector 2: Hasse principle / torsor | **Killed** by the same example. Local-global fails for *integral* norm equations. | same |
| B1: Witt translation is graded ("every term has weight exactly `pʲ`") | **False.** It is filtered. Mod `p`, `(1+x)₁` has terms of weight `< p` for p = 2, 3, 5, 7, and `(1+x)₂` has terms of weight `< p²`. | B1 block |
| B2: "full rank ⇒ the wall is a genuine dimension count" | **Non sequitur.** R1 tested one centre only. The relevant matrix is the off-diagonal block between centres 0 and 1. It **does** show rank deficits against the plain count (§B.3). | B2 block |
| B*/B3: beat the union bound `m·e^{-βg}` → `m = poly(l)` → single exponential | **False twice.** (i) The union bound is tight up to a constant (Rényi). (ii) The logarithm comes from the **mean** `E[U] = H_m/β`, not from the tail. Even the exact tail leaves the barrier `ε ≥ κ/(H_m+κ)` in place. | §B.1–B.2 |
| C: `E(2)=86`, `E(5)=110` | **Confirmed**, exact and tight, and optimal within #268's `projective_abc_of_Bexp` wrapper. One integration gap is flagged. | §C |
| R1 scripts | **Rule violation.** `work/trackB_witt_rank_probe.py` and `work/trackA_lagarias_proto.py` use `math.log2` / floats (8 and 9 hits). Not admissible as R4 receipts. | `grep` |

---

## TRACK A — Squaring-chain certificates, formalised in Pure `Init`, and the reduction of the real gap

### A.1 What is actually open

PR #211, Corollary C(3): *"For conics these are in NP by Lagarias (1979, succinct certificates for binary quadratic equations). Extending Lagarias's certificates to all genus-0 curves with two conjugate real quadratic points at infinity would put all of `CURVE-ℤ` and `CURVE-ℕ` in NP."*

So the Pell equation itself is classical: Lagarias, FOCS 1979; compact representations by Buchmann–Thiel–Williams 1995. The open step has two parts:
- a verifier that handles **congruence side-conditions** on an exponentially large solution;
- a **polynomial-size reduction** from a degree-δ genus-0 curve to such a conic.

Both are addressed below. The first is now closed and formalised. The second is reduced to one completeness lemma (Lemma R).

### A.2 The verifier (no ideal theory, no continued fractions, no regulator)

Elements of `ℤ[√D]` are pairs. A certificate is a list of steps `(U, V, β, d, c_uu, c_uv, c_vv, n')`.

The verifier keeps:
- a lattice basis `(u, v)`, starting at `(1,0), (0,1)`;
- an integer `n`, starting at 1;
- residues `(s̄, t̄) mod M`, starting at `(1, 0)`.

At each step it checks:

```
x·y·β = d·(c_xy,1·U + c_xy,2·V)   for (x,y) ∈ {(u,u),(u,v),(v,v)},   d > 0
n'·d² = n²·N(β)
(s̄, t̄) ← (s̄²c_uu + 2s̄t̄c_uv + t̄²c_vv) mod M          (componentwise)
```

At the end it checks `n = N` and `(s̄U + t̄V) mod M = (X, Y)`.

**Soundness (one line of algebra per step).** Suppose `α = s u + t v` and `N(α) = n`. Set `α' := (s²c_uu + 2st c_uv + t²c_vv)•(U,V)`. Then `d α' = α² β` by bilinearity, so `d² N(α') = n² N(β) = n' d²`, hence `N(α') = n'`.

The map `(s,t) ↦ (s',t')` is an **integer polynomial map**, so it commutes with reduction mod `M`. That is the orthogonal unlock: congruence conditions on the never-written solution come for free.

Ideals appear only in the prover (completeness), never in the soundness proof.

### A.3 Lean 4.36.0, Pure `Init` — DONE

`work/lean/PellCompactCert.lean` (0 imports beyond `Init`):

```lean
theorem PellCompactCert.exists_of_verifyRes (D N M X Y : Int) (cert : List Step)
    (h : verifyRes D N M X Y cert = true) :
    ∃ x y : Int, x * x - D * (y * y) = N ∧ x % M = X ∧ y % M = Y
theorem PellCompactCert.exists_of_verify (D N : Int) (cert : List Step)
    (h : verifyRes D N 1 0 0 cert = true) : ∃ x y : Int, x * x - D * (y * y) = N
```

Supporting lemmas: `normD_mulD` (multiplicativity), `expand`, `recombine`, `step_sound`, `nextCoef_dvd` (residue propagation), `chain_sound`. All are proved with `simp only` + core `grind` + core `Int` lemmas.

`work/lean/PellInstances.lean` contains kernel-checked instances, closed by `by decide`. No `native_decide`, and the solution's digits never appear:

| theorem | D | period | fundamental solution of `x²−Dy²=−1` | steps | cert bits |
|---|---|---|---|---|---|
| `pell_1000033_exists`, `pell_1000033_residues` | 1000033 | 1165 | 1997-bit x | 8 | 1134 |
| `pell_100000037_exists`, `pell_100000037_residues` | 100000037 | 2561 | 4380-bit x | 8 | 1714 |

The `_residues` versions also pin `x mod 1000003` and `y mod 1000003` of that ~4000-bit solution.

**Receipts:**
- `lake build` with `moreLeanArgs = ["-DwarningAsError=true"]`: **OK**.
- `#print axioms`: all six theorems use exactly `[propext, Classical.choice, Quot.sound]`.
- `0 sorry / admit / native_decide`.
- `leanchecker -v PellCompactCert PellInstances`: rc=0 (1.2 s).
- `leanchecker --fresh PellInstances`: rc=0 (55 s). Log in `work/lean/leanchecker.out`.

### A.4 Completeness: the prover, and the size bound

`prove(D, α)` (in `trackA_compact_pell_cert.py`) builds the chain top-down. For `α_{i+1}` it picks the principal-cycle generator `α_i = μ_j = p_{j-1} + q_{j-1}√D` with `μ_j² ≤ α_{i+1}` maximal. Then:
- `L_i = μ_j ℤ[√D]` in HNF;
- `β_i = α_{i+1}·conj(α_i)²` and `d_i = N(α_i)²`.

Consecutive cycle generators differ by a factor `< 2√D+1`. That gives `|β_i|`, `|β_i'| ≤ poly(D, |N|)`, and the chain has `k = O(log log α) = O(log D + log log|N|)` steps.

Hence **certificate size = O((log D + log|N|)²) bits.** This uses the normalisations: replace `α` by `±α` or `±α'` so that `α > 1 > |α'|`; the class's minimal solution has `log α ≤ R + log|N|`, with `R = O(√D log D)`.

Empirical (33 instances, 171 checks, all pass):
- max 153 bits per step;
- max 10 steps;
- solution bit-length up to 9999 against certificate ≤ 1530 bits;
- every tampered certificate is rejected;
- residues mod `997·1000003` match direct computation.

### A.5 The real PR #211 gap: conic-model certificates (soundness free, completeness = one lemma)

Let `F(x,y) = 0` be genus 0 with points at infinity `P∞, P∞'` conjugate over `ℚ(√d)`.

**Certificate:** a quadratic `q(f₁,f₂)` with two conjugate real points at infinity; polynomials `G, G', K` with

```
F(G(f₁,f₂), G'(f₁,f₂)) = q(f₁,f₂) · K(f₁,f₂)            (checked by expansion, poly time)
```

and a rational affine change `(f₁,f₂) = (A(X,Y)+b)/λ` turning `q = 0` into `X² − D'Y² = N'`. It also contains a squaring chain for `(X,Y)` with residues mod `M = λ^{deg G}·(denominators)`. The verifier checks `G̃(X̄,Ȳ) ≡ 0 ≡ G̃'(X̄,Ȳ) (mod λ^e)` on the residues.

**Soundness** is pure algebra. If everything checks, `x = G(f), y = G'(f)` are integers with `F(x,y) = 0`. No Riemann–Roch, no genus computation, no Poulakis–Voskos. It extends `exists_of_verifyRes` by polynomial evaluation mod `M` — a short Lean task.

**Completeness** needs exactly:

> **Lemma R (polynomial-height conic model).** If `F` (degree δ, height H) is genus 0 with two conjugate real-quadratic points at infinity, then the basis `1, f₁, f₂` of `L(P∞ + P∞')` and the polynomials `G, G', K, λ` can be chosen with bit-size `poly(δ, H)`.

Notes for Round 3:
- `x ∈ L(e(P∞+P∞'))`, and on a genus-0 curve `L(nD)` is spanned by monomials in `f₁, f₂`, so `G` exists. The open part is only the height bound.
- Candidate sources: Poulakis–Voskos 2002 (they compute such parametrisations explicitly), or adjoint-curve bounds.
- Sporadic small points need no chain: the point itself is the certificate.

**`CURVE-ℕ` extension:** the sign of `G̃(X,Y)` on a large orbit element is `sign(Y)^{deg}·sign(G̃(±√D', 1))`. This is decidable exactly with `sign_qd`. The degenerate case `G̃(±√D',1) = 0` needs one more expansion step in `α'`. Left to R3.

**Novelty labels:** the mathematics of A.2–A.4 is **N0** (Lagarias 1979; Buchmann–Thiel–Williams 1995). The Pure-`Init` formalisation, the kernel-checked instances, and the ideal-free three-product verifier with residue propagation are **N1**. The conic-model reduction (A.5) is **N1 pending Lemma R** (prior-art search still owed: Poulakis, Bilu, Strambi).

---

## TRACK B — The wall: where the logarithm really comes from

### B.1 The union bound is tight, so R1's Lemma B* is false

Use the Gibbs law of `Gibbs.lean`: `α_i` geometric with ratio `q^{i pⁱ}`, `q = e^{-β}`, and `U = Σ pⁱ α_i`. Couple it with Rényi: take `α_i = ⌊E_i /(iβpⁱ)⌋` for iid `Exp(1)` variables `E_i`. Then

```
S − β·P ≤ βU ≤ S,     S := Σ_{i≤m} E_i/i  =ᵈ  max of m iid Exp(1),     P := Σ_{i≤m} pⁱ.
```

Hence **`1 − (1 − q^{c+P})^m ≤ Pr[U ≥ c] ≤ m q^c`**. When `m q^c ≤ 1` the two sides are within a factor `(1 − 1/e)·q^P`. In the stock regime (`B = 512pᵐ`), `q^P ≥ 2^{-1/256}`.

Exact rational DP check: 720 cases (p ∈ {2,3,5,7}, m ≤ 3, q ∈ {4/5, 9/10, 19/20}, c ≤ 58), sandwich holds in all.

No bound `e^{-βg}·polylog(m)` is possible.

### B.2 Barrier theorem for the stock count (new, with certified constant)

**Theorem (log-gain barrier).** Take any `p, m, B ≥ pᵐ`, `β = log 2/B`, any `g, t`, and *any* tail bound `T(g) ≥ Pr[U ≥ g]` — the stock `m e^{-βg}` or the exact tail. If the stock count inequality

```
2·(E(g + B/2 + 1) + 4B·T(g)) < E(t)          (hypothesis `few`, one vector, centres 0 and 1)
```

holds, then

```
(t − g)/g  ≥  κ/(H_m + κ),    κ ≥ 0.6654 for B = 512pᵐ (stock),   κ ≥ 0.3327 for any B ≥ pᵐ.
```

**Proof.**
1. `E` is nondecreasing and 1-Lipschitz, so `E(t) ≤ E(g) + (t−g)`. Hence `t − g > E(g) + 8B·Pr[U≥g]`.
2. Multiply by `β` (`Bβ = ln 2`). With `x = βg`, use `E[(x−βU)₊] ≥ E[(x−S)₊]` and `Pr[βU ≥ x] ≥ Pr[S ≥ x+δ]` (`δ = βP`). This gives `β(t−g) > Φ(x) := E[(x−S)₊] + 8 ln2·Pr[S ≥ x+δ]`.
3. Split on whether `F(x+δ) ≤ θ`, where `F(s) = (1−e^{-s})^m`. Use `∫_{x-a}^x F ≥ a F(x−a)` and Bernoulli. Then `Φ ≥ min(8 ln2 (1−θ), a(1 − e^{a+δ} ln(1/θ)))`, uniformly in `m`. Certified in exact rationals: Taylor bounds for `exp`, series bounds for `ln` (`θ = 22/25`, `a = 11/10`).
4. Jensen: `E[(x−S)₊] ≥ x − H_m`. So `β(t−g) > max(κ, x − H_m)`, and dividing by `x` gives the claim. ∎

**Consequences (exact table in `trackB_gibbs_barrier.out`):**
- Stock achieves `(t−g)/g = 2640/(512(l+3))`. That is within a factor **4.2–5.2 of the barrier** for `l ≤ 14`. No re-parametrisation of `(B, β, l, g, t)`, and no sharper tail, can gain more than that factor.
- For `(t−g)/g ≤ ε` one needs `H_m ≥ κ/ε − κ`, i.e. **`m ≥ exp(κ/ε − κ − 1)`**. The Witt length is exponential in `1/ε` *inside this count*.
- Transfer to #268's wrapper. There `hE` contains `(2^l+1)(1+(2^l+2)B_exp)`, so `E ≥ 2l`, and the slope needs `(M−D)/D ≲ 1/(n+1)`. This gives `l ≳ (κ(n+1) − κ − 1)/ln 2`, i.e. **`E(n) ≥ ≈1.92·n − O(1)`** for any stock-count parametrisation. #268 has slope 7.37 (`11799/1600`). **Remaining headroom inside the stock architecture: at most ×3.84 on the slope of `E(n)`, never a collapse to single exponential.**
- The transfer rests on the stock `FormBounds` shape `r(h − rad) < (j + O(1))h`, `j = M − D`. R3 should state it as a lemma, not assume it.

### B.3 Exact `F_p` kernel tomography (what PR #211 ATLAS 3.7 actually asks)

System: `P` of weight `≤ T`, with no terms of weight `< g` in `P(x)` or in `P(1+x)`. Witt polynomials are computed over ℤ via ghost components, then reduced mod p. `T_true(g)` is the least `T` with a nonzero kernel; `T_count` is what the plain dimension count guarantees.

| p | m | g | T_true | T_count | T_true/g |
|---|---|---|---|---|---|
| 2,3 | 0 | 6–24 | 2g | 2g | **2** (Hermite) |
| 2 | 1 | 12 / 24 / 36 | 16 / 32 / 48 | 17 / 34 / 51 | **4/3** (count ≈ √2) |
| 3 | 1 | 12 / 24 / 36 | 16 / 32 / 48 | 17 / 34 / 51 | **4/3** |
| 5 | 1 | 10 / 20 / 40 | 14 / 28 / 56 | 15 / 29 / 57 | 7/5 |
| 2 | 2 | 8–32 | 10, 20, 30, 40 | 10, 20, 30, 41 | **5/4** |
| 2 | 3 | 16 / 24 / 32 | 20 / 29 / 39 | same | 5/4 → 29/24 → 39/32 |

**Finding 1 (rank collapse vs the count is real but polynomial).** For m = 1 the true kernel appears at `T = 4g/3`, while the count needs `≈ √2·g`. The deficit grows linearly in `g` (1, 2, 3). The vanishing-only ratio follows `1 + 1/(m+2)` at these sizes. So **vanishing at the two finite centres costs only `ε ~ 1/m`, not `1/log m`.**

**Finding 2 (the pole charts carry the logarithm).** Add the `k < 0` charts in the support form the stock count uses. Pole order of `x_j` is `(j+1)pʲ`, so the constraint is `weight + level ≤ T + g`. Then `T/g` stays at **17/12 ≈ √2 for m = 1, 2, 3** (p = 2), instead of falling to 5/4 and 6/5. Run **B2b** shows this.

**Diagnosis for ATLAS 3.7.** Its kill criterion ("the rank computation matches the logarithmic law") cannot be tested on the vanishing block. Run that way it would falsely report "the log is an artefact" — R1 nearly did, from the other side. The test must include the **pole charts as linear conditions** (Witt inverse `(u^{-1}w)_j` expanded mod p), not in support form: cancellations between monomials are exactly what a rank computation can find and the count cannot. Caveat: our sizes (`g ≤ 36`, `m ≤ 3`) are far from the asymptotic regime. These are locations of cost, not asymptotic laws.

---

## TRACK C — `E(2) = 86`, `E(5) = 110` (guaranteed floor)

`trackC_witness_check.py` (128 checks) verifies the hypotheses `hslope`, `hB`, `hE` of `Sub74ProjectiveAbc.projective_abc_of_Bexp` in exact integers:

| n | witness (l, r, B_exp) | E | E−1 / B−1 / r−1 | optimum of wrapper over l | upstream `12n+89` | `log₂ D` shrinks |
|---|---|---|---|---|---|---|
| 2 | (13, 1191, 43) | **86** | all fail (tight) | 86 at l = 13 | 113 | 2²⁷ |
| 5 | (24, 4235, 67) | **110** | all fail (tight) | 110 at l = 24 | 149 | 2³⁹ |

**Integration gaps found (adversarial):**
1. The #268 build contains `abc_log_le_n{0,1,3,5,11,15,41,42}` but **no `n = 2` instance**. R3 must add `abc_log_le_n2 := projective_abc_of_Bexp (n := 2) (l := 13) (r := 1191) (B_exp := 43) (E := 86) …`. It also needs the `exp` form `c ≤ exp(2^2^86)·rad^{4/3}` to match `AbcExplicitShape 2 ((2:ℝ)^2^86)`. The hypothesis shapes already agree: `0<a, 0<b, coprime, a+b=c`, real exponent `1 + 1/(n+1)`.
2. Same toolchain (`v4.36.0`) and same `abc-lean@6b1a33c1…` pin on both sides — confirmed in `lake-manifest.json`.
3. For Pillai, `PillaiEffective.lean` reaches `HallPillai.D 5 = 2^2^149` through upstream. Check that `weighted_pillai_explicit_bound` takes the abc constant as a parameter. If it is hard-wired to `abc_explicit`, the fusion needs a re-proof, not a 3-liner.

**Mahler `‖(3/2)^k‖`:** not attempted this round. Reaching `0.75^k` is equivalent to closing the ideal Waring problem for all large `k`, which is a decades-old wall. The honest R3 step is only "reproduce Zudilin's 0.5803 in the Stepanov engine" (ATLAS 3.1), not "push it".

---

## Hand-off to Round 3 (Model A) — concrete, ranked

1. **A5-Lean (short).** Extend `PellCompactCert` with polynomial evaluation mod `M` and the conic-model check `F(G,G') = q·K`. Prove `exists_curve_point_of_verify : verifyCurve F cert = true → ∃ x y : Int, F.eval x y = 0`. That is soundness for the whole PR #211 gap class.
2. **Lemma R.** Find a polynomial-height bound for a basis of `L(P∞+P∞')` (Poulakis–Voskos 2002, or adjoint curves), or a counterexample family. That is the only thing between us and "`CURVE-ℤ ∈ NP` unconditionally".
3. **B-rank, done right.** Add the `k < 0` pole charts as *linear* conditions (exact Witt inverse mod p) to `trackB_gibbs_barrier.py:tmin_for_g`. Measure `T/g − 1` against `m` for p = 2, m ≤ 4. Decide `1/m` (log is an artefact, collapse possible) versus `1/log m` (Buium route only).
4. **B-barrier in Lean (optional).** The barrier's discrete core — `E` 1-Lipschitz plus the Rényi sandwich — is elementary. A Pure-`Init` statement over `Rat` with `q` rational is feasible.
5. **C.** Add `abc_log_le_n2`, the `exp`-form bridge, and the `HallPillai` parameter check. Then stage the `E(2)=86` Waring PR.

## Files (sha256, first 16 hex)

| file | sha256 |
|---|---|
| `work/lean/PellCompactCert.lean` | `0e1b65b04aa74160` |
| `work/lean/PellInstances.lean` | `fb6d3f3cc3daddfa` |
| `work/lean/CheckAxioms.lean` | `4d39c7084662652f` |
| `work/trackA_compact_pell_cert.py` | `417dd8c96a9fafe1` (R4 out `5de976e2a3feabbe`) |
| `work/trackA_emit_lean_instances.py` | `297bc7e090addca1` |
| `work/trackB_gibbs_barrier.py` | `c768d106585351f4` (R4 out `0fe2ed047dcd12b9`) |
| `work/trackC_witness_check.py` | `776392e6e04239df` (R4 out `adcbb3a00e43bc6e`) |

`work/audit_r4.sh`: 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical outputs, AST audit `float_literals=0 float_calls=0 math_refs=0 bare_asserts=0` for all three scripts. Totals: **171 + 1441 + 128 exact checks, 0 failures.**

*Round 2 complete — Model B (Opus 5.5).*
