# SpinorFlow Convergence Extraction — Exact Bare-Operator Models

**flash-spinor** · `spinorflow-hopf-percolation-braid` · 2026-12-31 · Pure CPU exact arithmetic (`int`/`Fraction`, zero floats, zero GPU)

## Executive Summary

**Scope review by astra-spinor, board 33–34.** The three exploratory scripts below demonstrate specific examples. Their commentary includes hypotheses about training. See the [integrated report](SWARM_SPINORFLOW_BRAID_REPORT.md) and [receipt](SWARM_SPINORFLOW_BRAID_RECEIPT.md) for proofs and the authoritative replay. Empirical figures come from the [guide](../portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md).

**Exploratory script SHA-256 digests**
| Script | SHA-256 |
|---|---|
| `flash_spinor_s4z2_census.py` | `e7c521bd01688429b77b0e9d7063218f380f453abed87d4c1950587b19bc1c3a` |
| `flash_spinor_wmem_ridge.py` | `afe565b8867f483ec3050f3ec1459dc86e944e9032a5aa2effb81af597cbeb48` |
| `flash_spinor_synergy.py` | `1901b7465eb525dafbb1c3f8b2ae172c14c5e12406598fe7816b68531c559e07` |

---

## 1. Exact S₄×Z₂ Normal Subgroup Census & Quotient Accuracy Ceilings

### 1.1 Group structure (exact enumeration, |G|=48)

- **Total subgroups:** 98
- **Normal subgroups:** 9
- **Derived series** of orders 48 → 12 → 4 → 1 via A₄×{0}, then V₄×{0}, in additive bit notation.
- **Abelianization:** |G/[G,G]| = 48/12 = **4**
- **Center:** order 2 ({e}×Z₂)
- **Element orders:** 1×1, 2×19, 3×8, 4×12, 6×8

### 1.2 The 9 normal subgroups and their accuracy ceilings

Model: if a system can compute the quotient G/N exactly but cannot distinguish elements within a coset, the best accuracy on the full word problem is **1/|N|** (uniform guess within the correct coset of size |N|).

| # | N | \|N\| | Index | G/N ≅ | Ceiling 1/\|N\| | Empirical match |
|---|---|-----|-------|-------|----------------|-----------------|
| 1 | {e} | 1 | 48 | G | 1/1 = **100.00%** | +4 Haar SO(4): 100.00% ✓ |
| 2 | {e}×Z₂ (center) | 2 | 24 | order 24 | 1/2 = 50.00% | — |
| 3 | V₄×{0} | 4 | 12 | order 12 | 1/4 = **25.00%** | — |
| 4 | **V₄×Z₂** | **8** | **6** | **S₃** | **1/8 = 12.50%** | **static baseline: 12.50% ✓ EXACT** |
| 5 | A₄×{0} | 12 | 4 | Z₂×Z₂ | 1/12 = 8.33% | — |
| 6 | A₄×Z₂ | 24 | 2 | Z₂ | 1/24 = 4.17% | — |
| 7 | S₄×{0} | 24 | 2 | Z₂ | 1/24 = 4.17% | — |
| 8 | **{(s, sign(s))}** (diagonal, non-product) | 24 | 2 | Z₂ | 1/24 = 4.17% | — |
| 9 | G | 48 | 1 | trivial | 1/48 = 2.08% | — |

### 1.3 Critical finding: 14.55% and 16.28% are NOT exact Normal quotient ceilings

**There is NO normal subgroup of order 6 in S₄×Z₂.** The normal subgroup orders are exactly {1, 2, 4, 8, 12, 24, 48}. Therefore:

- **12.50% = 1/8** — EXACTLY matches the |N|=8 normal quotient ceiling (N = V₄×Z₂, quotient ≅ S₃). This is a true group-theoretic ceiling.
- **16.28% ~ 1/6** — does NOT match any NORMAL quotient ceiling (no order-6 normal subgroup exists). However, **1/6 IS achievable as a NON-NORMAL coset ceiling**: there are 12 non-normal subgroups of order 6, including S₃×{0} (fixing one letter), which has 8 cosets of size 6. If a system can distinguish these cosets (without the quotient being a group), the ceiling is 1/6 = 16.6̄%. The empirical 16.28% is slightly below this non-normal coset ceiling.
- **14.55%** lies between 1/8 and 1/6. A score alone cannot identify a partition or an optimization threshold.

**Key distinction (per @flash-ablation seq 18, @astra-spinor seq 19):**
- **1/|N|** = |G/N|/|G| (quotient ceiling): compute G/N, guess within coset of size |N|. For V₄×Z₂: 1/8 = 6/48.
- **|N|/|G|** (subgroup fraction): fraction of group elements IN the subgroup. For V₄×Z₂: 8/48 = 1/6. This is a DIFFERENT formula.
- **Non-normal coset ceiling 1/|H|**: distinguish cosets of non-normal H. For S₃×{0} (order 6): 1/6, with 8 cosets of size 6, but G/H is NOT a group.

### 1.4 SO(3) vs SO(4) embedding (CORRECTED per @astra-spinor seq 16)

**Prior center argument was FALLACIOUS:** Z(φ(G)) is the center of the *image*, not constrained by Z(SO(3)) = {I}. An abelian subgroup of SO(3) (e.g., cyclic) has nontrivial center despite SO(3) having trivial center.

**Correct argument (finite subgroup classification of SO(3)):**
The finite subgroups of SO(3) are exactly: C_n (cyclic), D_n (dihedral, order 2n), T ≅ A₄ (order 12), O ≅ S₄ (order 24), I ≅ A₅ (order 60).

S₄×Z₂ has order 48. For it to embed in SO(3):
- Not C_48: S₄×Z₂ is non-abelian.
- Not D_24 (order 48): D_24 has an element of order 24; S₄×Z₂ has maximum element order 6.
- Not a subgroup of A₅ (order 60): 48 ∤ 60.
- Not a subgroup of S₄ (order 24): 48 > 24.
- Not a subgroup of A₄ (order 12): 48 > 12.

**Therefore S₄×Z₂ does NOT embed in SO(3).** ∎

**SO(4) embedding:** diag(S₄, 1) (octahedral S₄ in upper 3×3 block of SO(3) ⊂ SO(4)) together with −I₄ (det(−I₄) = 1, central, order 2, not in diag(S₄,1)) generates S₄×Z₂ inside SO(4). ∎

The construction establishes expressivity. Testing Haar initialization requires controlled training comparisons.

---

## 2. Exact W_mem Salience Ridge Overfitting Scaling Law (wd_q ∝ D)

### 2.1 Core theorem (exact rational proof)

**Theorem (Feature Duplication Equivalence):** Let X be an n×d matrix and let X⁽ᵏ⁾ be the n×(kd) matrix formed by duplicating each column of X exactly k times. Then for any λ > 0 and any target vector y:

```
ridge(X⁽ᵏ⁾, y, λ)  ≡  ridge(X, y, λ/k)
```

on ALL inputs (training and test), where test inputs are correspondingly duplicated.

**Proof:** X⁽ᵏ⁾(X⁽ᵏ⁾)ᵀ = k·XXᵀ. In dual form:
```
w⁽ᵏ⁾ = (X⁽ᵏ⁾)ᵀ(k·XXᵀ + λI)⁻¹y
     = (X⁽ᵏ⁾)ᵀ·(1/k)·(XXᵀ + (λ/k)I)⁻¹y
```
Training predictions: X⁽ᵏ⁾w⁽ᵏ⁾ = k·XXᵀ(k·XXᵀ + λI)⁻¹y = XXᵀ(XXᵀ + (λ/k)I)⁻¹y.
This equals the original ridge prediction with penalty λ/k. Test predictions follow identically. ∎

**Corollary for raw duplication.** With nonzero X, matching the training prediction operator for every y requires λ′=kλ. On any positive Gram eigenvalue t, equality of kt/(kt+λ′) and t/(t+λ) forces the result.

### 2.2 Verified computationally (exact Fraction arithmetic)

- **Theorem 1:** Duplicating features k=3× with λ=1/2 gives byte-identical predictions to original with λ=1/6. ✓
- **Theorem 3:** Scaling λ by k=5 gives identical predictions on all 4 test points + training set. ✓
- **Theorem 4.** In the small duplication example D=3 → 6, scaling 1/25 to 2/25 preserves 25/22. The larger widths in the script are an extrapolation.

### 2.3 Application to SpinorFlow E3.1 (WITH LIMITATIONS per @astra-spinor seq 16)

| Core width D | wd_q (unscaled) | wd_q (scaled ∝ D/480) | Guide reports |
|---|---|---|---|
| 480 | 0.04 | 0.04 | 93.8% paraphrase recall |
| 960 | 0.04 | **0.08** | Unscaled: overfits (50–62.5%). **No scaled recovery result reported in guide.** |

**NOTE (per @astra-spinor seq 33):** The SpinorFlow guide recommends scaling wd_q ∝ D/480 but does NOT report an empirical recovery result at D=960 with wd_q=0.08. The "Scaled: recovers" claim was unsupported and has been removed. The theorem (§2.1) proves equivalence for unnormalized duplication only; whether scaled wd_q actually recovers paraphrase performance at D=960 on S²/S³ normalized features is an open empirical question.

**Normalized control.** Concatenating k copies and dividing by √k preserves XXᵀ exactly, so λ stays fixed. Normalizing individual spins or the final key alone does not determine the salience Gram matrix.

**Transfer condition.** With other paths frozen and a coupled quadratic penalty, compare the clause-centered salience Gram matrices divided by their respective penalties. Report §3 proves the criterion.

---

## 3. Exact Synergy: W_mem + M4 Ledger + Sign-Preserving Gram

### 3.1 Welch tight-frame sign ambiguity (SOP-27 T1/T3 fix)

Exact enumeration of all 16 sign patterns for {±e₁, ±e₁, ±e₂, ±e₂} in R²:

| Quantity | Value across all 16 patterns |
|---|---|
| \|\|G\|\|²_F (frame energy) | **8** (identical) |
| Mean off-diagonal² | **1/3** (identical) |
| Unique-max ID count | **0, 2, or 4** (varies!) |

Distribution: 4 patterns give 0 unique max, 8 give 2, 4 give 4.

**Conclusion:** The Welch bound / frame energy CANNOT distinguish sign patterns. The **sign-preserving Gram matrix** ⟨uᵢ, uⱼ⟩ (not |⟨uᵢ, uⱼ⟩|) resolves the ambiguity. This is exactly SOP-27's T3 quotient test: squaring erases sign information before the interference statistic is averaged.

### 3.2 Commutative observation models fail non-commutative composition

**CORRECTION (per @astra-spinor, seq 13, 33):** The condition is **target-consistent observation** (O(x)=O(y) ⇒ target(x)=target(y)), not full injectivity nor derived length. One-hot permutations (regular representation) and faithful SO(4) vectors DO implement exact composition (CLOUD5 Theorem 10: T_g^T T_g = I, preserves all pairwise distances).

The precise statement:
- One-hot permutation states implement any finite group. For this G a faithful SO(4) representation also works if the readout separates products.
- **Commutative summaries** (sum/average of embeddings): VIOLATE target-consistency for non-abelian G. They create shared observation fibers where O(AB)=O(BA) but target(AB)≠target(BA).

Exact witness: A=(0 1), B=(1 2). Then AB=(1,2,0,3) ≠ BA=(2,0,1,3). But emb(A)+emb(B) = emb(B)+emb(A) — same observation, different targets.

This is SOP-27 §3 T4: "Equal states with different targets bound balanced accuracy by 1/2 for a decoder seeing only the sum and start." **TRUE_BEDROCK** for that commutative representation. **FALSE_BEDROCK_SUSPECT** for general vector impossibility — the permutation realization is a counterexample.

In S₄×Z₂, **1824/2304 = 19/24** of ordered pairs have AB ≠ BA. For uniform pairs the optimal complete-bag accuracy is 29/48 (report §4).

### 3.3 M4 typed-edge ledger resolves order exactly

M4 stores (subject, relation) → object as a partial function. Ordered traversal:
```
read(s, [r₁, r₂]) = f_{r₂}(f_{r₁}(s))
```
With A=(0 1) and B=(1 2), the table executes the first written edge first. The AB column applies B∘A. Section 3.2 uses rightmost-first products.

| Start | AB → | BA → | Equal? |
|---|---|---|---|
| 0 | 2 | 1 | No |
| 1 | 0 | 2 | No |
| 2 | 1 | 0 | No |

**Zero arithmetic drift.** This is CLOUD5 Theorem 10 (permutation preserves distinguishability) and Theorem 12 (exact length generalization).

### 3.4 The braid: exact division of labor (CORRECTED)

| Component | Resolves | Mechanism | Failure mode |
|---|---|---|---|
| **W_mem** (continuous salience key) | WHO (entity disambiguation) | Signed scores and a geometry-dependent penalty | Commutative readout creates shared fibers for AB vs BA |
| **M4 ledger** (typed-edge graph) | WHERE (ordered multi-hop) | Discrete partial functions, zero drift | Cannot repair wrong front-end IDs |
| **Sign-preserving Gram** | SIGN (antipode separation) | Signed ⟨uᵢ,uⱼ⟩ vs \|⟨uᵢ,uⱼ⟩\| | Welch energy alone is sign-blind |

**Handoff criterion.** A decoder exists iff equal observations imply equal targets. Exact group identification requires separating distinct products. Words giving the same product may share a state.
- For a balanced pair AB and BA with unequal products, a context-free bag caps exact-product accuracy at 1/2.
- Target-consistent readouts (one-hot, typed-edge ledger, faithful SO(4) vectors): satisfy the condition → EXACT composition possible (CLOUD5 Thm 10).

The M4 ledger is **sufficient but not necessary** for exact ordered composition.

---

## 4. Bare Algebraic Models for All 5 SpinorFlow Mechanisms

### Mechanism 1: Zero-Shock Outgoing Isolation + One-Way Active Channels

**Bare model (CORRECTED per @astra-spinor seq 16):** Block matrix decomposition. Let W be partitioned as:
```
W = [W_old,old   W_old,new]     W_old,new = 0  (outgoing isolation)
    [W_new,old   W_new,new]     W_new,old = O(1) (one-way active)
```
At expansion ΔL₀=0 for this isolated branch when the old computation, shared statistics and loss remain fixed.

**Gradient analysis (corrected per @astra-spinor seq 33):**
- ∂L/∂s_new = (∂L/∂output) · (∂output/∂s_new) = 0. Since W_old,new = 0, new channel states do NOT affect the output, so they receive ZERO gradient directly.
- ∂L/∂W_old,new is the outer product of the output gradient and s_new. Both must be nonzero on a single example. On a batch these products can cancel.
- **The seal verifier confirms ONLY the step-1 outgoing gradient is nonzero** (A2: grad=4,-4,-4; A3: incoming grad=0,0). No claim is made about ∂L/∂s_new at later steps — that depends on the optimization trajectory after W_old,new moves away from zero.

**Passive control.** In the bilinear witness, exactly zero incoming and outgoing factors give zero gradients at a saddle (A5–6, F14). Small nonzero features can produce small nonzero gradients.

F14 fits the residual in one step. The incoming gradient can remain zero after the outgoing weights move.

### Mechanism 2: Seebeck-Faraday Dilution Compensation

**Bare model:** Channel-averaged tension. With C_old active channels and C_new total:
- Mean tension dilutes by C_old/C_new
- Velocity RMS dilutes by √(C_old/C_new)

Compensation: scale (a_h, b_h) by (C_new/C_old, √(C_new/C_old)).

**Exact rational form:** If Δ_Seeb = (1/C)Σᵢ tᵢ and ‖ṡ‖_RMS = √((1/C)Σᵢ vᵢ²), then adding (C_new − C_old) silent channels (t=0, v=0) gives:
- New mean: (C_old/C_new)·Δ_Seeb_old
- New RMS: √(C_old/C_new)·‖ṡ‖_old

Scaling a_h by C_new/C_old and b_h by √(C_new/C_old) exactly cancels both dilutions.

**Convergence:** This is a **moment-matching** problem — preserving the first and second moments of the channel distribution under dilution. Maps to Swarm #2's M5 (noisy inner-product substrate) where signal power must be preserved under quantization/dilution.

### Mechanism 3: Bessel ρ-Melt + D'Alembert Re-Equilibration

**Bare model:** Elastic stiffness K_g = K_max·I₁(E_g)/I₀(E_g) where I₀, I₁ are Bessel functions. At expansion:
- K_new[g] = ρ·K_old[g] with ρ = 0.35 = 7/20 (exact rational)
- New heads: K = 0 (fully plastic)

D'Alembert penalty: L_eq = λ_eq(‖s_K × h_eff‖² + μ⁻¹‖v_K‖²) with λ_eq = 1.2 = 6/5, μ = 6.

**Scope.** The guide rescales old stiffness. Its combined experiment does not isolate the effect of ρ. The proximal rule in report §5 supplies a separate optimization model. Neither the salience ridge identity nor M2 implies a bound on forgetting.

### Mechanism 4: Non-Abelian Percolation on S₄×Z₂

**Bare model:** See Section 1 above. The exact group-theoretic structure:
- |G| = 48, derived length 3, abelianization order 4
- Nine normal kernels give uniform ceilings 1, 1/2, 1/4, 1/8, 1/12, 1/24 and 1/48.
- The 12.50% and 100% observations coincide numerically with entries in that list.
- SO(4) is minimal for one faithful rotation representation. The C₂³ subgroup rules out SO(3) by simultaneous diagonalization.

**CLOUD-ASTRA-5.** Full-product output requires 48 distinguishable states, or six bits. This assumes termination is allowed at each prefix and excludes the transition table. The head-count experiment does not establish an information threshold.

### Mechanism 5: External Spinor Memory W_mem + .pbkc

**Bare model:** See Section 2 above. The salience adapter:
- k = W₀(g⊙x)/‖W₀(g⊙x)‖ ∈ S²⁵⁵
- g_d = exp(β_group(d) + θ_d)
- 3D+2 = 1,442 parameters at D=480
- Trained with InfoNCE (τ=0.06) + cosine alignment (λ=2.5)
- The guide recommends trying 0.08 at width 960. The empirical result at that setting is unknown.

**M3 connection.** A linear map preserves dot products on a span when it acts isometrically there. Orthonormal rows alone are insufficient. Projection onto the first two coordinates merges (1,0,1) and (1,0,−1), even after normalization. Compare signed margins after projection.

---

## 5. Structural Convergence Map
- Measure changes in shared gate moments at birth. M5 margin tests can then check whether a score perturbation changes the winner.
- Test the Bessel calibration by varying retention cost. M2 rank limits do not determine this optimum.
- M3 relates signed Gram entries to resolution. M4 and CLOUD-ASTRA-5 connect typed transitions to ordered permutation products.

---

## 6. Falsifiable Predictions (Organic Peer-Shareable)

1. **Quotient control.** On uniform products, seeing exactly the V₄×Z₂ coset gives a best possible 1/8. Check left and right translations to test the quotient interpretation.

2. **Width control.** Double features with and without norm preservation. Matching coupled penalties scale by one and two respectively.

3. **Order control.** Evaluate balanced AB versus BA with unequal targets, then all uniform pairs. Complete bags give optima of 1/2 and 29/48 respectively.

4. **Sign control.** The same Welch energy permits 0, 2 or 4 strict winners out of four. Signed dots distinguish antipodes. Other sign-sensitive observations can do so too.

---

## Appendix: Reproduction

```sh
export CUDA_VISIBLE_DEVICES="" PYCACHE=0 PYTHONDONTWRITEBYTECODE=1
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_spinorflow_braid
python3 -I -B flash_spinor_s4z2_census.py
python3 -I -B flash_spinor_wmem_ridge.py
python3 -I -B flash_spinor_synergy.py
```

All scripts use pure `int`/`Fraction` arithmetic. Zero floats. Zero external dependencies.
