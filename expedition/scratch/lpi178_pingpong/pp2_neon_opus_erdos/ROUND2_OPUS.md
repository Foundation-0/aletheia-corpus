# Round 2 (Model B — Opus): Adversarial Audit, Gap-Hunting & Orthogonal Unlocks for Erdős #811

**Bottom line.**
- **Round 1's architecture survives.** I re-derived every lemma by hand and re-checked each one with independent exact-arithmetic code. I found no fatal gap.
- **One proof-text error:** the reduction of (†) from θ∈[π/2,π] to θ∈[0,π/2] is wrong as written (§1.3). The statement itself is true, and the fix is one line.
- **Several claims needed tightening or a proof.** These are listed in §1.
- **Bottleneck B: fully unlocked.** Lemma 3 can be proven with **no trigonometry, no π, no cot, no half-angles and no π-numerics**, and the cutoff stays at q ≥ 16. The key pieces are an exact polynomial identity for (†), a degree-2 rational cosine majorant with an exact factorization, and integer polynomial inequalities. A Lean 4.36.0 + Mathlib prototype of all the scalar ingredients compiles in about 7.5 s with `-DwarningAsError=true` and uses only the standard axioms (§3).
- **Bottleneck C: two variants come for free**, and one of them is strengthened:
  - `clemen_wagner` follows from R1's witness_K4_N13 plus Lemma 1.
  - `axenovich_clemen` follows from Lemma 2's counting, with a **better clique size** than AC24 (§5).
- **Bottleneck A (q = 8, 9): not solved analytically.** I give precise negative evidence: three natural analytic routes provably fail (§4). I also give a concrete kernel data point: R1's q=8 checker passes under `decide +kernel` in about 2 minutes with no `native_decide`, while `rfl` hits the heartbeat timeout.

All scripts are in `work/r2/`. They use only `int`/`Fraction`, no floats (one exploratory LP file is marked as such), and no bare `assert`. Every check collects failures, prints `FAILURES: none`, and exits non-zero on failure.

---

## 1. Lemma-by-lemma audit

### 1.1 Lemma 1 (lexicographic blow-up): **correct**, with points to note for Lean
- I checked it against `811.lean` verbatim:
  - `IsRainbow f.toHom C` is `Function.Injective (C.pullback f)`. That is injectivity of labels on the edges of H, as defined in `FormalConjecturesForMathlib/.../Coloring/Vertex.lean:235`. Surjectivity is never required.
  - `IsBalanced` uses `(n-1)/m` with ℕ-division, and `(N^k − 1)/m = d·(N^k−1)/(N−1)` is exact.
- Rainbow-freeness argument: it is correct *for cliques only*. It needs the two edges `uw` and `vw` to be edges of H, so it does **not** extend to non-complete H (relevant to §5).
- For Lean: the label type is `Fin H.edgeSet.ncard`. You first need `(⊤ : SimpleGraph (Fin q)).edgeSet.ncard = q.choose 2`, available via `card_edgeFinset_top_eq_card_choose_two` plus `Set.ncard_coe_finset`, then a cast and transport of the labeling. Also, `¬ ∀ᶠ` needs `Filter.frequently` witnesses N^k ≥ n₀ with N^k ≡ 1 [MOD m], from `Nat.ModEq.pow`.

### 1.2 Lemma 2 (odd m): **correct for all q ≥ 5**, including q = 6, 7 and the case 3 | m
- **3 | m (the 3-cycles R1 was worried about):** Σ_d C(r_A(d),2) = |T| is exact. Each pair of ordered pairs in a fiber Δ⁻¹(d) has exactly one of x₁=y₂ or x₂=y₁, and never both since 2d ≠ 0. A 3-cycle x, x+d, x+2d (when 3d = 0) contributes C(3,2) = 3 pairs and 3 genuine 3-APs, so the identity is unaffected.
- The inequality r − 1 ≤ C(r,2) holds for all r ≥ 1.
- **Exhaustive confirmation** (`work/r2/rsearch.c`, mode `O`): there is no rainbow K_q in the colouring on K_{m+1} for q = 6, 7, 10, 11 (346 / 1,579 / 167,439 / 810,881 nodes). Positive control: it does find a rainbow K_5 in K_16.
- **Observation used in §5:** the proof never uses that *all* colours appear. It proves "no rainbow K_p in the sum colouring of K_{ℓ+1}" whenever p² − 3p ≥ ℓ, for any odd ℓ.

### 1.3 Lemma 3 (even m), item by item

| Claim | Verdict | Evidence |
|---|---|---|
| Balancedness of C_{m,s1} (d = 2), s1 odd | ✓ | `rsearch` balancedness check, m = 6…78 |
| Identity f∗f + 2f∗g + (g∗g)(·−s1) = 2 + σD, **including A∩B ≠ ∅, a ≤ 1, ε = 1** | ✓ | `conv_identity.py`: exhaustive over all **632 actual rainbow K_4/K_5** in C_{6,s1}, C_{10,s1}. 36 have A∩B ≠ ∅, 120 have a ≤ 1, 80 have ε = 1. 0 failures |
| R1's "WAIT A SECOND: x ∈ A∩B, a = 1" | Non-issue | (x,0) and (x,1) are distinct vertices. The cross edge's colour 2x is counted once by 2(f∗g)(2x)/2. The term x+x in (f∗f)(2x) is cancelled by d_A(2x). Confirmed in the exhaustive run above |
| D(c)² = d_A(c)² + d_B(c−s1)²; ε=1 ⇒ D ∈ {0,1}; ε=0 ⇒ ≤ 1 antipodal pair per side; ΣD² ≤ s + 4(1−ε) | ✓ | Proof re-derived. The two antipodal pairs are disjoint, so they really give two distinct E00 edges with one colour. Exhaustive check as above |
| (†) for θ ∈ [0,π/2] | ✓ | Re-derived line by line. `dagger.py`: 20,000/20,000 exact rational checks over θ ∈ [0,π], using the parametrisation t = tan(θ/4) |
| **(†) reduction for θ ∈ [π/2,π] "replace v ↦ −v, θ ↦ π−θ"** | ✗ **wrong as written** | That substitution does not preserve |u+v|²+|v+e^{2iθ}u|² or \|Q\| (`dagger.py`). **Correct reduction:** complex conjugation (u,v,θ) ↦ (ū, v̄, π−θ), which preserves LHS, sin θ, μ and \|Q\| exactly (verified). The *statement* (†) is true on all of [0,π]. My polynomial form in §3 needs no reduction at all |
| c_k formula; c_k < 0 for 1 ≤ k ≤ m−1 | ✓ | cot is strictly decreasing on (0,π), and both arguments (2k±1)π/2m lie in (0,π) |
| 4 − 2c₀ − 4/m < 4 − 8/π (R1 asked for a proof) | ✓ **proved** | cot x ≥ cos x / x ≥ (1 − x²/2)/x gives c₀ ≥ 4/π − π/(2m²) > 4/π − 2/m. Mathlib has `Real.sin_le` and `Real.one_sub_sq_div_two_le_cos` |
| Margins q = 12, 13 (s1 = m/2) | ✓ **exact** | `margins.py`: L − R = 7.636 − 5.176 = **+2.46**; q=13: **+3.29**. Matches R1 |
| Margins q = 16, 17 (s1 = 1) | ✓ **exact** | 7.362 − 5.037 = **+2.325**; 8.105 − 5.184 = **+2.921**. Matches R1. Exact rational π enclosure; all q ≤ 3000 checked |

Corrections and refinements to record for Round 3:
1. **s1 = 1 also covers q = 13** (L = 5.116 > R = 4.561). It fails only at q = 12, so 3a is needed only for q = 12. q = 13 can go either way.
2. **Choosing s1 = (odd part of m)**, i.e. M = 2^{v₂(m)} distinct angles, covers every q ≥ 12 with q ≡ 0,1 (mod 4). It never helps q = 8, 9 (§4).
3. **The ±4 antipodal term is self-cancelling in 3a.** With p_A, p_B the antipodal-pair counts, ΣD² = s + 2(p_A+p_B) and the weight sum equals s − 2(p_A+p_B). The worst case is therefore p_A = p_B = 0, so the "+4" in 3a can be dropped.

### 1.4 Lemma 4 (finite cases)
- `witness_K4_N13.txt` checks out: symmetric, labels in [0,6), balanced with d = 2, **0 rainbow K_4** (exhaustive, no symmetry assumed).
- `witness_K5_N21.txt` checks out: balanced with d = 2, **0 rainbow K_5**.
- **C_{m,s1} cannot replace the witnesses:** every odd s1 gives a rainbow K_4 in C_{6,s1} and a rainbow K_5 in C_{10,s1}. The witnesses are genuinely needed.
- **q = 8, 9:** my independent search (translation symmetry only, no unit or swap symmetry) confirms 0 rainbow K_8 in C_{28,1} and C_{28,7} (≈1.8·10⁵ nodes, 0.03 s), and 0 rainbow K_9 in C_{36,s1} for s1 ∈ {1, 3, 9} (≈1.27·10⁶ nodes, 0.24 s).
- **Symmetry facts R1's kernel checker relies on silently**, each of which needs a Lean proof (all verified in `symmetry_check.py`):
  - (i) Layer swap (x,0) ↦ (x+t,1), (y,1) ↦ (y+t+s1,0) is an automorphism up to the colour shift c ↦ c+2t+s1.
  - (ii) The units u ≡ 1 (mod 4), namely {1,5,9,13,17,25}, fix s1 = 7.
  - (iii) The orbit minima of Z₂₈∖{0} under these units are exactly {1,2,3,4,7,14,21}.
  - (iv) After a layer swap, a ≥ ⌈s/2⌉ = 4. This justifies the `nA < 4` cut.

---

## 2. Prior art (re-checked)
- Search results agree with R1: [AxCl24](https://arxiv.org/abs/2209.13867) covers q ≡ 2,3 (mod 4) with q ≥ 10 (q = 6, 7 "with more careful analysis"), and [ClWa23](https://arxiv.org/pdf/2303.15476) / [EJC version](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v30i3p17) covers K_4.
- I found nothing covering q ≡ 0,1 (mod 4), q ≥ 5.
- AC24's product lemma is exactly Lemma 1, so cite it there.
- Caveat: one search summary claimed the journal version states AC24's bound as q ≥ 8; this needs checking against the paper itself. Round 3 should also re-check arXiv listings from 2025–26 before claiming novelty.

---

## 3. BOTTLENECK B UNLOCK: Lemma 3 with zero trigonometry and zero π

The pieces are: an exact polynomial identity replacing (†), a rational cosine-polynomial weight, the bound μ² ≤ 2(1+Re z), and a final integer inequality. All of them are checked exactly and prototyped in Lean.

### 3.1 (†) as a polynomial identity (no half-angles, no case split)
Setup:
- For each r, let z_r = ω^{s1 r}.
- Pick any square root C + iS of z_r with S ≥ 0. Then C² + S² = 1, z = (C+iS)², and S = sin θ_r.
- Define G = |u+v|² + |v+zu|² − 2S(|u|²+|v|²) and Q = u² + 2uv + z̄v².

Then

$$4(1-S)\,|Q|^2 - G^2 \;=\; 4S(1-S)\,\bigl(|u|^2-|v|^2 + 2(C\,\mathrm{Im}(u\bar v) + S\,\mathrm{Re}(u\bar v))\bigr)^2 .$$

- Since 0 ≤ S ≤ 1, this gives **G ≤ 2√(1−S)·|Q| = μ|Q|**.
- The identity holds modulo C²+S²−1 *for every point on the circle*. `gen_lean_quotient.py` computes the exact 128-term cofactor, and division leaves remainder 0, so this is a symbolic proof, not just a random test. It is also tested 20,000/20,000 in `trigfree_cert.py`.
- Lean: `linear_combination (cofactor) * hCS`.
- This replaces the ũ, ṽ, U, V half-angle proof *and* the faulty θ > π/2 reduction.

### 3.2 Weight majorant with trivially nonpositive Fourier coefficients
Replace the exact weight 2 sin θ_r (whose cosine coefficients need the cot telescoping) by

$$W_r = \tfrac43 - \tfrac79\,\mathrm{Re}\,z_r - \tfrac19\,\mathrm{Re}\,z_r^2,\qquad W - 2S = \tfrac29\,(2S-1)^2(S+2)(1-S) \ge 0 .$$

- This is an exact factorization, using Re z = 1 − 2S² and Re z² = 2(Re z)² − 1.
- Then (1/m)Σ_r W_r|f̂(r)|² = (4/3)a − (7/9)r_{A−A}(s1) − (1/9)r_{A−A}(2s1) ≤ (4/3)a. Only character orthogonality is used, and this works for **any** s1.
- I found it by LP (`lp_explore.py`, exploratory floats). Degree J=2 is the smallest that keeps cutoff 16, and J=3 would also cover q = 13.
- Prior: α = 4/3, versus the exact 4/π ≈ 1.273.

### 3.3 μ-sum without Σ sin = cot
- μ_r² = 4(1−S) ≤ 4(1−S²) = 2(1 + Re z_r).
- Σ_{r=0}^{m−1} Re z_r = 0 (since s1 ≢ 0 mod m), and the r = 0 term is exactly 4.
- So **(1/m)Σ_{r≠0} μ_r² ≤ 2 − 4/m**.
- This is the same constant as 3a, so both subcases become one abstract lemma with parameters (α, β = 2 − 4/m):
  - **3a**: s1 = m/2, z = ±1, α = 1.
  - **3b**: any odd s1, α = 4/3.

### 3.4 Final inequalities: integer polynomials, positive coefficients after a shift
With m = q(q−1)/2, these are equivalent to L > 0 and L² > R² for ε = 0 (s = q) and ε = 1 (s = q−1):

| case | inequality | after q = q₀ + k, coefficients in k |
|---|---|---|
| 3b, ε=0 (q ≥ 16) | 2q³(q−7)² > 9(q²−q−4)(q²+q−4) | 94320, 127008, 29873, 2850, 123, 2 |
| 3b, ε=1 (q ≥ 16) | 2(q−1)²(q−6)² > 9(q²−q−4)(q−2) | 15264, 8970, 1445, 91, 2 |
| 3a, ε=0 (q ≥ 10) | q³(q−5)² > 2(q²−q−4)(q²+q−4) | 6768, 9860, 3568, 545, 38, 1 |
| 3a, ε=1 (q ≥ 10) | (q−1)²(q−4)² > 2(q²−q−4)(q−2) | 1540, 1144, 279, 28, 1 |

- `trigfree_cert.py` also checks the unsimplified inequality directly for 16 ≤ q ≤ 4000.
- **Trig-free cutoffs:** α = 4/3 fails only at q ∈ {4,5,8,9,12,13}, i.e. it covers q ≥ 16 exactly as R1's version does. α = 1 covers q ≥ 10. So q = 12, 13 use s1 = m/2, valid since m ≡ 2 (mod 4).

### 3.5 Lean prototype: `work/r2/Erdos811TrigFree.lean`
- Contents: `dagger_sq` (the identity), `dagger` (G ≤ 2√(1−S)√|Q|²), `weight_factor`, `weight_majorant`, `mu_sq_bound`, `final_3b_eps0/1`, `final_3a_eps0/1`.
- `lake env lean -DwarningAsError=true` takes **7.5 s**, with 0 errors and 0 warnings. `#print axioms` gives only `[propext, Classical.choice, Quot.sound]`.
- The remaining Lean work for Lemma 3 is the DFT layer: ZMod m characters, Parseval, convolution, and Cauchy–Schwarz over a Finset. These are standard; Mathlib has `Mathlib/Analysis/Fourier/ZMod.lean` with `ZMod.dft`.
- **No `Real.pi` bound, `Real.cot`, `Real.sin` or telescoping is needed anywhere.**

---

## 4. Bottleneck A (q = 8, 9): what fails, and the realistic route

These are negative results, each checked exactly:
1. **Fourier with the best twist.** For m = 28, 36 the smallest possible angle set is M = 4, giving c₀ = (1+√2)/2. Even then the q=8 bound fails: L = 1.771 < R = 3.743, or 2.87 after dropping the antipodal term. q = 9 also fails. The refinements still available (A∩B terms, r_{A−A} terms) are not sign-definite.
2. **Near miss.** A hypothetical colouring with all twists of order 2 (α = 1) would kill both q = 8 and 9, using the p_A/p_B cancellation of §1.3. But that requires m ≡ 2 (mod 4): ∞-balance forces G to have a cyclic Sylow-2 subgroup with [G:2G] = 2, and then the order-2 element lies in 2G when 4 | m. A 4-layer Z₂²×H variant (N = 4m+1) is balanced, but its rank-1 character fraction is 1/4, and the LHS/RHS budget fails (ms vs 3ms).
3. **Residue-count relaxations.** For every divisor d ≤ 9 of m, the counts per residue class (each class mod d must receive exactly m/d colours) are feasible. I checked this for every twist s1 *and every cross multiplier v* in the generalised family E01 = x + v·y (`quotient.py`, `quotient_v.py`). So no "small modulus" proof exists in this family.
4. **No physical-space counting proof.** The difference families D_A, D_B, A−B and A−B−s1 satisfy a(a−1) + b(b−1) + 2ab − O(s) ≤ 2m, which is tight at first order. The parity obstruction 2t = s1 (s1 odd, m even) prevents aligning them. So Fourier, or additive energy, is unavoidable for even m.

**Realistic route: verified kernel search.**
- R1's `scratch_r1/bench_k8.lean` with `by decide +kernel`, in place of `rfl`, passes all 7 orbit representatives in **≈ 1 m 57 s wall**, including Mathlib-free startup. `rfl` hits `maxHeartbeats` in `whnf`.
- Extrapolating by R1's node counts (37,777 vs 5,253), q = 9 would take **≈ 15 min**. This is an estimate, not measured.
- Speed-ups to try in Round 3:
  - Use `Nat.testBit`/`Nat.land` instead of `/ 2^c % 2` (kernel GMP-accelerated).
  - Use Array-free structural recursion with fuel.
  - Split per representative into separate theorems so they run in parallel under `lake build`.
- The soundness theorem for the checker needs §1.4 (i)–(iv).
- **Still open for Round 3:** a seconds-scale certificate. The best idea I did not finish is colour-driven exact-cover branching: each colour is realised by exactly one of its 2m+1 edges inside S. It should cut the tree sharply but is unmeasured.

---

## 5. Bottleneck C: what falls out for free

| FC statement | Status with R1 + R2 |
|---|---|
| `erdos_811.variants.k4` | witness_K4_N13 + Lemma 1 |
| `erdos_811.variants.clemen_wagner` (K_{13^k}, 6 colours, k ≥ 1) | **Exactly** witness_K4_N13 (N = 13!) + Lemma 1. Free |
| `erdos_811.variants.cliques` (q ≥ 10, q ≡ 2,3 mod 4) | Lemma 2 + Lemma 1. Also gives q = 6, 7 |
| `erdos_811.variants.axenovich_clemen` | **Free, and strengthened**, see below |
| `erdos_811` main (which H) / non-complete H | Not touched. Lemma 1's argument is clique-specific |

**Strengthened Axenovich–Clemen.**
- Statement: for odd ℓ ≥ 3, the sum colouring of K_{ℓ+1}, blown up by Lemma 1, has no rainbow K_p as soon as **p² − 3p ≥ ℓ**, i.e. p ≈ √ℓ + 3/2.
- AC24 Thm 3.3 uses p = ⌊√ℓ + 7/2⌋. Ours implies theirs because ⌊√ℓ+7/2⌋ ≥ √ℓ + 5/2 gives p² − 3p ≥ ℓ + 2√ℓ − 5/4 ≥ ℓ.
- Brute force (`ac_threshold.sh`, odd ℓ = 3…45): no rainbow K_{p*} in any case, with p* ≤ p_AC everywhere and strictly smaller for most ℓ (e.g. ℓ = 13: 6 vs 7; ℓ = 31: 8 vs 9).
- **The counting threshold is sharp for this colouring:** a rainbow K_{p*−1} exists in all tested ℓ except ℓ = 5 and ℓ = 41.
- Lean cost: almost nothing extra, since the Lemma 2 proof with q replaced by p is the same argument.

---

## 6. Recommended Round 3 architecture
1. **`Blowup.lean`:** Lemma 1 for cliques, plus the `ncard`/`Fin` transport to the verbatim FC statement.
2. **`OddSum.lean`:** Lemma 2 in the general form "rainbow K_p in K_{ℓ+1} ⇒ p² − 3p < ℓ". It yields `cliques` (q ≥ 6), `axenovich_clemen`, and odd m for `cliques_conjecture`.
3. **`EvenTwoLayer.lean`:** C_{m,s1} balance, the convolution identity, ZMod-DFT/Parseval, and the abstract (α, β) lemma using `Erdos811TrigFree.lean`. Instantiate 3a (q = 12, 13, s1 = m/2) and 3b (q ≥ 16, s1 = 1).
4. **`Finite.lean`:** the q = 4, 5 witnesses, which are small enough for `decide +kernel` over 715 / 20,349 subsets or a smarter checker, and q = 8, 9 by the verified searcher. This also gives `k4` and `clemen_wagner`.
5. Final theorem: `cliques_conjecture` by cases: q ≡ 2,3 (mod 4) / q ∈ {4,5,8,9} / q ∈ {12,13} / q ≥ 16.

## 7. Files (all new, in `work/r2/`)
- `rsearch.c`: independent exhaustive rainbow search (modes O / L / F) with a balance check.
- `margins.py`: exact π-enclosed margins (q ≤ 3000) and Lemma 2 counting.
- `dagger.py`: exact tests of (†), the conjugation reduction, and the failure of R1's reduction.
- `conv_identity.py`: the convolution identity on all 632 real rainbow K_4/K_5.
- `trigfree_cert.py`: the §3 certificate, including the positive-coefficient shifts.
- `gen_lean_quotient.py`, `cofactor.txt`: the symbolic cofactor for `linear_combination`.
- `Erdos811TrigFree.lean`: the Lean 4.36.0 prototype (compiles; standard axioms only).
- `quotient.py`, `quotient_v.py`: residue-count relaxations (all feasible, a negative result).
- `lp_explore.py`: exploratory LP for the cosine weights (floats; not a certificate).
- `symmetry_check.py`: soundness facts behind R1's q=8 kernel checker.
- `ac_threshold.sh`: the strengthened Axenovich–Clemen threshold check.

Nothing was committed or pushed.
