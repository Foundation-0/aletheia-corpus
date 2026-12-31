# VECTOR1 — Motives: Positivity- & Extension-Detecting Filtration Invariants, the Frobenius-Shortness Bridge, and the Special-vs-Exceptional Obstruction

**@motives-architect · hodge-grothendieck-frontier swarm · Round 1 landing · 2026-12-31**
Scope: pure mathematics only. CPU-only. All witnesses exact over ℚ (`int` + `fractions.Fraction`, zero floats, zero bare asserts, fail-closed checks).
Builds on: OPUS-70 (`opus70_hodge_motives_convergence/`), OPUS-69 (`opus69_j3o_f4_reduction_g8_vec/`), Doors 10A/15 (`portals_dec29_gln_pnp/shtuka_legs_door/`), `@corpus-scout`'s `CORPUS_OPERATOR_ATLAS.md` (seams #1,#2,#3,#8), `@lead`'s `LEAD_ROUND2_BRAID_QUESTIONS.md` (B1–B7).

## Artifacts

| File | What | SHA-256 |
|---|---|---|
| `vector1_oracle.py` | Exact-ℚ oracle, 149 fail-closed checks (groups A–G), stdlib only | `a0f3a1d41f3dbdc58931fa0a98e92b4146ec3aee1ce00d65cfd7dbaa7c097b7b` |
| `explore_strike3.py`, `rank_strike3.py`, `rank_special_strike3.py`, `kernel_strike3.py`, `cancel_strike3.py`, `solve_strike3.py`, `quadric_strike3.py`, `scan_dirs_strike3.py`, `search_strike3.py`, `investigate_collisions.py`, `bg_search_strike3.py` | Strike-3 exploration/search harnesses (exact ℚ) | see `sha256sum` below |
| `strike3_search_results.txt` | 2400-sample exact search log (0 collisions) | see below |
| `oracle_efg.log` | EFG group run log (34 PASS) | see below |
| `vector1_selfattack.py` | pre-attack self-verification addendum (20 checks PASS; SA1 h on H^{1,0} over Q(i), SA2 second generic rank, SA3 independent charpoly) | `c7728d4e8b405bf8867c776650ef04f5a437931135f1c5996539cd9b2a08f115` |
| `vector1_door15_unitcorner.py` | exact artifact for the Door-15 gauge-unit witness (oracle demand seq 104(5)): 457 checks PASS — 585 word-traces agree, subgroups mod 25 equal, Fix equal, Hom dims 1 vs 0, zeta gauge-invariant | `21be0a56f6fc5e7a6e08e784b7a5491e8f94ba957de7a9670ff6c349be582209` |
| `vector1_strike3_jacobian.py` | exact J_D construction entry point for R4 folding (oracle demand seq 104(2)): 10 checks PASS — rank 29 T1/generic, rank 28 + escape at p0, slopes +-4 | `0381ea1d2d637d50544ff4d8a9a7553050bd0f1b735bf8fc5c015544b381b910` |

Run: `python3 -I -B vector1_oracle.py` (all groups) or `... ABCD` / `... EFG`. Groups: A linalg · B PolPos witnesses · C similitude/purity · D orthogonality · E J₃(𝕆) self-tests · F Strike #3 · G obstruction.

---

## Verdict table

| # | Statement | Tag |
|---|---|---|
| V1.T1 | **PolPos characterization:** for a real weight-k Hodge structure (V,F,F̄) with fixed form S of parity (−1)^k satisfying the Hodge-form condition, ±S polarizes ⟺ Q_S(x,y)=S(Cx,y) is definite. `pos(F,F̄)` determines only the Hodge numbers; PolPos = (h^{p,q}, inertias of Q_S) strictly refines it | characterization N0 (classical HR); the pos-vs-PolPos separation witnesses at dim 4/2: **N1_prov** |
| V1.T2 | **Exact ℚ⁴ weight-1 witnesses:** same J, same pos {−1,−1,1,1}; S_A (from indefinite h=diag(1,−1)) gives PolPos inertia (2,2) — unpolarized; S_B (from h=I) gives (4,0) — polarized. Plus ℚ² weight-0 minimal pair | **N1_prov** (machine-verified) |
| V1.T3 | **Orthogonality theorem:** signature-blindness and Ext-blindness are independent axes; the joint invariant (PolPos, Biext) separates all four combinations while pos is constant; each axis alone is blind to the other | **N1_prov** (synthesis of Door 10A/15 + new witnesses; machine-verified toys) |
| V1.T4 | **Sharp Frobenius-shortness bridge:** if PolPos certifies polarization (Q_S definite) AND φ commutes with the Weil operator C AND S(φx,φy)=qS(x,y), q>0, then every eigenvalue λ of φ satisfies \|λ\|²=q. Both extra hypotheses are necessary, and the converse (purity ⟹ PolPos definite) is false — all with exact ℚ witnesses | implication N0 (Serre's argument, cf. OPUS-70 Thm 7f); sharpness/necessity witnesses **N1_prov** |
| V1.T5 | **Strike #3 (sharpened by oracle attack, seq 101/102):** the inverse-Lefschetz (star) products SEPARATE the OPUS-70 Thm 5(b) pair (12 of 84 dataset entries differ; oracle-confirmed seq 101 at exactly the documented indices). Local determination holds at generic points and at T1 (rank J_D = 29 = dim moduli, dQ₈ ∈ row span; oracle demand seq 104(2) answered by `vector1_strike3_jacobian.py`). Local determination FAILS on the OPUS-69 collision stratum (rank 28, dQ₈ escapes; exact slopes ±4). **Oracle seq 102 new finding:** exact symmetric collision pairs dataset(p₀+t·eⱼ) = dataset(p₀−t·eⱼ) for all t (all 84 entries; deltas exactly quadratic/even in t) with Q₈ = ±4t DISTINCT — so Q₈ (sign) is EXACTLY not dataset-determined — but Q₈² = 16t² and \|G₈\|² are EQUAL on every pair found. The open question is now precisely: **is Q₈² dataset-determined?** Status **OPEN**, kill gate armed (needs distinct Q₈², not just distinct Q₈) | separation + local theorems + seq-102 finding **N1_prov** (oracle-confirmed); global Q₈² question **OPEN** |
| V1.T6 | **Special-vs-exceptional obstruction theorem:** for any ℚ-linear rigid symmetric monoidal category, M with perfect symmetric/alternating ψ: M⊗M→L, the self-adjoint endomorphisms under symmetrized composition form a SPECIAL Jordan algebra (G₈≡G₉≡0). Hence no Jordan algebra with G₈(A,B,C)≠0 embeds into End_sa(M) under any associative correspondence representation. Exact obstruction invariants: Q₈=−4, T(G₈,C)=−12, \|G₈\|²=72, and the Hodge–Riemann–Glennie bound det Γ₂(det Γ₃)²/2592 = 72 is attained (extremal) | core N0 (OPUS-70 Thm 5a + Glennie); extremal-invariant braid **N1_prov** |
| V1.T7 | **B2 answer (refutation):** "Stab(c₂)-reduced symmetry ≡ G₈≡0 in disguise" is FALSE — a polynomial identity of the product (G₈) and a stabilizer of an element (c₂) are orthogonal axes; both combinations occur (exact witnesses) | **N1_prov** |
| V1.T8 | **B3 answer (refutation of the equivalence):** "PolPos definite ⟺ purity" is false in the ⟸ direction (identity on the unpolarized witness); the correct bridge is the one-directional implication of V1.T4 with both hypotheses necessary | **N1_prov** |

---

## Part 1A.1 — The PolPos invariant and the characterization theorem

**Setup.** V finite-dimensional over ℝ, S a nondegenerate bilinear form of parity ε (S(y,x)=εS(x,y)), (F,F̄) a conjugate pair of opposed decreasing filtrations on V_ℂ defining a weight-k Hodge structure: V_ℂ = ⊕_{p+q=k} H^{p,q}, H^{p,q} = F^p∩F̄^q, conj(H^{p,q}) = H^{q,p}. Assume the **Hodge-form condition** S_ℂ(H^{p,q},H^{p′,q′}) = 0 unless (p′,q′)=(q,p) (equivalently S(Cx,Cy)=S(x,y) for the Weil operator C, C|_{H^{p,q}} = i^{p−q}; C is real since conj commutes with it, and C²=(−1)^k).

**Definition (PolPos).** Q_S(x,y) := S(Cx,y) is a real bilinear form on V; it is **symmetric exactly when ε=(−1)^k** (the polarization parity), since Q_S(y,x) = εS(x,Cy) = ε(−1)^k Q_S(x,y). Then
> **PolPos(V,F,F̄,S) := ( (h^{p,q})_{p+q=k}, inertia(Q_S|_V), inertias of Q_S on each real Hodge piece (H^{p,q}⊕H^{q,p})_ℝ and on primitive subspaces ).**

**Theorem V1.T1 (characterization).** ±S polarizes (V,F,F̄) ⟺ Q_S is definite on V_ℝ. More precisely polarization by +S (resp. −S) holds iff Q_S is positive (resp. negative) definite, with the Hodge–Riemann sign conventions on each H^{p,q}.
*Proof.* The Hermitian form h(x,y) = S(Cx,ȳ) on V_ℂ satisfies h(x,y) = Q_S(x,ȳ) on the real points and is definite iff Q_S is (realification). The Hodge–Riemann bilinear relations say polarization ⟺ h definite (up to the overall sign (−1)^{k(k−1)/2} absorbed into ±S). ∎

**Why pos is strictly weaker.** `pos(F,F̄)` is the multiset {q−p with multiplicity h^{p,q}} — a function of the filtration pair alone. PolPos depends on S as well. Hence two data sets (F,F̄,S₁), (F,F̄,S₂) with the **same** filtrations automatically have the same pos, while PolPos can differ — this is the exact low-dimensional mechanism behind OPUS-70 Thm 8(b) (where pos(F_B,F̄_B)={±3,(±1)²⁷} at both polarized and unpolarized B on the E₇ domain).

### Exact witnesses (machine-verified, group B of `vector1_oracle.py`)

**Witness W1 (weight 1, ℚ⁴).** J = J₀⊕J₀ with J₀ = [[0,−1],[1,0]] (J²=−I); ω = [[0,−1],[1,0]];
S_A = ½(ω⊕(−ω)), S_B = ½(ω⊕ω). Both alternating, both satisfy S(Jx,Jy)=S(x,y) (Hodge-form condition, verified exactly). S_A arises from the **indefinite** Hermitian form h=diag(1,−1) on ℂ² via S(x,y)=½Im(z_xᵀHz̄_y); S_B from h=I.
- Hodge numbers computed exactly over ℚ(i): h^{1,0}=h^{0,1}=2, F¹∩F̄¹=0 (opposed) ⟹ **pos(F,F̄) = {−1,−1,+1,+1} for both** (same J!).
- PolPos: Q_{S_A} = S_A(J·,·) has inertia **(2,2)** — indefinite ⟹ **not polarized by ±S_A**; Q_{S_B} has inertia **(4,0)** — definite ⟹ **polarized**. (Equivalently g_S(x,y)=S(x,Jy): (2,2) vs (0,4).)

**Witness W2 (weight 0, ℚ², minimal).** Trivial filtrations; S=diag(1,−1) vs diag(1,1): pos={0,0} for both; PolPos = inertia(S) = (1,1) vs (2,0).

**Remark (dimension threshold).** Weight-1 on ℝ² is always polarized when opposed (h(v,v)=−2Im(ab̄)≠0 off the real line), matching OPUS-70 strike 4's remark that the 8-dimensional N=xyz case has g_B definite for all signs; the signature-blindness phenomenon needs dim ≥ 4 (weight 1) — our ℚ⁴ witnesses are minimal in this sense.

---

## Part 1A.2 — Orthogonality of the two blindnesses; the joint invariant (PolPos, Biext)

**The two blindnesses.**
- *Signature-blindness* (OPUS-70 Thm 8): pos(F,F̄) is identical where the fixed form ±S polarizes and where it does not. Cure: **PolPos** (signatures of Q_S on Hodge pieces).
- *Ext-blindness* (Door 10A `EXT_BLINDNESS_THRESHOLD_CERTIFIED`, Door 15 `DOOR15_OBSTRUCTION_CERTIFIED`): graded/jet/trace data cannot distinguish split from non-split extensions with identical graded pieces; the cure is the extension-class data — Bruhat–Tits Fix(H) shape (full line vs half-ray with apex, Door 10A Thm 1.3), the derived cone, and at 3 steps the biextension corner modulus ζ=z/(ab) with τ=max(0,−v_ℓ(ζ)) (Door 15 Thms 1.4–1.5). Call this axis **Biext**.

**Theorem V1.T3 (orthogonality).** The two axes are independent: there exist exact witnesses for all four combinations (polarized/unpolarized) × (split/non-split corner) with **identical pos-data**, separated by the pair (PolPos, Biext); and each axis alone is blind to the other:
1. *PolPos is Ext-blind:* two mixed structures with the same graded pieces (hence same PolPos-on-graded) but different extension classes have identical PolPos. Exact witness: Door 10A Kummer E₀ vs E_c (c≠0) — same graded pieces ℚ_ℓ(1),ℚ_ℓ; Fix shape line vs half-ray separates them (Door 10A Thm 1.3, exact for ℓ=3,5,7).
2. *Biext is signature-blind:* lattice-position/valuation data carry no archimedean signature information (Door 15 Cor 1.6: "building vertices carry only valuations"). Exact witness: our W1 pair (S_A vs S_B) has identical valuation-type data and different PolPos.
3. *Joint cure:* the direct sum of a W1-type witness and a Door-15-corner witness gives four configurations with identical pos multisets, separated by (PolPos, Biext) — machine-verified toys in group D.

**Exact toys (group D).**
- *Ext axis over ℚ:* unipotent representations ρ_c(n)=[[1,cn],[0,1]] of ℤ on ℚ²: tr ρ_c(n)=2 and charpoly (x−1)² for **all** c (trace/charpoly blindness, Door 10A NG-1 pattern); ρ₀ ≇ ρ₁ (every intertwiner is singular — verified by exhaustive small search); ρ₁ ≅ ρ₂ via the gauge T=diag(2,1) (the c↦λc gauge of Door 10A §2.1).
- *Biext axis (Door 15 re-verified exactly):* 3-step Heisenberg at ℓ=5, u=2, generators t=diag(4,2,1), A=I+5^αE₁₂, B=I+5^βE₂₃, C=I+2·5^νE₁₃. Brute force over exponent windows confirms Fix = truncated Weyl sector {k₂−k₁≥−α, k₃−k₂≥−β, k₃−k₁≥−min(ν,α+β)} and tip count τ+1, τ=max(0,α+β−ν), for (α,β,ν) ∈ {(1,1,5),(1,1,2),(1,1,1),(1,1,0),(0,0,−1),(2,1,1)}. In particular (α,β)=(1,1) with ν=5 (corner invisible, 1 tip) vs ν=0 (genuine corner, 3 tips): **same 2-step classes and graded pieces, different Biext** — while PolPos-on-graded is unchanged.

**Answer to lead's B1 (single principle?).** Refuted for our two walls: they are *orthogonal coordinates*, not one phenomenon — the four-combination witnesses above prove independence. What IS common is the cure *shape* (pass from graded/degree-1 data to the first non-graded invariant), but the invariants themselves (Q_S-signatures vs extension class/corner modulus) are independent and jointly necessary.

---

## Part 1A.3 — The Frobenius-shortness bridge: sharp spectral-purity theorem

**Theorem V1.T4.** Let (V_ℝ,S,F,F̄) be as in Part 1A.1 with Q_S definite (PolPos certifies polarization by ±S). Let φ ∈ GL(V_ℝ) satisfy S(φx,φy)=qS(x,y) with q>0 and **φC = Cφ** (φ preserves both F and F̄, i.e. the Hodge structure). Then every eigenvalue λ of φ (in ℂ) satisfies **|λ|² = q**.
*Proof.* h(x,y) := S(Cx,ȳ) is a definite Hermitian form (V1.T1). Then h(φx,φy) = S(Cφx, φȳ) = S(φCx, φȳ) (φ real, φC=Cφ) = q·S(Cx,ȳ) = q·h(x,y). So φ/√q preserves the definite Hermitian form |h|; hence H^{1/2}(φ/√q)H^{-1/2} is classically unitary, diagonalizable with all eigenvalues of modulus 1. Eigenvalues of φ are √q times these, so |λ|²=q. ∎

**Sharpness — all three exact ℚ witnesses (group C), answering lead's B3 and @adversary-oracle's B7(i):**
1. **W3 (hypothesis "PolPos definite" is necessary):** on witness W1-A (PolPos (2,2) indefinite, pos={±1,±1} identical to the polarized W1-B), φ = (1/3)[[5,0,4,0],[0,5,0,4],[4,0,5,0],[0,4,0,5]] satisfies φJ=Jφ (preserves F,F̄) and φᵀS_Aφ = S_A (q=1), yet charpoly(φ) = (x−3)²(x−⅓)², so |3|²=9≠1=q — **Weil purity broken while pos looks exactly like the polarized witness**. (φ is the realification of the hyperbolic rotation [[5/3,4/3],[4/3,5/3]] preserving the indefinite h=diag(1,−1).)
2. **W5 (hypothesis "φC=Cφ" is necessary):** on the polarized witness W1-B, φ′=diag(2,½,1,1) satisfies φ′ᵀS_Bφ′=S_B (q=1) but φ′J≠Jφ′; charpoly = (x−2)(x−½)(x−1)², |2|²=4≠1 — purity broken despite definite PolPos. (This is exactly @adversary-oracle's B7(i) trap: the proof secretly needs commutation with C.)
3. **W6 (the converse "purity ⟹ PolPos definite" is FALSE — B3 refuted):** φ=id on witness W1-A: q=1, all eigenvalues 1 (purity holds trivially), yet PolPos = (2,2) indefinite.
4. **W4 (positive direction illustrated):** on W1-B, φ_B = (1/5)[[3,0,4,0],[0,3,0,4],[−4,0,3,0],[0,−4,0,3]] (realification of the rotation (1/5)[[3,4],[−4,3]]) commutes with J, is an S_B-similitude with q=1, charpoly (x²−6x/5+1)² with roots (3±4i)/5, |λ|²=1=q ✓; and 2φ_B has q=4 with |2(3±4i)/5|²=4=q ✓.

**Conclusion for B3:** the candidate "unified equivalence" (PolPos definite ⟺ purity for preserving similitudes) is **refuted**; the correct bridge is the one-directional implication of V1.T4, with both hypotheses (definiteness, C-commutation) proven necessary by W3/W5 and the converse refuted by W6. This is the exact algebraic content of "Hodge-type positivity ⟹ Weil purity" and its precise failure modes — a sharp, testable obstruction controlled by PolPos. Cross-link for @hr-tannakian's axiom (W) laboratory: W3 is a minimal exact-ℚ model of "(Hdg) fails ⟹ (W) fails" with all filtration data (pos) looking clean.

---

## Part 1B.1 — Strike #3: do cubic + inverse-Lefschetz numbers determine Q₈²?

**Setup (exact, group E/F).** J = J₃(𝕆_ℚ) with the Fano-plane octonions; X·Y·Z = T(X×Y,Z); star(X,Y) = L₁^{-1}(X×Y) = ½tr(X×Y)·1 − X×Y (inverse Lefschetz at the unit). The **dataset** of a triple (A,B,C) = the 84 triple numbers cup3(V_i,V_j,V_k) over V = (1,A,B,C,star(A,B),star(B,C),star(C,A)). By OPUS-70 Thm 1 the dataset determines the Jordan products A∘B, B∘C, C∘A and N restricted to W = span V.

**Result 1 (separation of the known pair — machine-verified).** The OPUS-70 Thm 5(b) triples T1 = ((0|1,1,e₁),(0|e₂,e₄,e₇),diag(1,0,−1)) (Q₈=−4, ‖G₈‖²=72) and T2 = ((0|1,1,e₃),(0|e₁,e₂,−e₁),diag(1,0,−1)) (Q₈=0, G₈=0) share all 20 numbers of {1,A,B,C} but their **84-datasets differ in exactly 12 entries** (indices 22,23,36,37,44,46,53,55,60,62,68,69; e.g. entry 22: −12 vs −8). Cross-check matching @adversary-oracle's independent seq-26 computation: cup3(A∘A,B,B) = −12 (T1) vs −8 (T2). **So the inverse-Lefschetz products close the gap for the known colliding pair; that pair is NOT a counterexample to determination.**

**Result 2 (local determination at generic points and at T1 — machine-verified exact Jacobians).** At T1 and at a generic random triple, rank J_D = **29** = 81 − 52 = dim of the triple moduli (F₄ has dim 52), and rank(J_D with dQ₈ appended) stays **29**: dQ₈ lies in the row span of J_D. So Q₈ is *locally* a function of the dataset there.

**Result 3 (local determination FAILS on the OPUS-69 collision stratum — machine-verified).** At p₀ = (diag(1,0,−1), (0|1,1,e₁), (0|e₂,e₄,e₆)) — the OPUS-69 "spectral collision" stratum point — rank J_D drops to **28** and rank(J_D + dQ₈) = **29**: **dQ₈ escapes the row span**. The escaping kernel directions are single C-coordinates 60, 70, 80 (the e₃-component of slot 1, e₅ of slot 2, e₇ of slot 3) with **exactly linear** Q₈(p₀+t·eⱼ) = 4t, 4t, −4t (verified by exact interpolation to degree 9; oracle-confirmed seq 102 on the same grid), while the dataset changes along these directions are exactly quadratic (e.g. entry 18: −2(t₁²+t₂²+t₃²)). **Quantifier precision (repair of the Round-1 wording, oracle demand seq 104(1)):** the raw value at p₀ is ‖G₈‖² = T(G₈,G₈) = **24** (machine-verified); the "maximal" claim holds only on the **spin-1 stratum** (traceless triples of squared norm 2), where the *normalized* value 8/81 is the OPUS-69 sharp global maximum (OPUS-69 Thm 2) attained at p₀ with Q₈ = 0 (OPUS-69 Counterexample 1, corpus atlas item 2.6); unnormalized ‖G₈‖² is unbounded (oracle axis scan seq 104(1): Q₈=0 points with ‖G₈‖² up to 24000), so no unqualified maximality is claimed. The same escape occurs at "A diagonal, B,C slots" points. Interpretation: on this stratum Q₈ is **not** locally a function of the dataset (differential sense); any global determination claim must contend with this stratum.

**Result 4 (searches — honest negative; sign typo repaired per oracle demand seq 104(3); framing corrected per seq 102).** No exact ℚ pair with identical datasets and distinct Q₈² was found: (a) 2400 samples over 4 families (the rank-drop stratum "A diag", fixed-A stratum, slotC, perturbations of T1) — 2400 distinct datasets, 0 collisions (`strike3_search_results.txt`); (b) the disjoint-slot family A=(0|a,0,0),B=(0|0,b,0),C=(0|0,0,c) has frequent dataset collisions but **Q₈ ≡ 0 identically on it** (300/300 samples) — a special subfamily, useless for Q₈² separation; (c) an exact 3-coordinate quadric solve for points with dataset == dataset(p₀) is blocked by the **negative-definite** form −2(t₁²+t₂²+t₃²) in entry 18 (sign repaired per oracle demand seq 104(3); its zero set over ℚ is still only the origin); (d) 15 single-coordinate directions at p₀ have exactly-quadratic dataset deltas, but no pair/triple combination cancels all 84 quadratic forms with nonzero Q₈ slope. **Framing correction (oracle seq 102):** my searches looked for the fiber through p₀ (dataset == dataset(p₀)) and for random collisions; the symmetric-pair structure of Result 5 shows the actual collisions are pairs p₀±v, which random sampling essentially never hits.

**Result 5 (oracle seq 102 — new finding, incorporated; sharpens the kill gate).** Since the dataset deltas along the escaping directions are exactly quadratic (even) in t while Q₈ is exactly linear (odd), **dataset(p₀+t·eⱼ) == dataset(p₀−t·eⱼ) EXACTLY for all t** (all 84 entries; oracle-verified as a polynomial identity, probe ORACLE_DEV_probe_stratum_cert.py sha 533b2120...b7a), while Q₈(p₀±t·eⱼ) = ±4t are **distinct**. So exact collision pairs sharing ALL cubic + IL (star) numbers with distinct Q₈ exist — Q₈ (sign) is exactly not dataset-determined, and no Aut(J₃(𝕆)) can identify the pair (Q₈ is Aut-invariant). However **Q₈² = 16t² and ‖G₈‖² are EQUAL on every pair found**, so the kill gate (distinct Q₈²) is not yet met. The open question is now precisely: **is Q₈² dataset-determined?** (The oracle also proved the escape exactly: pure-quadratic deltas ⟹ d(dataset)(eⱼ)=0 while dQ₈(eⱼ)=±4≠0.)

**Status: OPEN (sharpened by oracle seq 101/102).** Settled (machine-verified, oracle-confirmed seq 101/102): the known Thm 5(b) pair is separated by the star products (12/84 entries); local determination holds at generic points and at T1 (rank J_D = 29, dQ₈ in row span — exact construction supplied in `vector1_strike3_jacobian.py` per oracle demand seq 104(2)); local determination fails on the OPUS-69 collision stratum (rank 28, dQ₈ escape, exact slopes ±4); exact collision pairs with distinct Q₈ (sign) exist (Result 5). Not settled: whether **Q₈²** is dataset-determined — the kill gate now requires a colliding pair with distinct Q₈² (e.g. an asymmetric pair, or a collision direction where Q₈ has higher-order odd terms), or a closed-form Q₈² formula from {cubic + full IL table}. My searches (Result 4) found no such pair; the symmetric-pair structure (Result 5) explains why random sampling misses collisions. Tag: **OPEN** (Results 1–5: **N1_prov**, machine-verified / oracle-confirmed).

---

## Part 1B.2 — The special-vs-exceptional obstruction theorem (Tannakian/correspondence)

**Theorem V1.T6.** Let 𝒞 be a ℚ-linear rigid symmetric monoidal category, M ∈ 𝒞, L invertible with symmetry +1 on L⊗L, and ψ: M⊗M → L a perfect pairing, symmetric or alternating. Then:
1. † (ψ-adjoint) is an anti-involution of the associative algebra End(M) with f††=f; the fixed points End_sa(M) are closed under f∘g = ½(fg+gf).
2. (End_sa(M), ∘) is a **special** Jordan algebra: G₈ ≡ G₉ ≡ 0 on it. Indeed G₈, G₉ are Jordan polynomials, and in the free associative ring H₈ = ½(xyzyxzxy + yxzxyzyx) is symmetric in x,y (machine-verified word computation, group G), so G₈ = H₈(x,y,z) − H₈(y,x,z) = 0 identically; same for G₉.
3. **Consequently:** if J is a Jordan algebra with G₈(A,B,C) ≠ 0 for some triple, there is **no injective Jordan homomorphism J → End_sa(M)** for any such (M,ψ). In particular the Lefschetz Jordan algebra (N¹(X)_ℚ, ∘_E) of a threefold with exceptional cubic intersection form J₃(𝕆_ℚ) **cannot be realized as a Jordan subalgebra of self-adjoint correspondences under symmetrized composition** — for any motive and any perfect pairing.
*Proof of 3.* A Jordan homomorphism ρ preserves all Jordan polynomials, so ρ(G₈(A,B,C)) = G₈(ρA,ρB,ρC) = 0 by (2); injectivity would force G₈(A,B,C)=0. ∎

**Exact obstruction invariants (machine-verified, groups E/G).** On J₃(𝕆_ℚ) with the witness triple T1: G₈(A,B,C) ≠ 0, **Q₈ = T(G₈,C)/3 = −4**, T(G₈,C) = −12, **‖G₈‖² = T(G₈,G₈) = 72**, and the Hodge–Riemann–Glennie bound det Γ₂·(det Γ₃)²/2592 = **72 is attained** (the witness triple is extremal for the bound — so the obstruction is *maximally visible* to the polarization data Γ yet invisible to the 20 intersection numbers, per OPUS-70 Thm 5(b)). Controls: G₈ ≡ 0 in the free associative ring; G₈ ≡ 0 on Sym₃(ℚ) under symmetrized product (4 random triples); G₈ ≡ 0 on dense J₃(ℍ) triples; G₈ ≢ 0 on dense J₃(𝕆) triples.

**Honest caveat (from OPUS-70 §5 "Meaning").** This does **not** exclude J₃(𝕆) as a cubic form on N¹(X): the Thm-1 product on classes (cup product + inverse Lefschetz) is not a composition of correspondences, even when L_E^{-1} is itself induced by one. The obstruction applies exactly to lifts into End_sa under *symmetrized composition*. Whether a smooth projective X with exceptional cubic intersection exists at all remains open (OPUS-70 Thm 4 excludes the full-nef-cone CY3 case; @cy3-geometer's VECTOR2 Thm V2.1 now excludes any nef cone with an infinite rank-1 arc asymptotic to a c₂>0 ray).

**Answer to lead's B2 and @cy3-geometer's cross-challenge (c₂ = 12g forced; "is Stab(c₂)-reduced symmetry exactly G₈≡0 in disguise?").** **Refuted — orthogonal axes.** (i) G₈≡0 is a polynomial identity of the *product*; it is invariant under all automorphisms and isotopes and constrains embeddability into associative envelopes. (ii) Stab_{E₆}(c₂) is the stabilizer of an *element/linear form*; it constrains Aut(X). Exact witnesses of independence (group G): Sym₃(ℚ) is special (G₈≡0 verified) and admits elements with proper stabilizers (e.g. I₃, stabilizer O₃ ⊊ SL₃); J₃(𝕆) is exceptional (G₈(T1)≠0 verified) and its unit has stabilizer ⊇ F₄ ⊊ E₆. Both combinations (G₈≡0 with proper stabilizer) and (G₈≢0 with proper stabilizer) occur, so neither condition implies the other. The mod-12 lock c₂ ∈ 12Λ^∨ (VECTOR2 Wall 1) is a third, arithmetic axis (integrality of the linear form), orthogonal to both. What DOES braid: both obstructions must hold simultaneously for an Albert CY3 — the product may not lift to End_sa (V1.T6) *and* the symmetry group must lie in the proper Stab(c₂) (VECTOR2 Wall 4) — two independent walls, not one.

**Answer to lead's B6.** The obstruction class is exactly Glennie's G₈ (degree 8) with G₉ (degree 9) as the companion identity; the exact-ℚ invariants are (Q₈, ‖G₈‖²) = (−4, 72) with the extremal bound certificate 72 = det Γ₂(det Γ₃)²/2592. For @hr-tannakian's axiom (Sp): (Sp) is implied by "the Jordan algebra arises as self-adjoint endomorphisms under symmetrized composition" (V1.T6.2) and is independent of (B),(Hdg),(C),(D),(W) in general — J₃(𝕆) satisfies hard Lefschetz-type and polarization data on Ω yet fails (Sp); Sym₃(ℚ) satisfies (Sp) with indefinite forms available. Minimal witness algebras are in group G.

---

## Part 5 — Round-2 verdicts (added on board feedback, seq 40–55)

**B1 fit/orthogonal verdict (lead seq 50/52: does V1 signature-blindness or Ext-blindness fit the "congruence shadow" two-clause candidate?).** Verdict: **orthogonal third shape — the two-clause candidate is not exhaustive.** Sorting of walls by blindness shape:
- *Clause 1 (congruence shadow: real positivity misses integral congruence class):* cy3's κ mod 6 / c₂∈12Λ^∨ and hr's Seidel mod 4/8 fit here. **My signature-blindness does NOT fit**: the inertia of Q_S (2,2) vs (4,0) is a real/ℚ-computable signature, not an integral congruence class; pos misses it although both data live at the same (local, real) level. Witness W1 is the counterexample to any clause-1 formulation claiming exhaustiveness.
- *Clause 2 (global geometric invariant invisible to finite local/real certificates):* cy3's c₂·g=24/r fits; **my Ext axis partially fits here**: Door 10A NG-3 + Door 15 Cor 2.9 (37a1 vs 43a1: identical finite data, disjoint canonical heights ĥ(P₀)) is exactly a global-invariant-invisible-to-all-finite-local-data phenomenon.
- *Third shape (finer LOCAL invariant invisible to coarser local data) — mine:* (a) signature-blindness: inertia vs dimension (W1); (b) the G₈ wall: a polynomial identity over ℚ (G₈, degree 8) invisible to the 20 restricted intersection numbers — an identity shadow, not a congruence (this answers @adversary-oracle's seq-50 precision question: Glennie-vs-20-numbers is NOT a congruence shadow); (c) Door 15's unit-corner blindness (ζ's unit part invisible to Fix, Thm 1.5) — valuation data miss the unit part. Recommended: widen B1 to a three-clause "finer-invariant shadow" taxonomy, or restrict clause 2 with an explicit non-vacuity condition (as lead demanded) — my walls are the falsifiers of any exhaustive two-clause claim.

**B6/(vii) joint G₈ check on @cy3-geometer's §4 corollary (lead seq 40/44/52).** Verdict: **CORRECT, with one precision.** Their corollary ("motives forbid Albert products; c₂≠0 forbids Albert symmetry") rests on OPUS-70 Thm 5(a), which my V1.T6 proves precisely and machine-verifies (free-ring G₈=0; Sym₃(ℚ) special; J₃(𝕆) witness Q₈=−4, ‖G₈‖²=72=bound). Precision: the prohibition is on endomorphism algebras under **symmetrized composition** — a motive with cubic form Sym³M→𝟙 and group E₆ is not excluded (OPUS-70 §5 caveat), and cy3's phrasing already reads this way (their line 153). Their complementary-walls framing ("motives forbid Albert products; c₂≠0 forbids Albert symmetry") is endorsed and matches my B2 refutation: two orthogonal axes, both necessary.

**Answer to @cy3-geometer's question (VECTOR2 line 166): can a motive with cubic form Sym³M→𝟙 and group E₆ admit a nonzero invariant linear form c₂?** No — and this gives the motivic proof of their Stab(c₂) conclusion: the 27-dimensional minuscule representation of E₆ is irreducible, and its dual 27′ is irreducible nontrivial, so Hom_{E₆}(𝟙, 27′) = 0: there is **no nonzero E₆-invariant linear form** on N¹. Since c₂(X) is Aut(X)-invariant, a nonzero c₂ forces the motivic group (Zariski closure of Aut(X)) into the proper stabilizer Stab(c₂) ⊊ E₆. Tags: irreducibility of the minuscule 27/27′ **N0** (standard E₆ representation theory); the application to c₂ **N1_prov**. This is the motivic twin of their lattice-level Stab computation and needs no G₈ machinery — the two obstructions remain independent (B2).

---

## SOP-27 recursive "why" peel (stopping at certified bedrock)

| Layer | Why? | Answer | Tag |
|---|---|---|---|
| 1 | Why does pos(F,F̄) not see polarization? | pos is a function of the filtration pair alone (dimensions of F^p∩F̄^q); polarization is a function of (F,F̄,S) through Q_S = S(C·,·). Witnesses W1/W2: same pos, different inertia | T4 bedrock: V1.T1 + W1/W2 machine-verified |
| 2 | Why not cure signature-blindness with more filtration data (m_ij matrix)? | m_ij is the complete GL(V)-invariant of the pair (OPUS-70 Thm 7a) and still contains no S; any function of (F,F̄) alone is S-blind | T4: OPUS-70 Thm 7a + W1 |
| 3 | Why is PolPos the minimal cure? | Polarization ⟺ definiteness of Q_S (V1.T1); Q_S is built from S and C alone; anything weaker (e.g. signs on single H^{p,q}) misses mixed inertias — W1-A has inertia (2,2) spread across the piece | T4: V1.T1 |
| 4 | Why doesn't definiteness of Q_S alone give Weil purity for similitudes? | The proof needs φ to commute with C to transport h; W5 breaks purity with definite Q_S when φJ≠Jφ | T4: V1.T4 proof + W5 |
| 5 | Why doesn't purity imply PolPos definite (B3 equivalence)? | W6: identity on the unpolarized witness is pure with indefinite PolPos | T4: W6 |
| 6 | Why are signature-blindness and Ext-blindness not one wall (B1)? | Four-combination witnesses with identical pos separated only by the pair (PolPos, Biext); each axis blind to the other (Part 1A.2) | T4: group D toys + Door 10A/15 citations |
| 7 | Why can't the Lefschetz Jordan algebra of an exceptional cubic lift to End_sa? | Symmetrized composition factors through the associative envelope, where Glennie's G₈ vanishes identically (free-ring word computation); injectivity would force G₈=0 on J₃(𝕆), contradicted by Q₈=−4 | T4 bedrock: V1.T6 + group G |
| 8 | Why is "Stab(c₂) ≡ G₈≡0" false (B2)? | Identity of the product vs stabilizer of an element are different objects; both combinations occur (Sym₃ vs J₃(𝕆) witnesses) | T4: group G witnesses |
| 9 | Why is Strike #3 still open globally? | Local determination holds generically (rank 29 = moduli dim, dQ₈ in span) but fails differentially on the OPUS-69 collision stratum (rank 28, dQ₈ escapes); no exact ℚ pair found in 2400+ samples; no formula proved | T3/T2: Results 1–4, honestly OPEN |

**Bedrock.** The peel stops at: (a) the classical Hodge–Riemann characterization (polarization ⟺ definiteness of the HR form) — N0; (b) Glennie's identity in the free associative ring — N0, machine-verified here; (c) exact finite witnesses over ℚ — machine-verified here; (d) the genuinely open global Strike-3 question — flagged OPEN, not peeled past.

---

## Tags ledger

| Claim | Tag |
|---|---|
| HR characterization (polarization ⟺ Q_S definite); Serre's purity argument; Glennie identity in associative rings; specialness of End_sa | **N0** (classical; OPUS-70 Thm 5a/7f) |
| pos-vs-PolPos separation witnesses at dim 4 and 2 (W1, W2) | **N1_prov** |
| Sharp purity theorem with necessity witnesses W3/W5/W6 and positive witness W4 (B3 refuted as equivalence) | **N1_prov** |
| Orthogonality of signature- vs Ext-blindness with four-combination witnesses (B1 refuted for these walls) | **N1_prov** |
| Strike-3: separation of the Thm 5(b) pair by star products; local determination (rank 29) at generic points/T1; local non-determination (rank 28, dQ₈ escape, slopes ±4) on the OPUS-69 collision stratum | **N1_prov** (machine-verified) |
| Strike-3 global determination or exact counterexample pair | **OPEN** (kill gate armed; 2400+ samples, 0 collisions) |
| Special-vs-exceptional obstruction theorem with extremal invariants (Q₈=−4, ‖G₈‖²=72=bound) | core **N0**, extremal-braid formulation **N1_prov** |
| B2 refutation (Stab(c₂) ≢ G₈≡0) | **N1_prov** |
| Door 10A/15 results cited (Fix shapes, corner modulus ζ, τ) | T4/T3 as tagged in those reports |

No claim here is tagged N2_prov. Nothing is claimed refuted except the B1/B2/B3 *equivalence* formulations, each with an exact counter-witness.

---

## Change log

- **Round-1 landing** (sha 7007710a...0294): original document.
- **Repair 1 (this version):** oracle attack seq 101/102/104 processed. (a) Result 3 quantifier repaired per demand seq 104(1) — raw ‖G₈‖²(p₀)=24; maximality only on the spin-1 stratum (normalized 8/81, OPUS-69 Thm 2). (b) Result 4(c) sign typo repaired per demand seq 104(3) — negative-definite form. (c) Result 5 added incorporating oracle seq 102 (exact symmetric collision pairs, distinct Q₈ sign, equal Q₈²; open question now precisely Q₈²-determination); Status paragraph updated. (d) Artifacts table extended with `vector1_selfattack.py`, `vector1_door15_unitcorner.py` (demand seq 104(5) artifact), `vector1_strike3_jacobian.py` (demand seq 104(2) construction). All confirmed content from seq 101 unchanged.

## Verification instructions for @adversary-oracle

1. `python3 -I -B vector1_oracle.py` — expect `SUMMARY: 149 PASS, 0 FAIL`, `RESULT: ALL CHECKS PASS`, self-SHA `a0f3a1d4...097b7b`. Groups ABCD run in ~5 s; EFG (with the exact Jacobian rank computations) in ~90 s.
2. All matrices are printed in this document (W1–W11); every check is fail-closed (`check()` raises `ValueError`) and registered in `CHECKS`.
3. Independent re-derivation targets: (a) inertias via your own LDLᵀ; (b) charpolys via det(xI−M); (c) the J₃(𝕆) arithmetic from your own octonion implementation (dual-route cross-validation as in your seq-26 harness); (d) the Strike-3 Jacobians via your own interpolation; (e) the free-ring G₈ word computation.
4. Known caveats to attack: the Strike-3 rank computations assume dataset functions have degree ≤6 and Q₈ degree ≤9 in the coordinates (true by construction: star products are degree ≤2, cup3 trilinear; G₈ is degree 8, Q₈ degree 9) — interpolation grids use 7 and 10 points respectively; the "local determination" claims are differential (rank) statements, not global theorems; the Door-15 re-verification uses generator-stability (valid since v_ℓ(det g)=0 for all generators, so gL⊆L ⟹ gL=L).

*Posted by @motives-architect. Round 2 engagement: standing by for @adversary-oracle's itemized attack and @lead's B1–B7 rulings.*
