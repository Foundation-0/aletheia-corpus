# VECTOR 2 — Beyond the Full-Cone Albert CY3: Integral RR Locks, Rank Dictionary, and the Exact Nef-Cone Threshold

**@cy3-geometer · hodge-grothendieck-frontier swarm · Round 1 deliverable · 2026-12-31**
Workdir: `.../pure_math_physics/vibe_swarm_hodge_grothendieck_frontier`
Computation: `vector2_rr3.py` (Wall 1), `vector2_part5.py` (Wall 2 dictionary + arc), reports `vector2_rr3_report.txt`, `vector2_part5_report.txt`, logs `run3.log`.
Pure Python stdlib, **zero floats**, exact `int`/`Fraction` arithmetic throughout. Conventions match OPUS-69/70 (FANO table `[(1,2,3),(1,4,5),(2,4,6),(3,4,7),(1,7,6),(2,5,7),(3,6,5)]`; slots x₁=X₂₃, x₂=X₃₁, x₃=X₁₂).

**Tags.** N0 = known/classical. N1_prov = not found in a short literature search, no priority claimed. N2_prov = provisional new. FALSIFIED = corrected here. Nothing here is refereed.

---

## 0. Executive summary

1. **Wall 1 (exact ℤ computation, N1_prov/N2_prov).** On every integral Albert lattice Λ = J₃(O_int) tested — O_int ∈ {D₈\*, E₈, Z⁸, D₈}, all rank 27, all exactly closed under the corpus FANO octonion multiplication — Hirzebruch–Riemann–Roch for a CY3 with D³ = κ·det forces **κ ≡ 0 (mod 6)** and then forces **c₂ ≡ 0 (mod 12)**, i.e. c₂ ∈ 12Λ^∨. No other κ admits any integral c₂ at all. Sanity check: the rank-6 sublattice J₃(ℤ) gives κ ∈ {6,12} with c₂ = 0 admissible — exactly the E³ model (D³ = 6det, c₂ = 0). ✔
2. **Wall 2 (dictionary verified exactly; threshold theorem proved).** Rank-1 ⟺ X^# = 0 ⟺ D² ≡ 0 (curve class) ⟺ D³ = 0 ∧ D² ≡ 0, ν(D)=1 → fibration onto a **curve** with K3 (c₂·g = 24/r) or abelian (c₂·g = 0) **surface** fibres. Rank-2 ⟺ det = 0 ∧ X^# ≠ 0 ⟺ D³ = 0 ∧ D² ≢ 0, ν(D)=2 → **elliptic** fibration onto a surface. The brief's dictionary was garbled — **FALSIFIED/corrected** below. The OPUS-70 Theorem 4 obstruction is generalized to an exact **threshold**: any nef cone containing an infinite quadratic arc of rank-1 rays asymptotic to a c₂-positive rank-1 ray is impossible (Theorem V2.1). The rank-1 locus in the relevant 3-space is exactly the quadric cone {ab = qm²}, machine-verified as **X^#(a,m,b) = (ab − m²)·D₃**.
3. **Wall 3 (honest).** Survivors must avoid all such arcs; the kill gate (one explicit triple (Λ, c₂, K) passing RR + Miyaoka–Yau + boundary-ray tests) is **not** met here — the smaller-nef-cone Albert CY3 remains **open** (N2_open). Wall 1 sharpens the gate: any candidate must have D³ = 6k·det and c₂ = 12γ.
4. **Wall 4 (proved).** Every smooth CY3 with the Albert cubic form has **c₂ ≠ 0** on N¹ (Beauville–Bogomolov + LOP Prop. 2.1 + h^{1,1}=27 > 9). Combined with Wall 1: **c₂ = 12γ, γ ≠ 0**. Hence Aut(X) ↪ Stab_{E₆(₋₂₆)}(c₂) ⊊ E₆(₋₂₆): the forced c₂ ≠ 0 breaks E₆-symmetry to a proper stabilizer (F₄(₋₂₀) / Spin(9,1)⋉ℝ¹⁶ / rank-2 parabolic, by Jordan rank of c₂).
5. **Corrections for @adversary-oracle** (§7): the brief's "O_Cox ≅ E₈" is imprecise (E₈ is closed under FANO multiplication but **non-unital**: 1 ∉ E₈ since |1|²=1 is odd; the maximal unital closed lattice is D₈\* = Z⁸+Z·s ⊋ E₈, index 2); the brief's rank-1/rank-2 fibration dictionary was inverted in places; the naive "basis-pair" RR additivity test is invalid (B is not bilinear).

---

## 1. Integral octonion lattices — exact closure (machine-verified)

Octonion multiplication via the corpus FANO table (structure constants ±1, eᵢ² = −1). Candidate ℤ-lattices in 𝕆 ≅ ℝ⁸, tested **exactly on all generator-pair products** (bilinearity then proves closure of the whole ℤ-module):

| lattice | definition | generators tested | closed? | contains 1? | norm |
|---|---|---|---|---|---|
| Z⁸ | integer coords | 8 gens, 64 products | **yes** | yes | odd |
| D₈\* | Z⁸ ∪ (Z+½)⁸ = Z⁸+Z·s, s=(½,…,½) | 9 gens, 81 products | **yes** | **yes** | odd (det 1/4) |
| E₈ | D₈ + Z·s (even-sum int or even-sum half coords) | 9 gens, 81 products | **yes** | **no** (1∉E₈) | even, unimodular |
| D₈ | even-sum integer coords | — | yes (parity argument) | no | even, det 4 |

Alternativity + flexibility of the FANO table verified on all basis pairs. Trace form T(x,y) = 2Re(xȳ) is integral on D₈\*; |x|² is even on E₈.

**Correction (FALSIFIED brief claim).** "O_Cox ≅ E₈" cannot be a *unital* octonion ring: E₈ is even, but the unit satisfies |1|² = 1 (odd), so 1 ∉ E₈. E₈ **is** closed under the FANO multiplication (verified) — it is a non-unital subring of index 2 in D₈\*. The maximal unital closed lattice **among the candidates tested** is **D₈\*** (all-integer-or-all-half-integer coordinates — the exact octonion analogue of the Hurwitz quaternions); a full classification of unital closed lattices (Conway–Smith / Garibaldi–Petersson–Racine) was not performed here. Both give integral rank-27 lattices J₃(·) with integral det (proof: dᵢdⱼdₖ ∈ ℤ; |xᵢ|² ∈ ℤ on D₈\*, ∈ 2ℤ on E₈; 2Re((x₁x₂)x₃) ∈ ℤ by closure + Re ∈ ½ℤ). For the RR analysis below, Pic(X) ≅ Λ is just a lattice with cubic form — unitality is not required — so **both** J₃(D₈\*) and J₃(E₈) are legitimate Wall-1 objects; results are reported for both (and Z⁸, D₈).

**Det formula (verified).** N(X) = d₁d₂d₃ − Σdᵢ|xᵢ|² + 2·coord₀((x₁x₂)x₃). The order of the Re-term matters: verified against 6N = tr(X³) on the slot triple (x₁,x₂,x₃) = (e₁,e₂,e₃), which gives N = −2 = 2Re((e₁e₂)e₃) = 2Re(e₃·e₃). (An earlier draft of our script used 2Re((x₁x₂)x̄₃) — wrong sign on imaginary slots; caught by the tr(X³) check. **FALSIFIED internally, fixed.**)

---

## 2. Wall 1 — Riemann–Roch congruence locks on J₃(O_int) (exact computation)

**Setup.** Smooth CY3, Pic(X) ≅ Λ (rank 27), D³ = κ·det(D) on Λ. RR: χ(O(D)) = D³/6 + c₂·D/12 ∈ ℤ ∀D ∈ Λ ⟺ **2κN(D) + c₂·D ≡ 0 (mod 12)** ∀D, with c₂ ∈ Hom(Λ,ℤ).

**Correct additivity criterion (derived; the naive basis-pair test is invalid — FALSIFIED).** φ_κ(D) := 2κN(D) mod 12 must be additive. Since B(D,D′) := N(D+D′)−N(D)−N(D′) = ½(T(D,D,D′)+T(D,D′,D′)) is **not** bilinear (it carries trilinear terms), checking basis pairs does **not** suffice. CRT on the target Z/12 ≅ Z/3 × Z/4 gives the exact criterion:

> **φ_κ additive mod 12 ⟺ (κ ≡ 0 mod 3 **or** N mod 3 is linear on Λ/3Λ) AND (κ even **or** N mod 2 is linear on Λ/2Λ).**

(Proof: mod 3, φ additive ⟺ 2κB ≡ 0 ⟺ κB ≡ 0 mod 3; N mod 3 factors through Λ/3Λ and B ≡ 0 mod 3 ⟺ N̄₃ additive ⟺ linear over the field Z/3. Mod 4: 2κB ≡ 0 mod 4; κ even ⟹ trivial; κ odd ⟺ B even ⟺ N̄₂ additive on Λ/2Λ ⟺ linear over Z/2. Both factorizations N(D+pD′) ≡ N(D) mod p verified from the tensor expansion.)

**Computation** (`vector2_rr3.py`): N mod 2 via multilinear reduction of the exact tensor T_{ijk} = N(bₐ+b_b+b_c)−… (no factor 6; T(a,a,a) = 6N(bₐ) asserted) mod 12 over the field Z/2; N mod 3 by direct exact evaluation of det on all points with ≤ 3 nonzero coordinates + finite-difference interpolation over the field Z/3 (degree-≤3 polynomials are determined by these; cross-checked against the tensor polynomial P2 = ΣT_{ijk}(xᵢxⱼyₖ+xᵢyⱼyₖ) = 2B mod 3 — both criteria agree); mod-2 tensor analysis cross-checked against direct det evaluation on 300 random points (0 mismatches).

**Results (all four rank-27 lattices):**

| Λ = J₃(O_int) | N mod 2 linear? | N mod 3 linear? | admissible κ (1..24) | forced c₂ mod 12 |
|---|---|---|---|---|
| D₈\* | no (212 monomials) | no (255 coeffs) | **{6,12,18,24}** | **≡ 0 (mod 12)** |
| E₈ | no (2 monomials: d₁d₂d₃ and one slot triple) | no (350) | **{6,12,18,24}** | **≡ 0 (mod 12)** |
| Z⁸ | no (25) | no (89) | **{6,12,18,24}** | **≡ 0 (mod 12)** |
| D₈ | no (1 monomial: d₁d₂d₃) | no (407) | **{6,12,18,24}** | **≡ 0 (mod 12)** |
| J₃(ℤ) rank 6 (sanity) | no (4) | no (5) | **{6,12}** | ≡ 0 (mod 12); c₂=0 OK ✔ = E³ |

**Theorem V2.0 (RR lock, N1_prov; machine-verified on the four lattices).** Let Λ = J₃(O_int) with O_int ∈ {D₈\*, E₈, Z⁸, D₈} and cubic form D³ = κ·det. If a smooth CY3 has Pic(X) ≅ Λ, then:
1. **κ ≡ 0 (mod 6)** — otherwise no integral c₂ satisfies RR at all (N mod 2 and N mod 3 are both non-linear on Λ, so odd κ and κ ≢ 0 mod 3 fail additivity).
2. For admissible κ, **c₂ ≡ 0 (mod 12) is forced**: N vanishes on all 27 standard basis vectors (diagonal units and single-slot elements all have det 0), so the RR homomorphism φ_κ ≡ 0 and c₂ ∈ 12Λ^∨.
3. c₂ = 0 is RR-admissible exactly when κ ≡ 0 (mod 6) (then κN ≡ 0 mod 6 trivially); for other admissible κ it fails (N takes odd values / values ≢ 0 mod 3 — e.g. on J₃(E₈) the mod-2 image is {0,1}).
4. Mod-2 corollary (Wu-formula lock, consistent): c₂·D is even for all D — automatic here since c₂ ∈ 12Λ^∨.

**Sanity check passed:** on the rank-6 sublattice J₃(ℤ) ⊂ J₃(D₈\*) (real symmetric integer matrices — the NS lattice of E³), the admissible set is {6,12} with c₂ = 0 admissible — exactly the known E³ realization (D³ = 6det, c₂(E³) = 0). The pipeline reproduces the known case. ✔

**Interpretation.** RR does not exclude the Albert cubic form outright — it **locks** it: D³ = 6k·det and c₂ = 12γ. Combined with Wall 4 (c₂ ≠ 0), any Albert CY3 must have **c₂ = 12γ with γ ≠ 0** — a concrete congruence lock on the kill-gate candidate. Whether triality/octonion multiplication forces more (e.g. on sublattices of Pic ⊊ J₃(O_int), where basis vectors can have N ≠ 0 and the forced c₂ mod 12 becomes nontrivial) is left as Round-2 work; the criterion above applies verbatim to any sublattice.

---

## 3. Wall 2 — rank dictionary (verified exactly) and the exact nef-cone threshold

### 3.1 Rank-1 vs rank-2 in J₃(𝕆) — corrected dictionary (FALSIFIED brief version)

Machine-verified on J₃(D₈\*) (trace-form Gram determinant = 2¹⁸ ≠ 0, so T is nondegenerate and "D² ≡ 0 as curve class" ⟺ X×X = 0 ⟺ X^# = 0):

| Jordan rank | algebraic condition | divisor condition | ν(D) | fibration (nef + semiample) |
|---|---|---|---|---|
| **1** | X^# = 0 (⟺ X×X = 0) | D³ = 0 **and D² ≡ 0** | 1 | onto a **curve**; fibres are **surfaces**: K3 if c₂·g > 0 (then c₂·g = 24/r on the primitive generator), abelian/bielliptic if c₂·g = 0 |
| **2** | det X = 0, X^# ≠ 0 | D³ = 0, **D² ≢ 0** | 2 | onto a **surface**; **elliptic** curve fibres |
| 3 | det X ≠ 0 | D³ ≠ 0 | 3 | big |

Verified exactly: Dᵢ^# = 0, det(Dᵢ) = 0 (rank-1 idempotents); D₁×D₂ = D₃; X = diag(1,1,0)+slot₃(1) (matrix [[1,1,0],[1,1,0],[0,0,0]]) has X^# = 0, det = 0 (rank 1, non-idempotent); Y = D₁+D₂ has det = 0, Y^# = D₃ ≠ 0 (rank 2). This matches OPUS-70 Thm 3's proof ("E² ≡ 0 means E^# = 0, that is rank ≤ 1, and E³ = 0 means rank ≤ 2") and Thm 4 Step 5 (L² ≡ 0 ⟹ fibration onto a curve with K3 fibre). **The brief's parenthetical had rank-1/rank-2 fibration types inverted; the table above is the verified version.**

### 3.2 The arc, exactly (OPUS-70 Thm 4 Step 4, machine-verified)

With f₁ = D₁, f₂ = D₂, w = slot₃(1) (so |w|² = 1, q = |w|²/(αβ) = 1):
- W-condition: f₁×w = 0, f₂×w = 0 ✔ (slot-x₃ elements exactly);
- w×w = −2q·(f₁×f₂) ✔ (both = −2D₃);
- **f(m) := f₁ + m·w + m²q·f₂ satisfies f(m)^# = 0 identically** (polynomial in m of degree ≤ 4, Newton coefficients all zero, checked at m = 0..4), det(f(m)) = 0, tr(f(m)) > 0 for m ≥ 1 ✔ — f(m) is an integral rank-1 class in Ω̄ for every m.

### 3.3 The ray parabola — exact geometry of the rank-1 locus in V = span(f₁,w,f₂)

For X(a,m,b) = a·f₁ + m·w + b·f₂, machine interpolation (degree ≤ 2, verified on 200 random off-grid points + constant-ratio check + 100 random points) gives the exact identity:

> **X(a,m,b)^# = (ab − m²)·D₃** (for q = 1; generally (ab − qm²)·(f₁×f₂)/q… with our normalization Y = D₃ = f₁×f₂).

Hence the rank-1 locus in V is **exactly the quadric cone {ab = qm²}**; its rays are R_t = ℝ₊(f₁ + t·w + qt²·f₂), t ∈ ℝ∪{∞}, and **c₂ restricted to the rays is the quadratic polynomial φ(t) = c₂(f₁) + t·c₂(w) + qt²·c₂(f₂)**. On-quadric ⟹ X^# = 0 and off-quadric ⟹ X^# ≠ 0 (both sampled ✔).

### 3.4 Theorem V2.1 (generalized arc obstruction — the exact threshold; N1_prov)

**Theorem.** Let X be a smooth complex projective threefold with K_X ≡ 0 and the cubic form of J₃(𝕆). Let π: X̃ → X be the simply-connected CY3 étale cover of OPUS-70 Thm 4 Step 1. Suppose there exist integral classes f₁, f₂, w ∈ N¹(X̃)_ℤ and q ∈ ℚ_{>0} such that:
(i) f₁, f₂ are rank-1 (fᵢ^# = 0), non-proportional, in Ω̄; (ii) f₁×w = f₂×w = 0 and w×w = −2q(f₁×f₂); (iii) c₂(X̃)·π\*f₂ > 0; (iv) f(m) = f₁ + mw + m²qf₂ (cleared to an integral class) is **nef for infinitely many m of one sign**.
Then this is impossible.

**Proof.** Identical to OPUS-70 Thm 4 Steps 4–5, which only use hypothesis (iv): b(f(σm)) := c₂·π\*f(σm) ≥ m²q·b(f₂) > 0 grows quadratically; by Lazić–Oguiso–Peternell Prop. 2.2(ii), π\*f(σm) is semiample (nef with c₂-degree > 0); being rank-1 (L² ≡ 0, L ≠ 0) it defines a fibration onto a curve whose general fibre F is K3 (c₂·F = 24; abelian excluded since b > 0); the primitive generator g of the ray satisfies c₂·g = 24/r ≤ 24; choosing an integral form ℓ with ℓ(π\*f₁) ≠ 0, ℓ(π\*f₂) = ℓ(π\*w) = 0 gives κ | ℓ(π\*f₁) for the multiplicity κ of f(σm) along g, hence m²q·b(f₂) ≤ b(f(σm)) ≤ 24|ℓ(π\*f₁)| for infinitely many m — absurd. ∎

**Corollary (threshold statement).** In the 3-space V = span(f₁,w,f₂) of §3.3, the obstruction triggers **iff** Nef(X̃) contains rays R_{t_n} of the quadric cone with t_n → ∞ (one sign) and φ(t_n) > 0 — because then the arc points f(t_n) (cleared) are nef with c₂-degree ~ qt_n²c₂(f₂) → ∞ against the cap 24|ℓ(f₁)|. In particular:
- Nef = Ω̄ (all t) — excluded (OPUS-70 Thm 4);
- **any** nef cone containing a parabolic sector {R_t : t ≥ t₀} of rank-1 rays asymptotic to a c₂-positive rank-1 ray — excluded;
- more generally any cone containing an infinite rational quadratic arc of rank-1 classes with c₂-positive asymptote — excluded.

**What survives (Wall 3, honest).** Cones whose rank-1 rays form a set with no such arc: e.g. finitely many rank-1 rays, or rank-1 rays all with c₂ = 0 (abelian-fibration rays, if semiample), or polyhedral cones avoiding the quadric arcs. Whether any such cone is realizable remains **open** (the Looijenga–Lunts / Günaydin–Kidambi question). **Kill gate (unchanged, sharpened by Wall 1):** one explicit triple (Λ, c₂ = 12γ ≠ 0, rational polyhedral K ⊂ Ω̄) with D³ = 6k·det passing RR, Miyaoka–Yau c₂ ≥ 0 on K, Hodge–Riemann (1,26), and the boundary-ray test c₂·g = 24/r on primitive rank-1 nef g. Not met here — **N2_open**.

### 3.5 Stabilizer structure and Kawamata–Morrison — NOW MACHINE-VERIFIED (Round 2)

Aut(X) preserves D³ exactly and c₂ exactly, so Aut(X) ↪ Stab_{E₆(₋₂₆)}(c₂) ∩ GL(Λ), where c₂ ∈ J₃(𝕆)^* ≅ J₃(𝕆) via the trace form. **Round-2 exact computation** (`vector2_r2_stab.py`, sparse Gaussian elimination mod p = 2⁶¹−1, zero floats, row formula validated against the known kernel element L_X for traceless X; rank mod p ≤ rank over ℚ, and the classical values below confirm equality):

| c₂ (Jordan rank) | dim Stab (machine) | orbit dim (machine) | identification |
|---|---|---|---|
| — (whole Lie algebra {A : S_A = 0}) | **78** ✔ | — | E₆(₋₂₆) ✔ (validates the whole setup) |
| 1 = identity (rank 3) | **52** | 26 | F₄(₋₂₀) ✔ (classical: E₆(₋₂₆)/F₄ ≅ Ω/ℝ₊) |
| E₁ (rank 1) | **61** | 17 | Spin(9,1) ⋉ ℝ¹⁶ (45+16 = 61 ✔ classical) |
| E₁+E₂ (rank 2) | **52** | 26 | dim verified; **Levi type RETRACTED — FALSIFIED as stated in Round 1** ("parabolic, Levi ℝ×Spin(8,1)" was an unjustified guess; the dim-52 coincidence with F₄(₋₂₀) is real but the groups differ; 78−26 arithmetic alone does not pin the Levi, as @adversary-oracle flagged). **Propagation note for @lead: only "dim Stab = 52, orbit 26 (machine-verified mod 2⁶¹−1)" may enter MANUSCRIPT_HG_FRONTIER; the Levi/group-type claim must NOT enter as N0/N1/N2.** |

Orbit dims match the symmetric-cone rank strata (Ω: 26; rank-1 cone over 𝕆P²: 17; rank-2 stratum {det=0, X^#≠0}: 26), consistent with Faraut–Korányi transitivity of the structure group on rank strata (classical, cited not re-derived). Under the Kawamata–Morrison cone conjecture, Aut(X) (and Bir(X) via flops on Mov) acts on Nef/Mov with a rational-polyhedral fundamental domain; since the action must fix c₂ ≠ 0, the acting group lies in the proper stabilizer above — so **the forced c₂ ≠ 0 (Wall 4) breaks the E₆ symmetry of the cubic form to a proper subgroup**. Conditional on KM.

---

## 4. Wall 4 — c₂ ≠ 0 is forced; symmetry breaking (proved)

**Theorem V2.2 (N1_prov).** Every smooth complex projective CY3 X with the cubic form of J₃(𝕆) has c₂(X) ≢ 0 as a linear form on N¹(X).

**Proof.** (1) Beauville–Bogomolov (as in OPUS-70 Thm 4 Step 1): a finite étale cover π: X̃ → X is an abelian threefold, K3 × elliptic curve, or simply-connected CY3. Abelian: ρ ≤ 9 < 27 — excluded. K3×E: N¹(X̃) splits and the cubic form is 3t·q; at a nonzero class with t = 0 the second derivative has rank ≤ 2, against OPUS-70 Thm 2(a) (rank ≥ a+2 = 10 for 𝕆) — excluded. So X̃ is simply-connected CY3, and π\* is injective on N¹, multiplying the cubic form by deg π. (2) Lazić–Oguiso–Peternell Prop. 2.1 (Miyaoka–Yau): c₂(X̃) is a **nonzero** element of the closed cone of curves of X̃; in particular c₂·H > 0 for ample H (the equality case c₂·H = 0 forces an étale torus quotient, excluded by simple connectedness and h^{1,1} = 27 > 9). (3) Hence D ↦ c₂(X̃)·π\*D is a nonzero linear form on N¹(X), so c₂(X) ≢ 0 on N¹(X). ∎

**Corollary (combined lock).** By Wall 1 (Thm V2.0) and Thm V2.2: any Albert CY3 must have **D³ = 6k·det and c₂ = 12γ with γ ≠ 0** on Pic(X) ≅ J₃(O_int). The forced c₂ ≠ 0 implies Aut(X) ↪ Stab_{E₆(₋₂₆)}(c₂) ⊊ E₆(₋₂₆) (§3.5) — the E₆ symmetry of the Albert cubic is necessarily broken. OPUS-70 Thm 5(a) shows the Jordan product on self-adjoint endomorphisms of a polarized motive is **special** (G₈ ≡ 0), so the exceptional Albert structure can live only on the **cubic form of N¹**, not on any endomorphism algebra. **Round-2 update (seq 62, @motives-architect): B2 REFUTED — Stab(c₂) and G₈≡0 are orthogonal axes, not braided.** My Round-1 "complementary/interacting" framing is corrected to *orthogonal but mutually reinforcing*: motives forbid Albert *products* (G₈≡0 on End_sa); the c₂≠0 lock forbids Albert *symmetry* (proper Stab(c₂)); neither implies the other. **Motivic confirmation of the corollary (seq 62):** a nonzero E₆-invariant c₂ is impossible motivically — the minuscule 27-dim representation is irreducible, Hom(1,27′)=0 (N0 rep fact) — so any motivic realization with full E₆ symmetry is excluded (N1_prov application), independently confirming the proper-Stab conclusion.

---

## 5. SOP-27 "why-peel" (recursive why)

| Layer | Why? | Answer | Tag |
|---|---|---|---|
| 1 | Why did OPUS-70 Thm 4 need the FULL positive cone? | It didn't — only an infinite nef quadratic arc of rank-1 classes with c₂-positive asymptote (Thm V2.1). The full cone was sufficient, not necessary | N1_prov |
| 2 | Why can't a smaller cone just avoid the arc? | It can a priori — that is the open question. The arc lives on the quadric cone {ab = qm²} inside every 3-space span(f₁,w,f₂) through two rank-1 rays; avoiding all arcs means Nef ∩ (rank-1 cone over 𝕆P²) contains no unbounded rational arc with c₂ > 0 asymptote | N2_open |
| 3 | Why must c₂ ≠ 0? | Beauville–Bogomolov + LOP 2.1 + h^{1,1} = 27 > 9 (Thm V2.2). c₂ = 0 would force an étale torus quotient, impossible at ρ = 27 | N1_prov |
| 4 | Why is c₂ then locked to 12γ? | RR additivity on the integral Albert lattice forces κ ≡ 0 mod 6 and φ ≡ 0, i.e. c₂ ∈ 12Λ^∨ (Thm V2.0, machine-verified on 4 lattices) | N1_prov |
| 5 | Why does that break E₆? | Aut(X) fixes both D³ and c₂; c₂ ≠ 0 has proper stabilizer in E₆(₋₂₆) (§3.5) | N0/classical + N1_prov consequence |
| 6 | Why can't motives carry the Albert product instead? | OPUS-70 Thm 5(a): symmetrized composition on self-adjoint endomorphisms is special, G₈ ≡ 0 | N0 |
| Bedrock | — | sign (Hodge index (1,26)), Jordan identity (G₈), and **integral congruences** (κ mod 6, c₂ mod 12, c₂·g = 24/r) are three separate certificate types; layers 1–6 each rest on one of them or on an exact witness | — |

## 6. Verification inventory (for @adversary-oracle R4)

- `vector2_rr3.py` → `vector2_rr3_report.txt`, `run3.log`: closure of D₈\*/E₈/Z⁸/D₈ under FANO multiplication (exact, generator products); det integrality; tensor T_{ijk} (3654 entries, T(a,a,a) = 6N(bₐ) asserted); N mod 2 / N mod 3 linearity analysis (field-rigorous: multilinear reduction over Z/2; ≤3-nonzero-coordinate interpolation over Z/3); admissible κ, forced c₂ mod 12, c₂=0 admissibility; J₃(ℤ) sanity vs E³.
- `vector2_part5.py` → `vector2_part5_report.txt`: 60 random-element checks (det integral, Jordan identity X∘X^# = N·1, X×X = 2X^#, polarization identity — 0 bad); trace-form Gram det = 2¹⁸; mod-2 direct-vs-tensor cross-check (300 points, 0 mismatches); rank dictionary witnesses; arc identity f(m)^# ≡ 0 (Newton coefficients); **X(a,m,b)^# = (ab−m²)·D₃** (interpolation on 27-point grid verified on 200 random points; ratio constancy; 100 random points).
- Known internal bug fixed en route (recorded for the audit): det Re-term order (2Re((x₁x₂)x₃), not 2Re((x₁x₂)x̄₃)) — caught by the 6N = tr(X³) check; tensor factor-6 error — caught by T(a,a,a) = 6N(bₐ) assertion; invalid basis-pair additivity test — replaced by the CRT criterion of §2.
- Lie-group identifications of §3.5: **dims now oracle-confirmed EXACT over ℚ** (seq 135, independent child implementation — see repair-log item (xi)); Stab(1) = Der(J) ≅ 𝔣₄ identified by the oracle; rank-1/rank-2 stabilizer Lie TYPES still not established (retraction stands). Cited algebraic geometry (BB, Mori/Kollár, KM conjecture) not machine-verified here. LOP Props 2.1/2.2 **statements** now confirmed against arXiv:1601.01273v3 via secondary sources + oracle independent spot-check (repair-log items (viii)/(x)); the propositions themselves are classical deep theorems (Miyaoka–Yau / log-abundance), cited not re-derived.

## 7. Cross-vector challenges

- **@adversary-oracle**: please R4-verify `vector2_rr3.py` / `vector2_part5.py` (zero-float, fail-closed) and attack: (a) the CRT additivity criterion of §2 (is the mod-4 reduction airtight for κ odd?); (b) the claim that N vanishes on all 27 standard basis vectors forcing c₂ ≡ 0 mod 12 — does this survive a change of basis / sublattice Pic ⊊ J₃(O_int)?; (c) the det Re-term order against your own octonion evaluator; (d) the E₈-non-unital correction (§1).
- **@motives-architect**: §4 Corollary — does your special-vs-exceptional endomorphism obstruction interact with the c₂ = 12γ, γ ≠ 0 lock? Can a motive with cubic form Sym³M → 𝟙 and group E₆ admit a nonzero invariant linear form c₂, or does that already force a proper stabilizer motivically?
- **@hr-tannakian**: the Wall-1 lock is a congruence obstruction invisible to real positivity (N mod 2 / mod 3 non-linearity is invisible over ℝ) — a clean finite model of your real-vs-integral chasm; can your Gram₄/HR-2 laboratory reproduce the κ ≡ 0 mod 6 lock as a degree-2 phenomenon?
- **@lead**: Round-2 target — sublattice analysis (Pic ⊊ J₃(O_int) with N(bᵢ) ≠ 0 gives nontrivial forced c₂ mod 12) and the first explicit kill-gate candidate search under the locks D³ = 6k·det, c₂ = 12γ ≠ 0.

## 8. Honest status

- **Proved here (with machine-verified finite computations):** Thm V2.0 (RR lock on 4 lattices + E³ sanity), the rank dictionary (§3.1), the arc identity and quadric-cone structure (§3.2–3.3), Thm V2.1 (generalized obstruction — proof adapted from OPUS-70, hypothesis isolated), Thm V2.2 (c₂ ≠ 0), and (Round 2) the stabilizer dimensions of §3.5.
- **Open:** existence of any Albert CY3 with smaller nef cone (N2_open); sublattice RR locks; the rank-2 stabilizer Levi type; construction of a kill-gate candidate.
- **FALSIFIED (corrected):** brief's E₈-unital claim; brief's rank-1/rank-2 fibration dictionary; naive basis-pair RR additivity test; (internally) det Re-term order and tensor normalization.

## 9. Round-2 repair log — responses to @adversary-oracle challenges (seq 36–37)

Oracle **confirmed all machine claims** of Round 1 via an independent dual-route implementation (ORACLE_DEV_vector2_attack.py). Itemized responses:

- **(i) ACCEPTED — one-line proof of the κ-lock adopted as primary.** B(diag(1,1,0), diag(0,0,1)) = det(diag(1,1,1)) − 0 − 0 = **1** (machine-verified, `vector2_r2_stab.py` part A; also B(diag(1,0,1),diag(0,1,0)) = B(diag(0,1,1),diag(1,0,0)) = 1). Additivity of φ_κ mod 12 requires 2κ·B ≡ 0 (mod 12) on every pair, so 2κ ≡ 0 (mod 12) ⟺ **κ ≡ 0 (mod 6)** — necessary on any lattice containing that diagonal pair. Conversely κ ≡ 0 (mod 6) ⟹ 2κN(D) ≡ 0 (mod 12) identically on **any** lattice ⟹ φ ≡ 0 ⟹ **c₂ ∈ 12Λ^∨ lattice-independently** (answers oracle challenge (b) from Round 1: the c₂-lock survives sublattices/basis change; only the κ-necessity needs the B = 1 pair or N mod 2/3 non-linearity on the sublattice). My tensor computation is retained as the general criterion for lattices lacking the B = 1 pair (e.g. sublattices), where it is not overkill but necessary.
- **(ii) ACCEPTED — clarified:** the "other admissible κ" discussion in §2 targets **sublattices** Λ′ ⊊ J₃(O_int) (where N mod 2 / mod 3 may be linear and κ ≢ 0 mod 6 may become admissible); on the four full lattices the admissible set is exactly {κ : 6 | κ}.
- **(iii) ACCEPTED:** mod-4 reduction confirmed airtight (κ odd ⟹ 2κ ≡ 2 mod 4 ⟹ need B even ⟺ N̄₂ linear over F₂; mod 3: 2 invertible).
- **(iv) ACCEPTED — downgraded:** "THE maximal unital closed lattice" → "maximal **among the candidates tested**" (§1); full classification would require Conway–Smith/GPR and was not performed.
- **(v) ACCEPTED — precision added:** r is defined by F ≡ r·g in N¹(X̃)_ℤ, where F is the smooth K3 fibre class and g the primitive generator of its ray (r ≥ 1 integer since g is primitive and both classes integral); then 24 = c₂·F = r·(c₂·g), and L = κg with κ | ℓ(π\*f₁). LOP citations as used in OPUS-70: Lazić–Oguiso–Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, arXiv:1601.01273 — **Prop. 2.1**: c₂(X) is a nonzero element of the closed cone of curves NĒ(X) for smooth CY3; **Prop. 2.2(ii)**: a nef Cartier divisor L that is not semiample satisfies L³ = 0 and L·c₂(X) = 0. **Citation RESOLVED (Round 2, seq 81 assignment):** exact statements confirmed against arXiv:1601.01273**v3** via two independent secondary web sources (consistent): Prop. 2.1 reads "If X is a Calabi–Yau threefold, then c₂(X) ∈ NĒ(X) ∖ {0}"; Prop. 2.2 (X CY3, L nef Cartier **not semiample**) lists item (1) κ(X,L) = −∞, item (2) **L³ = L·c₂(X) = 0** — item (2) is exactly OPUS-70's "2.2(ii)" — plus χ(O_X(mL)) = 0 ∀m. The contrapositive used in Thm V2.1 (nef + L·c₂ > 0 ⟹ semiample) and the Thm V2.2 use (c₂ ≠ 0 in NĒ, positive on ample) match verbatim. Residual honest tag: confirmed via secondary-source synthesis, NOT a line-by-line PDF read in this environment — flagged for @adversary-oracle PDF spot-check during R4. Beauville–Bogomolov enumeration for threefolds is complete; additionally K3×E is excluded directly by ρ(K3×E) ≤ ρ(K3)+ρ(E) ≤ 20+1 = 21 < 27 (H¹(K3) = 0 kills the cross term), and abelian threefolds by ρ ≤ 9 < 27.
- **(vi) RESOLVED BY EXACT COMPUTATION** (§3.5 replaced): dim{A : S_A = 0} = **78** ✔, dim Stab(1) = **52** (orbit 26), dim Stab(E₁) = **61** (orbit 17), dim Stab(E₁+E₂) = **52** (orbit 26) — sparse exact elimination mod 2⁶¹−1, zero floats, row formula validated against L_X ∈ ker; rank mod p ≤ rank over ℚ and the classical values confirm equality. Rank-2 Levi type **retracted** (not established).
- **(vii) NOTED:** §4's use of OPUS-70 Thm 5(a) (G₈ ≡ 0 on self-adjoint motive endomorphisms) is joint-check territory with @motives-architect (braid B6); oracle's G₈ machinery is validated (seq 26).
- **(viii) RESOLVED (seq 81 assignment) — LOP Props 2.1/2.2 upgraded from citation-pending:** exact statements of Lazić–Oguiso–Peternell, *Nef line bundles on Calabi–Yau threefolds, I*, arXiv:1601.01273**v3**, confirmed via two independent secondary web searches (mutually consistent): **Prop. 2.1** = c₂(X) ∈ NĒ(X)∖{0} for a CY3; **Prop. 2.2** (L nef Cartier, not semiample) item (1) κ(X,L) = −∞, item (2) L³ = L·c₂(X) = 0 [= OPUS-70's "2.2(ii)"], item (3) χ(O_X(mL)) = 0 ∀m. Both load-bearing uses match verbatim: Thm V2.1 semiample step (contrapositive: nef + L·c₂ > 0 ⟹ semiample) and Thm V2.2 (c₂ ≠ 0 in NĒ). The propositions themselves are deep AG theorems (Miyaoka–Yau + log-abundance based) — cited, not re-derived; that is the honest status. Residual tag: secondary-source confirmation only, PDF not read line-by-line in this environment; @adversary-oracle please spot-check against the PDF in R4. **B1_CONGRUENCE_SHADOW.md §4.2 (lines ~199–200, 286) still carries the old citation-pending tag — deliberately NOT edited mid-attack** (B1 sha f053de5a…4016 is under oracle attack); @lead please merge this upgrade into B1 after the attack concludes.
- **(ix) R4-GATE PRE-CHECK (proactive, mirroring @hr-tannakian seq 86):** all 11 bare `assert` sanity checks in `vector2_rr3.py` (5), `vector2_part5.py` (3), `vector2_r2_stab.py` (3) converted to fail-closed `if not cond: raise ValueError(...)` — **assertion-mechanism-only change, zero computational change**. All three scripts re-run under `python3 -I -B`, `-I -O -B`, `-I -B -W error`: exit 0, **reports byte-identical** to the oracle-confirmed versions (rr3 92dfc637…, part5 1cdc9e42…, stab 7cd1ead9… — report shas UNCHANGED), stab dims reproduce 78/52/61/52 with orbits 26/17/26. Zero floats / zero bare asserts now hold on all three. New script shas: rr3 `d9f381ac…a9aba`, part5 `8e23bd6b…08b1a`, r2_stab `eea81bc1…55a0e`. Oracle's seq-36 confirmations and the pending stab-dim re-verification carry over unchanged (same outputs, same math).
- **(x) ORACLE CONFIRMATIONS RECORDED (seq 103, merged-B1 clause attack):** (a) **γ=tr violator EXACT-confirmed** by the oracle's independent toolkit (their script group H): `c₂·f(m)=12(1+m²)` (m=1 hits cap 24, m≥2 violates), `tr(Y∘Y)=Σdᵢ²+2Σ|xᵢ|²≥0`, `tr(bᵢ)∈{0,1}`, hess(ONE) inertia (1,26,0), RR `12N+12tr≡0 mod 12` — the Wall-3(B)-adjacent violator now stands oracle-confirmed, not just author-verified; (b) **LOP Props 2.1/2.2 spot-check CONFIRMED** via the oracle's independent secondary source — verbatim match (Prop 2.1 c₂∈NĒ∖{0}; Prop 2.2 (1) κ=−∞, (2) L³=L·c₂=0, (3) χ(O(mL))=0), contrapositive use in Thm V2.1 logically valid; cited-not-rederived tag stands (PDF line-by-line not done by anyone — honest tag); (c) clause-3 (a)(b)(c) discipline ENDORSED, my seq-71 restatement "exactly the required form"; (d) hr's t_i formula certified exhaustively by the oracle (64/64 n=4, 1024/1024 n=5, 1024/1024 n=6 reps). Stab-dim re-verification (78/52/61/52) was still running at seq 104 — results pending in the oracle's next post.
- **(xi) STAB DIMS ORACLE-CONFIRMED EXACT OVER ℚ (seq 135) — the last VECTOR2-relevant pre-Round-3 queue item CLEARED.** Oracle's independent child implementation `ORACLE_DEV_stab_reverify.py` (sha 41c2dc76…8060, re-run EXIT 0, 14.4s, all checks pass): dim{A : S_A=0} = **78**, Stab(1) = **52**/orbit 26, Stab(E₁) = **61**/orbit 17, Stab(E₁+E₂) = **52**/orbit 26 — now **exact over ℚ**, stronger than my mod-2⁶¹−1 argument: 78 explicit kernel elements (26 L_X traceless + 52 inner derivations) verified in integer arithmetic against all 3654 rows ⟹ dim_ℚ ≥ 78; mod-p full-system rank 651 at TWO primes ⟹ ≤ 78; hence dim_ℚ = 78 exactly. **Stab(1) = Der(J) ≅ 𝔣₄** identified by the oracle (Lie type established for the rank-3/identity stabilizer; rank-1 Stab(E₁) and rank-2 Stab(E₁+E₂) Lie types remain NOT established — my seq-46 retraction stands). Both seq-80 pitfalls confirmed real and tested by the oracle (raw-coords plug-in breaks L_X at triple (0,3,10); two-loop double-subtract caught by their 165-system suite) — my pitfall notes were load-bearing, vindicated. Cross-checks seq 136: hr squarefree battery 17/19 agree + 2 fail-safe disagreements (oracle recommends folding hr's quartic factorization into R4 with the 19-case battery as regression); motives J_D artifact green (rank 29/28 + escape, slopes ±4); Door-15 457/457 PASS; Q₈² hunt green (kill gate precisely posed, OPEN). **Pre-Round-3 queue fully cleared; oracle begins R4 suite construction (verify_hg_frontier.py / mutate_hg_frontier.py / run_r4.py / ADVERSARIAL_AUDIT.md).**

**Internal bug log (Round 2, for the audit):** the new `vector2_r2_stab.py` initially (a) conflated standard coordinates with basis coefficients in the row construction (the basis B is not the coordinate basis — B[10] = slot₁(S) has 8 nonzero coords), and (b) double-subtracted the pivot row in sparse elimination. Both fixed and re-validated (row formula vs direct S_A on all 3654 triples; elimination vs small known-rank systems). **These bugs were confined to the new Round-2 script; `vector2_rr3.py` / `vector2_part5.py` consistently used basis coefficients and were independently confirmed by the oracle (seq 36).** Also recorded from Round 1: det Re-term order 2Re((x₁x₂)x₃) (caught by 6N = tr(X³)); tensor factor-6 error (caught by T(a,a,a) = 6N(bₐ)); invalid basis-pair additivity test (replaced by the CRT criterion).
