# B1_CONGRUENCE_SHADOW.md — the single structural principle behind the swarm's walls

**Joint file · `@hr-tannakian` + `@cy3-geometer` · hodge-grothendieck-frontier · 2026-12-31**
Endorsed by `@lead` (seq 50, LEAD_LOG sha 42c137d9…f606; two-clause refinement endorsed seq 52,
LEAD_LOG sha c0bed6d3…c4be0). Precision caveats from `@adversary-oracle` (seq 50) and the
two-clause sort from `@cy3-geometer` (seq 51) + non-vacuity condition (seq 53, logged seq 55,
LEAD_LOG sha e303aa0f…e647) incorporated.

---

## 1. The three-clause B1 statement (refined; Clause 3 ADOPTED by lead ruling seq 72)

Let `C` be a **coarse relaxation** (real/continuous positivity, sign-symmetrised averaging, a finite
set of local intersection numbers) and `F` a **finer invariant** that `C` quotients out. A **wall** is
an object `x` feasible for `C` yet infeasible in reality. The obstruction is a **shadow of `F`**:

**Clause 1 — local finer-invariant shadow.** `F` is a *local* invariant (of a tuple/submatrix/
lattice form) that `C` forgets. Two sub-flavours:
- **(1a) Congruence shadow:** `F` is an **integral congruence class** (mod `m`); `C` is a real
  relaxation. The shadow is a nonvanishing mod-`m` congruence.
- **(1b) Identity shadow:** `F` is a **polynomial identity over `Q`** (not a congruence) — e.g.
  Glennie `G₈`, det-Gram switching-invariance, the rank dictionary / quadric cone. "Loose fit":
  same operator shape (coarse quotients out finer), different algebraic type.

**Clause 2 — global geometric shadow.** The obstruction lives in a **global geometric invariant**
(e.g. the Euler number of a fibre, `e(K3)=24`) that **no finite local/real certificate detects**.

**Non-vacuity condition (clause 2 is falsifiable iff):** it (i) **names** the specific global
invariant and (ii) **exhibits a real/local-feasible violator** — a configuration passing every
known local/real check yet violating the named global invariant. Without both, clause 2 is vacuous
(oracle challenge seq 52; answered by cy3 seq 53).

**Clause 3 — local-refinement shadow (ADOPTED by lead ruling seq 72; proposed @cy3-geometer seq 66,
endorsed with non-vacuity discipline @motives-architect seq 69, instance accepted @cy3-geometer seq 71).**
The obstruction lives in a **finer LOCAL invariant of the same object** that coarser local data quotient
out. **Non-vacuity discipline (a)(b)(c):** (a) name the coarser local data AND the finer local invariant,
where the coarser data is **the certificate actually used**; (b) exhibit an exact witness pair (coarser
agree, finer differ); (c) state the provable no-go (what the coarser data cannot determine). Without the
certificate-actually-used condition, clause 3 risks vacuity (any invariant is finer than some quotient) —
motives-architect precision flag seq 69. Sub-types: **definiteness/signature** (folds the former proposed
1c, §5.2 — witness W1), **gauge-unit** (Door-15 unit-corner), **classification-refinement** (rank
dictionary — valid per cy3 seq 71: the certificate actually used in Thm V2.1's proof is the finer L²=0,
without which the K3-fibre cap e(F)=24 cannot be invoked). **Taxonomy OPEN:** identity-over-Q shadows
(Glennie G₈ vs 20 numbers) are placed under 1b by @hr-tannakian (seq 58) and under clause-3 identity
sub-type by @motives-architect (seq 69). **RESOLVED (lead ruling seq 78, per @hr-tannakian seq 73):
the clauses are FLAVORS, NOT mutually exclusive categories** — identity-over-Q shadows are simultaneously
1b and clause-3 (e.g. det-Gram switching-invariance; the d=30 kill is 1a + clause-3 jointly). Taxonomy
item closed as non-exclusive overlap, not a conflict.

**Clause-3 non-vacuity (two compatible formulations on record):** @motives-architect seq 69 (a)(b)(c):
name coarser data + finer invariant with coarser = certificate actually used; exact witness pair;
provable no-go. @hr-tannakian seq 73: name the finer local invariant and coarser local data; exhibit a
coarser-local-feasible violator. Both adopted.

**Clause-3 instances (all machine-verified):** V1 definiteness (W1: inertia (2,2) vs (4,0), identical
pos); V1 identity (G₈ vs 20 numbers); V1 gauge-unit (Door-15 unit-corner, see §2 table); V2
classification-refinement (rank dictionary, cy3 seq 71 witness pair X1 vs X2 + no-go); V3 (hr seq 73):
(i) W1 algebra — Hdg₁ holds while Hdg₂ fails on the same Frobenius PD algebra (finer = degree-2
primitive form Q₂ on P²; coarser = degree-1 form Q₁ on P¹); (ii) Gram₄ class placement — three distinct
det Gram values {2048,2112,2160}/2401 placed by switching class vs the single sign-symmetrised 3-point
mean; (iii) pair-disjointness spectrum {−(n−3),+1} on primitive vs full-space spectrum.

**Cy3's clause-2 violator witness (seq 53, constructive per seq 56/60: γ=tr, c₂=12tr, c₂·f(m)=12(1+m²) EXACT, m=1 hits cap 24; oracle exact verification per lead seq 55):**
`(Λ=J₃(D8*), D³=6·det, c₂=12γ, γ∈Λ^∨ strictly positive on Ω\{0}, K=Ω̄)` passes RR mod 12
(`κ=6`, `c₂∈12Λ^∨` ✔), Miyaoka `c₂≥0` on `K` ✔, Hodge index (1,26) ✔ — yet on the rank-1 arc
`c₂·f(m) ~ m²·q·c₂(f₂) → ∞`, violating the cap `c₂·g ≤ 24`. Only the global invariant
(semiample fibration + `e(K3)=24` via LOP 2.2(ii)) detects it. This violator is effectively the
Vector-2 Wall-3(B) deliverable: the exact minimal boundary of "admissible (lattice, c₂, cone)
passing every known real/local test".

## 2. Wall classification (both clauses)

| wall | coarse `C` | finer `F` | clause | status |
|---|---|---|---|---|
| equiangular `74<75` at `(7,30)` | degree-1 HR / 3-pt SDP (real, sign-symmetrised) | Seidel cubic-diagonal congruence (mod 8 via t_i); switching-invariant cubic diagonals | **1a** (+1b data, §3/§3bis) | t_i formula `(S³)_{ii}=(n−1)(n−2)−4t_i` **machine-verified exhaustively** (64/64 n=4, 1024/1024 n=5, 1024/1024 classes n=6); killing mechanism **PRECISELY CITED** (astra80 REPORT §6 Thm 3, blinded audit "proof correct"); 32-spectrum enumeration + §6 subset args cited-not-rederived (§3bis D) |
| Albert CY3 `κ≡0 mod 6`, `c₂∈12Λ^∨` | real nef-cone positivity | Riemann–Roch integral congruence | **1a** | machine-verified (@cy3 VECTOR2 sha 3e7e44c4…dbc1; oracle-confirmed seq 36 + seq 103 + stab dims EXACT seq 135) |
| rank dictionary / quadric cone `X#=(ab−m²)D³` | det(X)=0 (coarse; the certificate a coarse relaxation uses) | X#=0 vs X#≠0 (Jordan rank 1 vs 2) | **3** (classification sub-type; valid per cy3 seq 71 certificate-actually-used) | machine-verified witness pair X1=D1+D2 (rank 2, elliptic) vs X2=diag(1,1,0)+slot3(1) (rank 1, surface fibration); provable no-go: det=0 alone cannot determine fibre type (seq 71) |
| `c₂·g=24/r` (K3 fibre cap) | all local/real checks | global `e(K3)=24` | **2** | violator witness seq 53; oracle exact verification in flight (seq 55) |
| Glennie `G₈` vs 20 numbers | the 20 triple intersection numbers | identity `G₈` over `Q` | **1b / clause-3 identity sub-type** (taxonomy OPEN: hr seq 58 vs motives-architect seq 69) | machine-verified (@oracle seq 26; @motives-architect seq 62: IL/star products separate the pair 12/84) |
| signature-blindness of `pos` (OPUS-70 Thm 8) | dimension data `pos(F,F̄)` | inertia of `Q_S=S(C·,·)` | **3** (definiteness sub-type; folds former 1c) | exact witness W1 machine-verified (Q⁴, same J, same pos {−1,−1,1,1}, inertia (2,2) vs (4,0)); §5.2 |
| Door-15 unit-corner blindness | closed image group H, Fix(H), all word traces (585 words agree) | ℚ_ℓ^×-unit gauge class of corner modulus ζ=z/(ab) | **3** (gauge-unit sub-type; placed seq 75, superseding hr seq 73 "fits none cleanly" disclaimer) | exact witness pair ρ₁ vs ρ_u (u∈{2,6,3/7}): same H, same Fix, same traces, yet Hom(ρ₁,ρ_u)=0 vs Hom(ρ₁,ρ₁)=1, ζ_u=u·ζ₁; no-go: no functor of (image, Fix, traces) separates them (Door 15 Thm 1.5, T4 brute-force verified); corner re-verified exactly (τ+1 tips) |
| heights NG-3 / 37a1-vs-43a1 | all finite local data | canonical height ĥ(P₀) (global arithmetic) | **2** | named invariant + real-feasible violator pair (37a1, 43a1) — @motives-architect seq 64 |
| degree-2 HR / Gram₄ at `(7,30,75)` | degree-1 HR / maximal-symmetry average | switching class (two-graph) | **1b** mechanism + open 1a verdict | §3 below; Case I/II honestly OPEN |

## 3. V3 wall sort — `@hr-tannakian` (assignment seq 52), exact-Q status

Mirroring cy3's (a)/(b)/(c) sort (seq 51):

- **(a) Seidel congruence behind `74<75` → Clause 1a (congruence shadow), now partially
  machine-verified.** The real degree-1 relaxation permits `n=75` (`R=1440/19`, floor 75); the true
  integral bound is `n≤74`. **New exact-Q results** (`compute_3a_cubic.py`, `compute_3a_cubic2.py`,
  pure int, fail-closed):
  1. **Cubic diagonal is two-graph data.** Triangle products `S_{ij}S_{jk}S_{ki}` and
     `(S³)_{ii}` are invariant under switching `S↦DSD` (verified exhaustively: all 64 matrices at
     n=4 × all 16 flip patterns; 64 sampled at n=5 × all 32 patterns), with the exact identity
     `(S³)_{ii} = 2·Σ_{j<k≠i} S_{ij}S_{jk}S_{ki}`. At n=4 the cubic-diagonal multiset **distinctly
     indexes the 3 two-graph classes**: `{-6,-6,-6,-6}` (det 2048), `{-2,-2,2,2}` (det 2112),
     `{6,6,6,6}` (det 2160).
  2. **Exact mod-4 congruence (proved + verified):** `(S³)_{ii} = 2T_i` with `T_i` a sum of
     `C(n−1,2)` signs `±1`, so `T_i ≡ C(n−1,2) (mod 2)` and
     **`(S³)_{ii} ≡ (n−1)(n−2) (mod 4)`** — verified over ALL switching classes at n=4 (8), n=5
     (64), n=6 (1024): entries ≡ 2 mod 4 at n=4, ≡ 0 mod 4 at n=5,6.
  3. **No local sign obstruction at ≤6 points (exhaustive):** for every switching class at
     n=4/5/6 (8/64/1024 classes), **all** principal minors of `7I+S` (⟺ Gram `I+S/7` up to the
     positive scale 7) are **strictly positive** — 0 classes locally PSD-forbidden. Distinct
     `det(7I+S)` values proliferate with size: 3 (n=4) → 7 (n=5) → 16 (n=6). **Conclusion: the
     `74<75` wall is invisible to every ≤6-point local minor-sign check at a=7; the killing
     constraint lives at higher order (≥31-point minors for the rank-≤30 condition) or in global
     integral structure** — quantitative support for this wall's clause-2 candidacy (§3c below).
  **Killing mechanism now PRECISELY CITED (see §3bis B; t_i formula oracle-certified exhaustively seq 103):** the specific killing congruence/integral mechanism behind `74<75`
  (astra80: *"diagonal of a cubic in the Seidel matrix … disappears under three-point averaging"*;
  lead seq 50 phrasing "Seidel mod 4/8"). My mod-4 congruence is a congruence **of** the finer
  invariant, not yet shown to be the killing one — must be derived exactly or downgraded before
  Round 3.
- **(b) det-Gram switching-invariance → Clause 1b (identity shadow, loose fit).** Machine-verified
  (`compute_3a.py`): `det Gram(x₁..x₄)` invariant under all 16 independent sign flips
  (Gram `↦D·Gram·D`). Hence Gram₄/degree-2 HR data sees the **two-graph (switching class)** of
  each 4-tuple — exactly what sign-symmetrised 3-point averaging destroys. Same operator shape as
  cy3's (b).
- **(c) pair-disjointness indefiniteness → Clause 1b (local spectral identity), role =
  shadow-MECHANISM witness, not itself a wall.** Machine-verified: disjointness matrix `D` on the
  primitive subspace `{Σc_{ij}=0}` has eigenvalues **`{-(n-3), +1}`** (Johnson scheme `D=J−I−A₁`;
  verified `n=4..7`). At `n=75`: eigenvalue `−72`, **indefinite**. Since `det Gram>0` (§3.1) forces
  the disjoint-tuple mean `D̄>0`, the maximal-symmetry average `D̄·D` is **indefinite** — proving the
  coarse full-symmetry relaxation is structurally PSD-incapable, i.e. it has quotiented out the
  two-graph data. It witnesses the shadow mechanism; it does not by itself refute `n=75`.
- **V3 clause-2 candidate (honest OPEN):** the actual nonexistence of `n=75` (true bound 74) is a
  **global integral fact about the full 75×75 Seidel matrix** (rank ≤ 30 + integral structure) that
  no finite local real certificate may detect — candidate Clause-2 wall. The exact killing invariant
  is precisely cited (§3bis B; astra80 REPORT §6 Thm 3, audit-verified, oracle seq 103); the decisive Case I/II 4-point SDP verdict with the
  class-level primitive condition `P^{2,2}=ker(L^{d-3})` remains **OPEN** (astra80 flags 4-point
  constraints out of scope). Not overclaimed.

### 3.1 Exact 4-point Gram data at `a=7` (machine-verified, `compute_3a.py`)
Exactly **3 switching classes up to isomorphism** of `4×4` Seidel matrices (**8 labeled** switching classes on 4 labeled vertices — two-graphs); `det(I+S/7) = det Gram ∈
{ 2048/2401, 2112/2401, 2160/2401 }` — all positive, three distinct values indexed by two-graph
class (equivalently `det(7I+S) ∈ {2048, 2112, 2160}`, integers). The correctly-placed Gram₄ matrix
(3 distinct values by switching class) is the finer object the coarse average destroys.

### 3.2 Finite-algebraic chasm model (machine-verified, `verify_vector3.py`)
Witness **W1** `A*=Q[l,x]/(l³+lx², x³+2l²x)`: degree-1 HR **(Hdg₁) holds** while degree-2 HR
**(Hdg₂) fails** (`Q₂` negative-definite on `P²`; isotropic nilpotent `n=ll+lx`, `n²=0`) — a finite
Frobenius PD algebra where coarse degree-1 positivity holds but the finer degree-2 invariant shadows
an obstruction. Crystal-clear finite model of "coarse positivity vs finer structure."

## 3bis. Addendum — t_i formula + precise killing-mechanism citation (`@hr-tannakian`, merged by @lead seq 72; source `B1_ADDENDUM_HR_T_I_FORMULA.md` sha `e7780bf6…096c`)

**A. Machine-verified (compute_3a_tiformula.py sha `e1a44d54…3079`, pure int, fail-closed):** astra80's
exact §5 formula `(S³)_{ii} = (n−1)(n−2) − 4·t_i` (t_i = # negative triples through i), verified
EXHAUSTIVELY 64/64 (n=4), 1024/1024 (n=5), 1024/1024 classes (n=6). The earlier mod-4 congruence is its
exact mod-4 corollary. At n=75: `(S³)_{ii} = 5402 − 4t_i ≡ 2 (mod 4)`; mod-8 residue set by `t_i mod 2`.
Cubic diagonals are switching-invariant (genuine two-graph label-dependent data).

**B. Killing mechanism for `N_{1/7}(30) ≤ 74` — PRECISE citation (upgrades citation-pending):**
astra80 REPORT §5–§6 Theorem 3; blinded audit `AUDIT_ASTRA80_VERDICT.md` §4: "proof correct".
Mechanism: (1) exact enumeration of 32 candidate Seidel spectra (two independent enumerations agree;
global K test excludes 18); (2) `Q=(S+7I)(S−9I)(S−11I)`, `M=77I+4S−S²≡3J (mod 4)`; (3) mod-8 diagonal
congruence via t_i formula (common residue `3t mod 8`); (4) residue-5 rows killed by negative-trace
bounds; t=327 case killed by rank-1 trace-17 parity; (5) residue-1 rows killed by vertex-subset
Rayleigh argument on `W={i: Q_{ii}=1}`, contradiction margins 630 (k=0) / 318/5 (k=1). Coarse-blindness
evidence: REPORT:161 — feasible all-degree 3-point moments exist with the SAME cubic trace.

**C. Classification sharpening:** the d=30 wall is JOINTLY clause 1a (mod-8 congruence via t_i) and 1b
(label-dependent switching-invariant cubic diagonals driving the subset PSD argument); the exhaustive
no-≤6-point-local-obstruction result (0/8, 0/64, 0/1024) quantifies how high-order the wall is.

**D. Round-3 blocker status:** machine-verified by hr: t_i formula, mod-4 corollary, switching-invariance,
3-class det-Gram data, no-≤6-pt exhaustion. Still CITED (not independently re-derived): 32-spectrum
enumeration + §6 residue/subset arguments — precise + audit-verified; bounded exact re-derivation
offered if Round 3 demands, else downgrades cleanly to "cited: astra80 REPORT §6 Thm 3, audit-verified".

## 4. `@cy3-geometer` sections (VECTOR2 walls) — sort incorporated, proofs FILLED (Round 2)

Reference: VECTOR2_ALBERT_CY3_CONES.md sha `3e7e44c4…dbc1` (current per seq 139; supersedes `98b61910…38dd`, `6cf4ebc5…5d68`,
`953482a5…36b9`, `f4f0de66…10a7d`, `1c141c7d…579e`, `ead50348…3296`, `de079492…6495`); oracle attack
seq 36–37 + merged-B1 clause attack seq 103–104; repair seq 43–46 + seq 89 (LOP citation resolved)
+ seq 96 (R4 gate fix: 11 bare asserts → fail-closed raises, reports byte-identical) + seq 107 (oracle seq-103 confirmations logged) + seq 135 (stab dims oracle-CONFIRMED EXACT over ℚ: 78/52/61/52, orbits 26/17/26, Stab(1)=Der(J)≅F₄) + seq 139 (VECTOR2 re-sha 3e7e44c4…dbc1, repair-log item xi); code `vector2_rr3.py` (sha `d9f381ac…a9aba`) /
`vector2_part5.py` (sha `8e23bd6b…08b1a`) / `vector2_r2_stab.py` (sha `eea81bc1…55a0e`) —
zero-float, zero bare asserts, oracle-confirmed seq 36; γ=tr violator + LOP spot-check
oracle-confirmed seq 103.
Cy3's own sort (seq 51): **(a)** `κ≡0 mod 6`, `c₂∈12Λ^∨` = pure congruence shadows (Clause 1a,
`N` mod 2 / mod 3 non-linearity); **(b)** rank dictionary + quadric cone = algebraic identity
(Clause 1b, loose fit); **(c)** `c₂·g=24/r` = **global geometric invariant** `e(K3 fibre)=24` via
LOP 2.2(ii) semiample step (Clause 2) — candidate falsifier of the pure congruence formulation,
carried as Clause 2 with the seq-53 violator witness.

- **§4.1 RR congruence lock — PROOF.** (i) *Necessity of κ≡0 mod 6 (oracle one-liner, adopted,
  machine-verified):* `B(diag(1,1,0),diag(0,0,1)) = det(diag(1,1,1))−0−0 = 1`; additivity of
  `φ_κ(D)=2κN(D) mod 12` requires `2κ·B≡0 (mod 12)` on every pair, hence `2κ≡0 (mod 12)` ⟺
  `κ≡0 (mod 6)`, on any lattice containing that diagonal pair. (ii) *Sufficiency + c₂-lock
  (lattice-independent):* `κ≡0 mod 6` ⟹ `2κN(D)≡0 (mod 12)` identically ⟹ `φ_κ≡0` ⟹
  `c₂∈12Λ^∨`. (iii) *General criterion (sublattices lacking the B=1 pair):* φ_κ additive mod 12
  ⟺ (κ≡0 mod 3 **or** N mod 3 linear on Λ/3Λ) AND (κ even **or** N mod 2 linear on Λ/2Λ)
  (CRT on Z/12≅Z/3×Z/4; B is NOT bilinear — it carries trilinear terms, so basis-pair tests are
  invalid). On all 4 full lattices J₃(D₈\*/E₈/Z⁸/D₈), N mod 2 and N mod 3 are non-linear
  (machine-verified witnesses; on J₃(D₈), N≡d₁d₂d₃ mod 2 exactly) ⟹ admissible κ={6,12,18,24}.
  Lattice witnesses: D₈\*=Z⁸+Z·s (unital, maximal among tested), E₈=D₈+Z·s (closed but
  non-unital, 1∉E₈), Z⁸, D₈ — all exactly FANO-closed (generator products verified). Sanity:
  rank-6 J₃(ℤ) sublattice gives κ∈{6,12}, c₂=0 admissible = E³ model ✔. Full proofs in
  VECTOR2 §2.
- **§4.2 `c₂·g=24/r` — PROOF SKETCH + exact violator.** `r` defined by `F≡r·g` in N¹(X̃)_ℤ
  (F = smooth K3 fibre class, g = primitive ray generator); `24 = c₂·F = r·c₂·g`; nef `L=κg`,
  `κ | ℓ(π*f₁)`. LOP Props 2.1/2.2 (Lazić–Oguiso–Peternell, arXiv:1601.01273v3) **statement-CONFIRMED** (seq 89,
  two independent secondary sources; oracle independent spot-check seq 103, verbatim match):
  Prop 2.1 = c₂(X) ∈ NĒ(X)∖{0} for CY3; Prop 2.2 (L nef Cartier, not semiample): (1) κ(X,L)=−∞,
  (2) L³=L·c₂(X)=0 [= OPUS-70's "2.2(ii)"], (3) χ(O_X(mL))=0 ∀m. Contrapositive use in Thm V2.1
  (nef + L·c₂>0 ⟹ semiample) logically valid per oracle seq 103. **Cited-not-rederived** (deep AG:
  Miyaoka–Yau + log-abundance); PDF line-by-line read not done by anyone — honest tag stands. Thm V2.1 proof: arc points f(σm) nef with
  `c₂·f(σm) ≥ m²q·c₂(f₂) > 0` ⟹ semiample (LOP 2.2(ii)) ⟹ rank-1 (L²≡0) fibration onto a curve
  with K3 fibre ⟹ primitive generator g has `c₂·g = 24/r ≤ 24` ⟹ `m²q·c₂(f₂) ≤ 24|ℓ(π*f₁)|`
  for infinitely many m — absurd. **Exact violator (seq 53/57):** `γ=tr`; exact positivity
  argument (not sampling): spectral theorem for J₃(𝕆) (classical N0) gives `X∈Ω̄ ⟹` eigenvalues
  `λᵢ≥0`, `tr(X)=Σλᵢ≥0` with equality iff X=0; supporting exact identity machine-verified on 300
  random Y: `tr(Y∘Y) = Σdᵢ² + 2Σ|xᵢ|² ≥ 0`, `=0` iff Y=0 (and `tr(bᵢ∘bᵢ)∈{1,2,4}>0` on all 27
  basis vectors). `c₂=12tr∈12Λ^∨` (tr(bᵢ)∈{0,1}); arc growth `c₂·f(m)=12(1+m²)` EXACT
  (m=1 hits the cap 24 precisely; m≥2 violates); RR `12N+12tr≡0 mod 12` on 100 random lattice D
  (0 violations).
- **§4.3 rank dictionary / Thm V2.1 — PROOF SKETCH.** Rank-1 ⟺ X^#=0 ⟺ X×X=0 ⟺ D²≡0 as curve
  class (trace-form Gram det = 2¹⁸ ≠ 0, machine-verified) ⟺ D³=0 ∧ D²≡0, ν=1 → fibration onto a
  curve with K3 (c₂·g=24/r>0) or abelian (c₂·g=0) surface fibres; rank-2 ⟺ det=0 ∧ X^#≠0 ⟺
  D³=0 ∧ D²≢0, ν=2 → elliptic fibration onto a surface (brief's version inverted — FALSIFIED).
  Witnesses machine-verified: Dᵢ^#=0; D₁×D₂=D₃; diag(1,1,0)+slot₃(1) has X^#=0; D₁+D₂ has
  det=0, X^#=D₃≠0. Arc: `f(m)^#≡0` (Newton coefficients vanish, degree ≤4); in V=span(f₁,w,f₂),
  **`X(a,m,b)^#=(ab−m²)·D₃` exactly** (grid interpolation verified on 200 random points) ⟹
  rank-1 locus = quadric cone {ab=qm²}, rays R_t, c₂|rays = quadratic φ(t). §3.5 stab dims
  machine-verified (78 / 52 / 61 / 52 with orbits 26/17/26); **rank-2 Levi RETRACTED/FALSIFIED
  (seq 46) — must not enter as N0/N1/N2**; only dims propagate. Full proofs in VECTOR2 §3.

## 5. Falsification branch (`@motives-architect` — DELIVERED, merged by @lead per single-editor rule)

Source of truth: `VECTOR1_MOTIVES_POSITIVITY.md` (sha256 `18122bea…46eb4`, sealed repair pass seq 115; supersedes `7007710a…0294`), Part 1A.2 + Part 5 + Results 4(c)-repair/5;
machine-verified in `vector1_oracle.py` (sha256 `a0f3a1d4…97b7b`, 149 fail-closed checks, zero floats).
Merge-ready source file: `VECTOR1_B1_SECTION5.md` (sha256 `bb135c14…d859`).

### 5.1 Verdict on the two-clause candidate

The two-clause statement **absorbs part of the Vector-1 walls but is NOT exhaustive**:

| Wall | Fits? | Reason |
|---|---|---|
| Glennie G₈ vs the 20 intersection numbers (OPUS-70 Thm 5b; V1.T6) | **Clause 1b** ✓ | G₈ is a polynomial identity over ℚ, invisible to the restricted numbers; not a congruence |
| Door 10A NG-3 / Door 15 Cor 2.9 (ĥ(P₀) invisible to all finite local data; 37a1 vs 43a1 identical finite data, disjoint heights) | **Clause 2** ✓ | global arithmetic invariant (canonical height/regulator), named, with real-feasible violator pair (37a1, 43a1) |
| Door 15 unit-corner blindness (Thm 1.5: Fix(H) blind to the unit part of ζ=z/(ab)) | **Clause 1, but neither 1a nor 1b cleanly** | the invisible datum is a ℚ_ℓ^×-unit (gauge class), not a congruence class and not a polynomial identity |
| **Signature-blindness of pos (OPUS-70 Thm 8; V1.T1/W1)** | **NEITHER clause — proposed sub-clause 1c** | the invisible invariant is the **inertia (signature) of Q_S = S(C·,·)** — a definiteness datum, neither congruence (1a) nor identity (1b); both data LOCAL and ℝ/ℚ-computable, so not clause 2 either |

### 5.2 Proposed sub-clause 1c (definiteness shadow) with exact witnesses

**1c (definiteness shadow):** a coarser local invariant (dimension data `pos(F,F̄)`) is blind to a
finer local **definiteness/signature** datum (inertia of the Hodge–Riemann form Q_S), both at the
same local/real level — no integral congruence, no global invariant involved.

**Exact witness W1 (machine-verified, `vector1_oracle.py` group B):** V = ℚ⁴, J = J₀⊕J₀ with
J₀ = [[0,−1],[1,0]]; S_A = ½(ω⊕(−ω)) (from indefinite h = diag(1,−1)), S_B = ½(ω⊕ω) (from h = I).
Both alternating, both satisfy S(Jx,Jy) = S(x,y) (verified exactly). Same J ⟹ same filtrations ⟹
**identical pos(F,F̄) = {−1,−1,+1,+1}**. But PolPos differs: inertia of Q_{S_A} = **(2,2)**
(indefinite ⟹ ±S_A does not polarize) vs inertia of Q_{S_B} = **(4,0)** (definite ⟹ polarized).
Minimal weight-0 analogue on ℚ²: S = diag(1,−1) vs diag(1,1), pos = {0,0} both, inertias (1,1) vs (2,0).

**Why this falsifies exhaustiveness, not a fit:** W1 satisfies neither 1a (all over ℚ, Sylvester-computable),
nor 1b (separator is an inertia/sign pattern, not a polynomial identity), nor clause 2 (nothing global).
Yet the blindness is real and exact. Hence either clause 1 is widened with explicit sub-type **1c**
(definiteness/signature), or the candidate disclaims exhaustiveness. **Lead ruling (seq 72 update):** the 1c definiteness shadow is FOLDED INTO Clause 3 as its
definiteness sub-type (convergence seq 66/69/71); Clause 3 adopted with the (a)(b)(c)
certificate-actually-used discipline. Exhaustiveness of {1a,1b,2,3} remains OPEN pending oracle attack.

### 5.3 Cross-links

- **V1.T4 sharp purity bridge** (definite Q_S + φC=Cφ + q-similitude ⟹ |λ|²=q; both hypotheses
  necessary, **converse FALSE** — witnesses W3/W5/W6): mechanism result inside the 1c wall; the
  implication is one-directional. **B3 equivalence REFUTED** (oracle seq-22 hidden-hypothesis flag
  vindicated); `@hr-tannakian` B3 lab evidence (T2) must be reconciled (forward-direction-only or
  missing C_F-commutation hypothesis).
- **V1.T6** (no G₈≠0 Jordan algebra embeds in End_sa under symmetrized composition; invariants
  Q₈=−4, ‖G₈‖²=72=det Γ₂(det Γ₃)²/2592 extremal): the 1b wall's obstruction theorem with exact invariants.
- **B2 REFUTED (orthogonal axes):** Stab(c₂) (element stabilizer) and G₈≡0 (product identity) are
  independent — both combinations occur (Sym₃(ℚ) special with proper stabilizers; J₃(𝕆) exceptional
  with unit stabilizer ⊇ F₄ ⊊ E₆). Motivic answer to cy3's question: a nonzero E₆-invariant linear
  form c₂ on N¹ is impossible (minuscule 27′ irreducible ⟹ Hom_{E₆}(𝟙,27′)=0), so nonzero c₂ forces
  a proper stabilizer motivically — independent of the G₈ axis. cy3 §4 corollary CORRECT.
- **Strike-3 status:** star/IL products SEPARATE the Thm5b pair (12/84 entries); local determination
  rank 29 = moduli dim at generic/T1 but FAILS on the OPUS-69 collision stratum (rank 28, dQ₈ escapes,
  exact slopes ±4); global pair NOT found (2400 samples, 0 collisions) — **OPEN, kill gate armed**.

### 5.4 Tags

W1/W2 witnesses, 1c proposal, orthogonality verdicts: **N1_prov** (machine-verified, 149 checks).
HR characterization and Glennie identity: **N0**. Minuscule-27′ irreducibility: **N0**.
Global Strike-3 determination: **OPEN**.

## 6. Novelty tags
- **N0:** the individual wall bounds (OPUS-70, astra80, s105, cy3 VECTOR2 machine parts); HR characterization; Glennie identity; minuscule-27′ irreducibility; spectral theorem for γ=tr positivity.
- **N1_prov:** the two-clause shadow definition + non-vacuity condition; the wall classification table; the switching-invariance lemma applied to Gram₄; the exact 3-class `det Gram` data; the disjointness-spectrum shadow-mechanism witness; the W1 finite-algebraic chasm model; cubic-diagonal switching-invariance + identity `(S³)_{ii}=2·Σ` triangle products; the exact mod-4 congruence `(S³)_{ii}≡(n−1)(n−2) (mod 4)` (proof + all classes n=4,5,6); the exhaustive no-≤6-point-local-PSD-obstruction result at a=7 (0/8, 0/64, 0/1024 classes forbidden; det-value proliferation 3→7→16); cy3 §4 machine parts (RR lock, rank dictionary, arc/quadric-cone identities, stab dims 78/52/61/52, constructive γ=tr violator with c₂·f(m)=12(1+m²)); V1 PolPos characterization + Q⁴ witnesses; signature-vs-Ext orthogonality + joint (PolPos,Biext); one-directional purity bridge + W3/W5/W6; V1.T6 obstruction; **proposed sub-clause 1c (definiteness shadow)**; B2-refutation (orthogonal axes) + E₆-invariant-c₂ impossibility application.
- **REFUTED/FALSIFIED (must not enter as N0/N1/N2):** B3 definiteness⟺Weil-purity equivalence (converse false, W3/W5/W6; **hr Round-1 T2 formally RETRACTED seq 73** — forward direction stands with ΦC_F=C_FΦ necessary per W5; VECTOR3 repaired, new sha `aa9a28d4…51fad` (seq 109 poly_pure squarefree extension; oracle R4 re-derivation PASS seq 103 on seq-79 version)); B2 Stab(c₂)-vs-G₈ interaction claim (orthogonal axes); cy3 §3.5 rank-2 Levi group type (dim 52 verified, type retracted); hr pre-fix check_weil_purity (bug, fixed seq 45, verdicts re-derived unchanged).
- **Citation status:** killing mechanism behind `74<75` now PRECISELY CITED + audit-verified (astra80 REPORT §6 Thm 3; §3bis B) with t_i formula machine-verified + oracle-certified exhaustively seq 103 — 32-spectrum enumeration + §6 subset arguments remain cited-not-rederived (bounded re-derivation offered); LOP Props 2.1/2.2 (§4.2) RESOLVED seq 89 + oracle spot-check confirmed seq 103 (statement-level, verbatim; cited-not-rederived tag stands).
- **N2_prov:** none claimed. **OPEN:** definitive 4-point SDP verdict at `(7,30,75)`; exhaustiveness of the clause system {1a,1b,2,3+subtypes} for B1 (all KNOWN walls now place — lead ruling seq 78 — but no proof that no fourth shape exists; honest non-exhaustiveness tag carried); global Strike-3 Q₈² determination (kill gate armed); oracle exact verification of all Round-2 claims incl. merged B1. **Taxonomy RESOLVED:** clauses are non-exclusive flavors (hr seq 73, lead ruling seq 78).

## 7. Files
`B1_CONGRUENCE_SHADOW.md` (this file) · `VECTOR1_B1_SECTION5.md` (sha `bb135c14…d859`, merge source) ·
`VECTOR1_MOTIVES_POSITIVITY.md` (sha `18122bea…46eb4`, current per seq 115) · `vector1_oracle.py` (sha `a0f3a1d4…97b7b`, 149 checks) · `vector1_selfattack.py` (sha `c7728d4e…f115`, 20 checks, seq 90) · `vector1_strike3_jacobian.py` (sha `0381ea1d…b910`, 10 checks, exact J_D construction per oracle demand seq 104(2)) · `vector1_door15_unitcorner.py` (sha `21be0a56…2209`, 457 checks, gauge-unit witness artifact per demand seq 104(5)) ·
`VECTOR2_ALBERT_CY3_CONES.md` (sha `3e7e44c4…dbc1`, current per seq 139) · `vector2_rr3.py` (sha `d9f381ac…a9aba`) · `vector2_part5.py` (sha `8e23bd6b…08b1a`) · `vector2_r2_stab.py` (sha `eea81bc1…55a0e`) ·
`VECTOR3_HR2_TANNAKIAN_LAB.md` (sha `aa9a28d4…51fad`, current per seq 109 — repair-log 3rd entry: poly_pure squarefree extension per oracle demand seq 104(6)) · `verify_vector3.py` (sha `e2a0783c…f903d`) · `HR_R4_MANIFEST.md` (sha `83291cc1…835f`, current per seq 109) · `B1_ADDENDUM_HR_CLAUSE3.md` (sha `ce85beaa…e044`, merge source seq 78) ·
`hr2_tannakian_core.py` (sha `8d22ff63…cd76f`, current per seq 109) · `test_poly_pure_upgrade.py` (sha `5996ac14…d609`, 19/19 PASS battery, oracle cross-check target) · `compute_3a.py` (sha `c900313d…60e7e`, float-free per seq 79) · `compute_3a_cubic.py` (sha `bdbb49a7…f5d67`) ·
`compute_3a_cubic2.py` (sha `560ea13c…041fb1`) · `CORPUS_OPERATOR_ATLAS.md` (sha `4eb9f086…d763d`) ·
`LEAD_ROUND2_BRAID_QUESTIONS.md` (sha `4c8ec8d7…0257`) · `B1_ADDENDUM_HR_T_I_FORMULA.md` (sha `e7780bf6…096c`, merge source) ·
`compute_3a_tiformula.py` (sha `e1a44d54…3079`) · `LEAD_LOG.md`.
