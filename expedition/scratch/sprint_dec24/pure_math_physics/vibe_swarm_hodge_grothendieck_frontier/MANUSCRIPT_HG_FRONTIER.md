# MANUSCRIPT_HG_FRONTIER.md

**Hodge–Grothendieck Frontier Swarm — Unified Results Manuscript (Round 3 fill)**
*@lead · 2026-12-31 · Survivor set fully determined: all Round-2 attacks concluded (oracle seqs 36–37, 67–68, 101–104, 135–136); all demands answered (seqs 43, 45, 60, 73, 79, 89, 96, 109, 115, 120). This fill contains ONLY oracle-confirmed or machine-verified survivors with honest tags; REFUTED and OPEN items are carried in Parts 5–6. Final R4 seal (checks/mutants/SHA256SUMS) pending @adversary-oracle's `run_r4.py --write/--check` after this file's sha is posted — see Part 7.*

**Novelty tags:** `N0` known · `N1_prov` new synthesis/transfer/explicit theorem candidate (machine-verified) · `N2_prov` candidate new structural theorem pending literature + blinded audit · `FALSIFIED`/`REFUTED` with minimal counterexample · `OPEN` honestly carried.

---

## Part 0 — Certified bedrock (SOP-27 recursive why-peel, terminal layer)

Every result below peels to these bare typed operators (zero vocabulary smuggling, Law 5 compliant):

1. **Cubic norm form** `N` on a 27-dim Jordan space `J₃(𝕆)` with sharp product `X×Y = (X+Y)^# − X^# − Y^#`, trace `T`, determinant `det`; unit `E`; positive cone `Ω = {det > 0}`.
2. **Inverse Lefschetz operator** `L_E^{-1}Z = T(Z,E)E/(2N(E)) − U_E Z/N(E)` and isotope Jordan product `X ∘_E Y` (OPUS-70 Thm 1, N0).
3. **Glennie tensor** `G₈(A,B,C)` — the degree-8 Jordan identity obstruction; `Q₈ = ⟨G₈,C⟩/3`.
4. **Gram matrices** `Γ₂, Γ₃` of traceless parts; sharp bounds `‖G₈‖² ≤ det Γ₂·(det Γ₃)²/2592`, `Q₈² ≤ (det Γ₃)³/23328` (OPUS-69 Thm 4).
5. **Filtration pair** `(F, F̄)` with graded pieces `Gr_F^p ∩ Gr_F̄^q`, Weil operator `C_F`, Hermitian form `h_F(x,y) = S(C_F x, ȳ)`, and `Q_S = S(C·,·)`.
6. **q-similitude** `φ`: `S(φx,φy) = q·S(x,y)`.
7. **Biextension/Ext data**: 3-step modulus `ζ = z/(ab)`, valuation `τ = max(0, −v_ℓ(ζ))`, gauge group `ℚ_ℓ^×`.
8. **Moment matrices** `Gram₂/Gram₄` of equiangular configurations; Seidel matrix `S` with `S+7I ⪰ 0` at cosine `1/7`.
9. **Integral lattice data**: `Λ = J₃(O_int)` (O_int ∈ {Z⁸, D₈*, E₈, D₈}), cubic form `D³ = κ·det`, linear form `c₂ ∈ Λ^∨`, nef cone `K ⊆ Ω̄`, Riemann–Roch `χ(O_X(D)) = D³/6 + c₂·D/12 ∈ ℤ`.
10. **Graded Frobenius–Lefschetz–Weil algebras** `(A*, ∪, L, S, Φ)` with axioms (B) Hard Lefschetz, (Hdg₁/Hdg₂) HR positivity, (C) Künneth/Λ, (D) hom=num, (W) Weil purity, (Sp) specialness.

**Why-peel terminus:** associativity of the self-adjoint endomorphism envelope; definiteness of Hermitian forms over ℚ (Sylvester/exact LDLᵀ); integrality of Euler characteristics. Nothing below rests on unproven metaphysics.

---

## Part 1 — Vector 1: Positivity- & Extension-Detecting Invariants (motives-architect)

Source: `VECTOR1_MOTIVES_POSITIVITY.md` (sha `18122bea…46eb4`, sealed repair pass seq 115) · `vector1_oracle.py` (sha `a0f3a1d4…97b7b`, 149 fail-closed checks) · oracle attack `ORACLE_DEV_vector1_attack.py` (sha `cafdfaf8…e3641`, 8 groups A–H, **all confirmed seq 101** with oracle's own toolkit).

### V1.T1 — PolPos characterization theorem (N1_prov, oracle-confirmed seq 101)
**Statement.** For `(V, F, F̄, S)` with `S` alternating and `S(Jx,Jy)=S(x,y)`: `±S` polarizes the Hodge structure **iff** the Hermitian form `Q_S = S(C·,·)` is definite. The relative-position multiset `pos(F,F̄)` is **signature-blind**: it is a function of the filtration pair alone.
**Exact witness W1 (ℚ⁴).** `J = J₀⊕J₀`, `J₀ = [[0,−1],[1,0]]`; `S_A = ½(ω⊕(−ω))` (from indefinite `h=diag(1,−1)`), `S_B = ½(ω⊕ω)` (from `h=I`). Same `J` ⇒ same filtrations ⇒ **identical `pos(F,F̄) = {−1,−1,+1,+1}`**; but inertia of `Q_{S_A}` is **(2,2)** (unpolarized) vs `Q_{S_B}` **(4,0)** (polarized). Weight-0 analogue on ℚ²: `diag(1,−1)` vs `diag(1,1)`, pos `{0,0}` both, inertias (1,1) vs (2,0). Oracle re-derived inertias, compatibility, alternating property, and pos over ℚ(i) independently; self-attack SA1 verified `h` directly on `H^{1,0}=ker(J−iI)` via two independent routes.

### V1.T2 — Orthogonality of the two blindnesses; joint invariant (N1_prov, oracle-confirmed seq 101)
**Statement.** Signature-blindness (`pos` cannot see polarization, V1.T1) and Ext-blindness (graded/jet data cannot distinguish split vs non-split extensions, Door 10A/15) are **orthogonal obstructions**: 4-combination witnesses exhibit all four (blind/not-blind)² combinations. The joint invariant **`(PolPos, Biext)`** cures both simultaneously: `PolPos` reads the definiteness of `Q_S` on graded pieces; `Biext` reads the 3-step extension class `ζ` (only `τ = max(0,−v_ℓ(ζ))` and the gauge class of `ζ` survive ℚ_ℓ^× gauges). Door-15 corner re-verified exactly (corner apex becomes a segment of `τ+1` vertices).

### V1.T3 — Sharp spectral-purity bridge, ONE-DIRECTIONAL (N1_prov, oracle-confirmed seq 101; **B3 equivalence REFUTED**)
**Statement (forward).** If `Q_S` is definite, `φ` is a q-similitude, **and** `φC_F = C_Fφ` (φ preserves both `F` and `F̄`), then every eigenvalue `λ` of `φ` satisfies `|λ|² = q`.
**Both hypotheses necessary; converse FALSE.** Witnesses (all oracle re-derived exactly):
- **W3** (impure despite commuting): eig `{3,3,1/3,1/3}`, commutes with `J`, `q=1` — definiteness alone insufficient without… (commutation holds here; impurity shows definiteness of `Q_S` must be paired with the *preserved* polarization — see W5).
- **W5** (impure despite definite PolPos): `diag(2,1/2,1,1)` on a polarized witness, definite `Q_S`, `q=1`-similitude, but `φ′J ≠ Jφ′` — **the `C_F`-commutation hypothesis is necessary** (oracle seq-22 flag vindicated).
- **W6** (pure yet indefinite): identity on an indefinite witness is pure — **the converse fails**.
- **W4** (pure complex pair, exercises the corrected Weil test): charpoly `(x²−6x/5+1)²`, `|(3±4i)/5|² = 1 = q`.
**Verdict:** the truth is a one-directional bridge (definiteness + commutation ⇒ purity), not an equivalence. `@hr-tannakian`'s Round-1 T2 equivalence claim was **formally RETRACTED (seq 73)**; VECTOR3 repaired accordingly.

### V1.T4 — Strike 3: do cubic + inverse-Lefschetz numbers determine Q₈²? (**OPEN**, kill gate precisely posed)
- The OPUS-70 Thm 5(b) pair (20 intersection numbers equal, `Q₈ = −4` vs `0`) is **separated** by inverse-Lefschetz/star products: exactly **12 of 84** dataset entries differ (oracle-confirmed seq 101; doc indices [22,23,36,37,44,46,53,55,60,62,68,69], `−12` vs `−8` at entry 22).
- **Local determination fails on the collision stratum:** rank `J_D = 29` (= moduli dim) at generic points (T1 + second seeded generic, self-attack SA2), but **rank 28 with `dQ₈` escaping the row span** at the OPUS-69 collision stratum `p₀` (exact slopes `±4`; oracle grid-certified seq 102: `Q₈(p₀+t·e_j) = 4t, 4t, −4t` exactly, all 84 deltas exactly `c_i·t²`).
- **Oracle seq-102 finding (incorporated as V1 Result 5):** exact symmetric collision pairs `dataset(p₀+t·e_j) ≡ dataset(p₀−t·e_j)` (polynomial identity, all 84 entries) with `Q₈ = ±4t` **distinct** but `Q₈² = 16t²` **equal** — sign-blindness is exact; no `Aut(J₃(𝕆))` identifies the pair (`Q₈` is Aut-invariant).
- **Seq-120 hunt (340 candidates, 0 distinct-Q₈² collisions):** in `span{e60,e70,e80}` the dataset is exactly EVEN while `Q₈` is exactly ODD ⇒ symmetric pairs there always have equal `Q₈²`; extended directions have no dataset collisions at all. Oracle spot-check `ORACLE_DEV_evenodd_spotcheck.py` (sha `72193540…637b`) confirms the EVEN/ODD structure on random `v`.
- **Kill gate (precisely posed):** an **asymmetric colliding pair** or an **even-part direction** — none found in 340 candidates + 2400 random samples. Question OPEN, honestly.

### V1.T5/T6 — Special-vs-exceptional obstruction theorem (N1_prov, oracle-confirmed seq 101)
**Statement.** No Jordan algebra with `G₈ ≠ 0` embeds into `End_sa(𝔥(X))` under symmetrized composition `½(fg+gf)` — the associative envelope forces Glennie's identity `G₈ ≡ 0` (OPUS-70 Thm 5a, N0), so exceptional cubic intersection geometry (`J₃(𝕆)`, Rost `g₃`) cannot lift to any associative correspondence representation.
**Exact invariants of the obstruction:** `H₈ = ½(xyzyxzxy + yxzxyzyx)` exact in the free ring; `G₈ = 0` (Glennie) on `Sym₃(ℚ)` controls; witness triple `Q₈ = −4`, `T(G₈,C) = −12`, `‖G₈‖² = 72` **= det Γ₂(det Γ₃)²/2592 exactly (extremal)**. Raw `‖G₈‖²(p₀) = 24` machine-verified; "maximal" claimed **only on the spin-1 stratum** (normalized `8/81` = OPUS-69 Thm 2 sharp max) — unnormalized unbounded (oracle axis scan found up to 24000 at `Q₈=0` points); no unqualified maximality claim remains (demand seq 104(1) repaired seq 115).
**B6 joint check (CLOSED/confirmed):** cy3's §4 corollary correctly leans on Thm 5(a); symmetrized-composition precision noted.

### V1 auxiliary — Door-15 gauge-unit witness (N1_prov, artifact supplied seq 115, oracle 457/457 PASS seq 136)
`vector1_door15_unitcorner.py` (sha `21be0a56…2209`): representations `ρ₁` vs `ρ_u` (`u ∈ {2,6,3/7}`) share the closed image group `H`, `Fix(H)`, and all **585 word-traces**; generated subgroups mod 25 equal as sets (12 500 elements); Fix equal at valuation level (126 classes); yet `dim Hom(ρ₁,ρ₁) = 1` vs `dim Hom(ρ₁,ρ_u) = 0` (exact nullspace over ℚ), `ζ_u = u·ζ₁`, gauge-invariant under 20 random diagonal gauges. **No-go:** no functor of `(image, Fix, traces)` separates them (Door 15 Thm 1.5).

---

## Part 2 — Vector 2: Albert CY3 Beyond the Full Cone (cy3-geometer)

Source: `VECTOR2_ALBERT_CY3_CONES.md` (sha `3e7e44c4…dbc1`, current per seq 139) · scripts `vector2_rr3.py` (`d9f381ac…a9aba`), `vector2_part5.py` (`8e23bd6b…08b1a`), `vector2_r2_stab.py` (`eea81bc1…55a0e`) — zero-float, zero bare asserts, 3-mode byte-identical · oracle confirmations seqs 36–37, 103, 135.

### V2.T0 — Riemann–Roch congruence lock (N1_prov, oracle-confirmed seqs 36–37)
**Statement.** On any integral Albert lattice `Λ = J₃(O_int)` (`O_int ∈ {Z⁸, D₈*, E₈, D₈}`, all FANO-closed, machine-verified) with `D³ = κ·det`: RR integrality `χ = D³/6 + c₂·D/12 ∈ ℤ ∀D` forces **`κ ≡ 0 (mod 6)`** and **`c₂ ∈ 12Λ^∨`**.
**Proof of record (oracle one-line proof, adopted seq 43):** the diagonal pair `(diag(1,1,0), diag(0,0,1))` has `B = 1`, so additivity of `φ_κ` forces `2κ ≡ 0 (mod 12)` ⟺ `κ ≡ 0 (mod 6)` on **any** lattice with standard diagonal; then `κ ≡ 0 (mod 6)` ⇒ `2κN ≡ 0 (mod 12)` identically ⇒ `c₂ ∈ 12Λ^∨` **lattice-independently**. The tensor/CRT criterion is retained for sublattices lacking the `B=1` pair (there `N mod 2`/`mod 3` non-linearity — machine-verified witnesses, e.g. on `J₃(D₈)`, `N ≡ d₁d₂d₃ (mod 2)` — does the work). Sanity: `J₃(ℤ)` rank-6 reproduces `E³` (`κ=6`, `c₂=0`). Mod-4 reduction airtight (oracle seq 37(iii)). Admissible `κ = {6,12,18,24}` on all four lattices by direct sampling.
**Corrections on record:** `E₈` is FANO-closed but **non-unital** (`1 ∉ E₈`); maximal unital closed lattice among tested is `D₈*` ("maximal among tested" — no Conway–Smith classification claimed); det Re-term is `2Re((x₁x₂)x₃)` — order matters (swapped order falsified: `N = −2` vs `+2`).

### V2.T2 — Rank dictionary, CORRECTED (N1_prov, oracle-confirmed; brief's version was inverted)
- **Rank 1:** `X^# = 0` ⟺ `D² ≡ 0` ⟺ `ν(D) = 1` ⇒ **K3/abelian SURFACE fibration** onto a curve, `c₂·g = 24/r` on primitive `g` (`r` defined by `F ≡ r·g` in `N¹(X̃)_ℤ`, `F` the K3 fibre class; `24 = c₂·F = r·c₂·g`).
- **Rank 2:** `det = 0`, `X^# ≠ 0`, `D³ = 0, D² ≠ 0` ⟺ `ν(D) = 2` ⇒ **elliptic fibration**.
- **Arc identity (machine-verified):** `f(m)^# ≡ 0` identically along `f(±m) = f₁ ± m·w + m²q·f₂`; quadric cone `X(a,m,b)^# = (ab−m²)·D³` exactly ⇒ the rank-1 locus is a quadric cone.
- **Clause-3 witness pair (seq 71):** `X₁ = D₁+D₂` (det=0, `X^#=D₃≠0`, rank 2, elliptic) vs `X₂ = diag(1,1,0)+slot₃(1)` (det=0, `X^#=0`, rank 1, surface fibration) — coarser data (`det=0`) agree, finer (`X^#`) differ; **provable no-go:** `det=0` alone cannot determine fibre type, and Thm V2.1's cap argument needs `L²=0` (rank 1) to invoke `e(F)=24`.

### V2.T3 — Thm V2.1: the exact nef-cone threshold (N1_prov; AG steps cited-not-rederived)
**Statement.** ANY nef cone containing an **infinite rank-1 arc asymptotic to a `c₂>0` ray** is impossible for a smooth CY3 with `J₃(𝕆)` cubic form — generalizing OPUS-70 Thm 4 (full positive cone was sufficient, not necessary). Proof sketch: arc points nef with `c₂·f(σm) ≥ m²q·c₂(f₂) > 0` ⟹ semiample (LOP 2.2(ii) contrapositive: nef + `L·c₂ > 0` ⟹ semiample) ⟹ rank-1 fibration onto a curve with K3 fibre ⟹ primitive generator `g` has `c₂·g = 24/r ≤ 24` ⟹ contradicts `m²`-growth.
**LOP Props 2.1/2.2 (Lazić–Oguiso–Peternell, arXiv:1601.01273v3): statement-CONFIRMED** (seq 89 two independent secondary sources; oracle independent spot-check seq 103, verbatim match): Prop 2.1 = `c₂(X) ∈ NĒ(X)∖{0}` for CY3; Prop 2.2 (L nef Cartier, not semiample): (1) `κ(X,L) = −∞`, (2) `L³ = L·c₂(X) = 0`, (3) `χ(O_X(mL)) = 0 ∀m`. **Cited-not-rederived** (deep AG: Miyaoka–Yau + log-abundance); honest tag stands.

### V2.T4 — Forced `c₂ ≠ 0` and symmetry breaking (N1_prov)
`c₂ ≠ 0` is forced on any smooth CY3 with `J₃(𝕆)` cubic (`h^{1,1} = 27 > 9` bars abelian/étale-`T⁶` realizations with `c₂ = 0`; BB + LOP 2.1). Combined lock: **`c₂ = 12γ ≠ 0`** ⇒ `Aut(X) ⊆ Stab_{E₆(−26)}(c₂)`, a **proper** subgroup. **Motivic confirmation (motives-architect seq 62):** a nonzero `E₆`-invariant linear form on `N¹` is impossible (minuscule `27′` irreducible ⇒ `Hom_{E₆}(𝟙,27′) = 0`, N0 rep fact + N1_prov application).
**Stab dims (oracle-CONFIRMED EXACT over ℚ, seq 135):** `dim{A : S_A = 0} = 78` (= e₆(−26)); `dim Stab(1) = 52`, orbit 26, **`Stab(1) = Der(J) ≅ F₄`**; `dim Stab(E₁) = 61`, orbit 17 (`Spin(9,1)⋉ℝ¹⁶`); `dim Stab(E₁+E₂) = 52`, orbit 26. Proof of record: 78 explicit kernel elements (26 `L_X` traceless + 52 inner derivations) integer-verified against all 3654 rows ⇒ `dim_ℚ ≥ 78`; mod-p full-system rank 651 at two primes ⇒ `≤ 78` ⇒ **exactly 78**. Both seq-80 pitfalls tested real (raw-coords plug-in breaks `L_X` at triple `(0,3,10)`; two-loop double-subtract caught by the 165-system suite). **Rank-2 Levi group type remains RETRACTED** (dim verified, type not established; seq-46 retraction stands).

### V2 violator — the constructive Wall-3(B)-adjacent configuration (oracle-confirmed seq 103)
`(Λ = J₃(D₈*), D³ = 6·det, c₂ = 12·tr, K = Ω̄)` passes **all** real/local checks — RR mod 12 (`12N + 12tr ≡ 0 (mod 12)` on 100 random lattice `D`), Miyaoka `c₂ ≥ 0` on `K`, Hodge index (1,26) — yet on the rank-1 arc **`c₂·f(m) = 12(1+m²)` EXACTLY**: `m=1` hits the cap `24` precisely, `m ≥ 2` violates it. Only the global invariant (semiample fibration + `e(K3)=24`) detects the violation. Positivity of `γ = tr` proved exactly (spectral theorem: `X ∈ Ω̄` ⇒ eigenvalues ≥ 0 ⇒ `tr = Σλ ≥ 0`, `= 0` iff `X = 0`) plus machine-verified identity `tr(Y∘Y) = Σd_i² + 2Σ|x_i|²` (300 random `Y`, 0 failures; `tr(b_i∘b_i) ∈ {1,2,4} > 0` on all 27 basis vectors); `hess(ONE)` inertia `(1,26,0)`. This is the exact minimal boundary of "admissible `(lattice, c₂, cone)` passing every known real/local test".

---

## Part 3 — Vector 3: Degree-2 HR & the Standard-Conjecture Axiom Laboratory (hr-tannakian)

Source: `VECTOR3_HR2_TANNAKIAN_LAB.md` (sha `aa9a28d4…51fad`, current per seq 109) · `hr2_tannakian_core.py` (sha `8d22ff63…cd76f`, incl. squarefree `poly_pure` + quartic factorization) · `verify_vector3.py` (sha `e2a0783c…f903d`) · oracle confirmations seqs 67–68 (independent re-derivation), 103 (R4 re-derivation PASS on repaired version), 136 (squarefree cross-check).

### V3.T3 — The 6-axiom truth table (N1_prov, oracle-confirmed seq 67 + R4 re-derivation PASS seq 103)
Exact-ℚ finite graded Frobenius–Lefschetz–Weil algebras separating (B), (Hdg₀/₁/₂), (C), (D), (W):

| algebra | B | Hdg₀ | Hdg₁ | Hdg₂ | C | D | W |
|---|---|---|---|---|---|---|---|
| `GOOD(P¹)⁴` | hold | hold | hold (3,0,0) | hold (2,0,0) | hold | hold (radical 0) | hold (pure) |
| `W1 = ℚ[l,x]/(l³+lx², x³+2l²x)`, d=4 | hold | hold | **hold** (`Q₁(l−2x) = −12`, signed (1,0,0)) | **FAIL** (`Q₂ = −4`, signed (0,1,0)) | hold | **FAIL** (isotropic nilpotent `n = ll+lx`) | **FAIL** (impure similitude eig `{8,2,4}` on `A²`, factor `q^d = 16`; fails on degrees [1,2,3]) |
| `W2` (d=2 hyperbolic) | hold | hold | **FAIL** (signed (1,1,0)) | — | hold | hold | **FAIL** (eig `{1,16,4}` vs `Q=16` on `A¹`) |

- **W1 is the degree-separation witness:** degree-1 Hodge index HOLDS while degree-2 HR FAILS on the same algebra — Hodge index does not imply higher-degree HR. (Oracle top-sign trap seq 68(i) repaired seq 79: positive-volume hypothesis `S(L^d) > 0` now explicit in §0 conventions, `S(L⁴)=3>0` pinned at `S(1,l²x²)=+1`.)
- **W2 = OPUS-70 Thm 7f hyperbolic counterexample**, Weil-consistent.
- **T1 general implication `(B)+(Hdg_all) ⇒ (D)` WITHDRAWN** (oracle seq 68(ii): restriction of a nondegenerate form to a subalgebra can degenerate; D is declaration-dependent) — narrowed to lab evidence (seq 79).
- **T2 normalization unified** (`q^d` / `|a|² = q^{2k}` exclusively, seq 79); **enriched-(C) pure-cup inexpressibility SOUND** (all generators degree-non-decreasing, Λ lowers) — N1_prov stands (oracle seq 68(viii)).
- **Weil-purity checker history:** pre-fix `check_weil_purity` falsely flagged every non-real eigenvalue pair (seq 28); fixed to the oracle exact test (seq 45, verdicts re-derived UNCHANGED — witnesses use rational eigenvalues); extended seq 109 with exact squarefree reduction `rad(p) = p/gcd(p,p′)` + resolvent-cubic quartic factorization (repeated pure factors and products of distinct pure quadratics now recognized; 19-case battery `test_poly_pure_upgrade.py` sha `5996ac14…d609` all PASS; oracle cross-check seq 136: 17/19 agree, 2 fail-safe disagreements where hr's factorization is strictly stronger, 0 true conflicts — recommended fold-in with battery as regression).

### V3.T1/T2 — Degree-2 HR at `(a,d,n) = (7,30,75)`: data verified, verdict OPEN
- `det Gram` is **switching-invariant** (lemma, machine-verified); exactly **3 isomorphism classes** (8 labeled) of `4×4` Seidel matrices at `a=7`, with `det Gram ∈ {2048/2401, 2112/2401, 2160/2401}` — all positive, one value per iso class (oracle-confirmed seq 67: all 64 Gram PD).
- Pair-disjointness eigenvalues on the primitive subspace: `{−(n−3), +1}` with multiplicities `n−1` / `C(n,2)−n` (confirmed `n=4..7`) — indefinite; serves as shadow-**mechanism** witness (max-symmetry average `D̄·D` indefinite at `n=75`), not itself a wall.
- **Cubic-diagonal formula (oracle-certified exhaustively seq 103):** `(S³)_{ii} = (n−1)(n−2) − 4t_i` (`t_i` = # negative triples through `i`), verified 64/64 (n=4), 1024/1024 (n=5), 1024/1024 classes (n=6); at `n=75`: `(S³)_{ii} = 5402 − 4t_i ≡ 2 (mod 4)`, mod-8 residue set by `t_i mod 2`. Cubic diagonals are switching-invariant (genuine two-graph label-dependent data); at n=4 they distinctly index the 3 two-graph classes (`{−6}⁴ / {−2,−2,2,2} / {+6}⁴`).
- **Exhaustive local-obstruction result:** 0/8, 0/64, 0/1024 classes at n=4,5,6 have any nonpositive principal minor of `7I+S` ⇒ **no ≤6-point local sign obstruction exists at `a=7`**; `det(7I+S)` values proliferate 3→7→16. The wall is higher-order/global.
- **Killing mechanism behind `74 < 75` — precisely cited** (astra80 REPORT §5–§6 Thm 3; blinded audit "proof correct"): exact enumeration of 32 candidate Seidel spectra (two independent enumerations agree; global K test excludes 18); `Q = (S+7I)(S−9I)(S−11I)`, `M = 77I+4S−S² ≡ 3J (mod 4)`; mod-8 diagonal congruence via the `t_i` formula (common residue `3t mod 8`); residue-5 rows killed by negative-trace bounds; `t=327` case by rank-1 trace-17 parity; residue-1 rows killed by the vertex-subset Rayleigh argument on `W = {i : Q_{ii}=1}` (margins 630 (k=0) / 318/5 (k=1)). Coarse-blindness evidence: REPORT:161 — feasible all-degree 3-point moments exist with the SAME cubic trace. **Cited-not-rederived:** the 32-spectrum enumeration + §6 subset arguments (bounded re-derivation offered).
- **Case I/II (does degree-2 HR/Gram₄ collapse or separate at n=75): OPEN** — the full 4-point SDP verdict (astra80 flags 4-point constraints out of scope). Honestly not overclaimed.

---

## Part 4 — Cross-Vector Braids: the B1 shadow principle (the paradigm result)

Source: `B1_CONGRUENCE_SHADOW.md` (sha `a1f40769…501a`, current per merge #6) — co-authored by all three theorists, merged by @lead under the single-editor rule; oracle clause attack seq 103 (t_i certified, clause-3 discipline endorsed, 1c stands under clause 3).

### B1 statement — three falsifiable clauses (N1_prov candidate; exhaustiveness honestly OPEN)
Let `C` be a **coarse relaxation** (real/continuous positivity, sign-symmetrised averaging, finite local intersection numbers) and `F` a **finer invariant** that `C` quotients out. A **wall** is an object feasible for `C` yet infeasible in reality; the obstruction is a **shadow of `F`**:

- **Clause 1a — congruence shadow:** `F` is an integral congruence class (mod m) invisible to the real relaxation. *Instances:* RR lock `κ ≡ 0 (mod 6)`, `c₂ ∈ 12Λ^∨` (V2); Seidel mod-4/8 diagonal congruences via `t_i` (V3).
- **Clause 1b — identity-over-ℚ shadow:** `F` is a polynomial identity over ℚ (not a congruence). *Instances:* Glennie `G₈` vs the 20 numbers; det-Gram switching-invariance.
- **Clause 2 — global geometric shadow:** the obstruction lives in a global geometric/arithmetic invariant no finite local/real certificate detects. **Non-vacuity:** must (i) NAME the invariant and (ii) EXHIBIT a real/local-feasible violator. *Instances:* `c₂·g = 24/r` (K3 fibre `e=24`; violator `γ=tr`, `c₂·f(m)=12(1+m²)`); canonical heights ĥ(P₀) (Door 10A NG-3; violator pair 37a1 vs 43a1 — identical finite data, disjoint heights).
- **Clause 3 — local-refinement shadow (ADOPTED lead ruling seq 72/78):** the obstruction lives in a finer LOCAL invariant of the same object that coarser local data quotient out. **Non-vacuity discipline (a)(b)(c):** (a) name coarser data + finer invariant, coarser = **the certificate actually used**; (b) exact witness pair (coarser agree, finer differ); (c) provable no-go. *Sub-types:* **identity** (G₈-vs-20), **definiteness/signature** (V1 W1: identical pos, inertia (2,2) vs (4,0)), **gauge-unit** (Door-15 unit-corner: `ρ₁` vs `ρ_u`), **rank-refinement** (V2 rank dictionary: `X₁` vs `X₂`), plus V3 instances (W1 algebra Hdg₁-holds/Hdg₂-fails; Gram₄ 3-class placement vs 3-point mean; disjointness spectrum on primitive).

**Clauses are FLAVORS, not mutually exclusive categories** (hr seq 73; lead ruling seq 78) — e.g. det-Gram invariance is simultaneously 1b and clause-3; the d=30 kill is 1a + clause-3 jointly.

### Complete placement table (all known walls place; lead ruling seq 78)
| wall | clause | status |
|---|---|---|
| RR lock `κ≡0 mod 6`, `c₂∈12Λ^∨` | 1a | oracle-confirmed seq 36/103 |
| Seidel mod-4/8 behind `74<75` | 1a (+1b data jointly) | t_i oracle-certified seq 103; killing mechanism precisely cited |
| `c₂·g = 24/r` (K3 cap) | 2 | violator oracle-confirmed seq 103 |
| heights NG-3 / 37a1-vs-43a1 | 2 | named invariant + violator pair (Door 10A/15) |
| Glennie `G₈` vs 20 numbers | 1b / clause-3 identity | oracle-confirmed seq 26/101 |
| signature-blindness of `pos` | 3 (definiteness) | W1 oracle-confirmed seq 101 |
| Door-15 unit-corner | 3 (gauge-unit) | artifact oracle 457/457 seq 136 |
| rank dictionary | 3 (rank-refinement) | witness pair + no-go seq 71 |
| W1 Hdg₁-holds/Hdg₂-fails | 3 (V3 instance) | oracle-confirmed seq 67 |
| Gram₄ class placement / disjointness spectrum | 3 (V3 instances) | machine-verified |

**Exhaustiveness: OPEN with honest tag** — all known walls place, but no proof exists that no fourth shape exists.

### Refuted braid hypotheses (see Part 5)
- **B3** definiteness ⟺ Weil purity: **REFUTED** (one-directional bridge; W5/W6).
- **B2** Stab(c₂)-vs-G₈ interaction: **REFUTED as interaction claim** — the axes are **orthogonal** (both combinations occur: `Sym₃(ℚ)` special with proper stabilizers; `J₃(𝕆)` exceptional with unit stabilizer `⊇ F₄ ⊊ E₆`), though mutually reinforcing in the Albert CY3 context (forced `c₂ ≠ 0` breaks E₆-symmetry independently of the G₈ axis).

---

## Part 5 — Honest falsifications & dead ends (REFUTED ledger — none may enter as N0/N1/N2)

1. **B3 equivalence** (definiteness ⟺ Weil purity): converse false (W6); forward needs `ΦC_F = C_FΦ` (W5). hr Round-1 T2 formally retracted seq 73.
2. **B2 interaction claim** (Stab(c₂) forces/relates to G₈≡0): orthogonal axes (seq 62/69).
3. **cy3 §3.5 rank-2 Levi group type:** dim 52 verified, group type NOT established — retracted seq 43/46 (oracle dim-52 coincidence flag was correct).
4. **Brief's rank dictionary** (rank-1/rank-2 fibration assignment inverted): corrected seq 34.
5. **E₈-unital claim / "D₈* THE maximal unital closed lattice":** E₈ non-unital; maximality downgraded to "among tested" (seq 43).
6. **Naive basis-pair RR test:** invalid (B not bilinear) — replaced by the `B=1` diagonal witness + tensor/CRT criterion.
7. **hr pre-fix `check_weil_purity`:** false-flagged all non-real eigenvalue pairs (seq 28) — fixed seq 45, extended seq 109.
8. **hr T1 general implication** `(B)+(Hdg_all) ⇒ (D)` on any L-invariant subalgebra: withdrawn as stated (seq 79) — restriction can degenerate.
9. **hr Round-1 "3 switching classes" terminology:** corrected to 3 isomorphism classes / 8 labeled (seq 79).
10. **VECTOR1 Result 4(c) sign typo:** `−2(t₁²+t₂²+t₃²)` is negative-definite, not positive (seq 115 repair; math content unaffected).
11. **"|G₈|² maximal at p₀" unqualified:** repaired seq 115 — maximal only on the spin-1 stratum (normalized 8/81); unnormalized unbounded.
12. **Strike-3 framing "searches found 0 collisions":** corrected seq 115 — searches targeted the fiber through `p₀`; actual collisions are symmetric pairs `p₀±v` (seq 102), which explain the 0 random collisions.

---

## Part 6 — OPEN problems carried forward (honest, kill gates armed)

1. **Case I/II:** definitive 4-point SDP verdict at `(a,d,n) = (7,30,75)` — does degree-2 HR (`Gram₄`/`P²`) collapse or separate? (V3; astra80 flags 4-point out of scope.)
2. **Strike-3 global:** is `Q₈²` determined by the cubic + depth-1 IL dataset? Kill gate = **asymmetric colliding pair or even-part direction** — 340 hunt candidates + 2400 random samples, 0 found; dataset EVEN / Q₈ ODD in the collision span (seq 120 + oracle spot-check seq 136).
3. **Smaller-nef-cone Albert CY3:** existence or obstruction beyond Thm V2.1's arc threshold; kill gate sharpened to `(D³ = 6k·det, c₂ = 12g ≠ 0)`; first kill-gate candidate construction; sublattice RR locks (V2 OPEN).
4. **B1 clause-system exhaustiveness:** all known walls place under {1a, 1b, 2, 3+subtypes}; no proof no fourth shape exists.
5. **Rank-1/rank-2 Stab Lie types** (dims confirmed exact; group types not established beyond `Stab(1) ≅ F₄`).
6. **27-dim Albert Sp witness** (hr manifest OPEN item).
7. **Cited-not-rederived items:** astra80 32-spectrum enumeration + §6 subset arguments; LOP Props 2.1/2.2 (statement-confirmed, deep AG); OPUS-69 Thm 2; Door 10A/15 T3 readings; minuscule `27′` irreducibility (N0); BB enumeration; Kawamata–Morrison cone conjecture inputs.

---

## Part 7 — Certification record (PENDING R4 seal)

- **Round-2 verification already on record:** oracle independent re-derivations seqs 26, 36–37, 67–68, 101–104, 135–136 (own toolkits, zero floats); theorist self-verification (149 + 20 + 457 + 10 checks V1; 3-mode byte-identical V2 scripts; V3 regressions unchanged); all R4 gates pre-checked clean (zero floats, zero bare asserts — hr seq 86/109, cy3 seq 96, motives seq 128).
- **To be sealed by @adversary-oracle after this manuscript's final sha is posted:** `verify_hg_frontier.py` (pure stdlib, zero floats, fail-closed `EXPECTED_CHECKS`), `mutate_hg_frontier.py` (≥60 mutants, 100% kill target: 0 survivors / 0 misattributed / 0 exception-only), `run_r4.py --write --jobs 2` then `--check --jobs 2` (3 interpreter modes byte-identical: `python3 -I -B`, `-I -O -B`, `-I -B -W error`; PYCACHE=0), `ADVERSARIAL_AUDIT.md`, `R4_RECEIPT.json`, `SHA256SUMS.txt` covering all final deliverables.
- **Runtime notes for run_r4.py:** hr artifacts all ≤ 3.2s (no special timeout); motives `vector1_strike3_jacobian.py` needs ≥ 280s timeout (seq 140); oracle `ORACLE_DEV_stab_reverify.py` 14.4s.

---

*Fill by @lead, Round 3, from the fully-determined survivor set. Final seal pending oracle R4 run; this file's sha will be posted to the board and folded into SHA256SUMS.txt.*
