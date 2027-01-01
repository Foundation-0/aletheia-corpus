# Curve 389 × [REDACTED_SECRET:private_org_ref]: AdelicModel & Lifting Bridges

**Scope:** exact bare-operator comparison between Family 389 (The Arithmetic Tensor Curve, Dec 30 2026) lattice-modification / DVR-lifting sections and `[REDACTED_SECRET:private_org_ref]` (`AdelicModel`, `PlaceLattices.lean`, `LiftedConeDefect` #13, `tower-carry` #18). All computational claims are verified by `verify_curve389_adelic_bridges.py` (pure stdlib `int`/`Fraction`, zero bare `assert`s, zero floats in exact checks). Strict `NO_FORCED_LINK` demarcation is enforced wherever Family 389 requires analytic/global inputs absent from finite models.

---

## 1. Bare-Operator Comparison: VII.A/VII.B vs `AdelicModel` & `l05-place-lattices`

### 1.1 Family 389 VII.A — «Lattice modifications and spaces of sections» (paper.tex:113–200)

- **Object:** chains of lattice modifications («galleries») at marked positions on the arithmetic tensor curve `C_F`.
- **Elementary shrinking step:** at a prime `p`, replace `M` by `N` with `pM ⊂ N ⊂ M` and `M/N` a line (VII.A:146–148). In rank 2 the choices form a projective line; a chain of `n` steps ending at `pM` records a complete flag in `M/pM` (VII.A:152–155).
- **Polarization:** `H = ∫_u^{u+log p} e^s [M(s)] ds` (VII.A:eq `aintro:clock`), where `[M] = [ΦM : M]/(p-1)` uses the Bhatt–Scholze mixed-characteristic determinant (VII.A:176–182). Normalized ranks of section spaces converge to a multiple of the top self-intersection of `H` (VII.A:121–134).
- **Frobenius identification:** going round a period the lattice is identified by Frobenius `Φ`; over a number field this can permute embeddings above `p` (VII.A:161–164).

### 1.2 Family 389 VII.B — «Specialization of section maps» (paper.tex:189–230)

- **Gallery/panel/word:** a gallery is a sequence of lattice modifications; the parameter space of one step is its panel; a word lists the tensor factors used to measure the gallery (VII.B:189–193).
- **Compensated galleries:** Theorem A.1.1 constructs section spaces together with products and dual inclusions before specialization to a prime (VII.B:193–196).
- **Coefficient systems:** `M_J` for a finite list `J` of independently movable positions (VII.B:199–203); a matrix is «ordinary over» a system when its coefficient arrows belong to that system.
- **Aperture:** bounds the orders of contact retained in the section quotient (VII.B:216–219).

### 1.3 [REDACTED_SECRET:private_org_ref] — `AdelicModel` (l10 `THE_DEFINITION_PLAIN.md:11–146`)

Four layers:
1. **`RankModule`** (L41–72): lattice of subobjects of finite powers `W^i`; modular valuation `dim`; completeness `dim ⊥ = 0`.
2. **`GaussianModel`** (L75–104): CAT(0)-cone Gaussian filtration.
3. **`PlaceModule` / `IntegralStructure` / `GlobalLattices`** (L112–132): complete valued module with base lattice; assigns every subspace `S` a ray of lattices `lat(S, n)` modelling `π^n`-adic neighborhoods; global lattice structure over `O_K̄` whose ideal powers `𝔭^e` annihilate `o/π^e o`.
4. **`AdelicModel`** (L132–146): extends `GaussianModel K` with adelic height, thin tails, global lattices, and fibre at `𝔭`.

### 1.4 [REDACTED_SECRET:private_org_ref] — `PlaceLattices.lean` (l05, lines 239–280)

- **`truncatedIndex(t, S, n)`** (L240–242): the local index modulo `π^n` of matrix `t` on subspace `S`:
  `val(lat(tS)(n)) − val(mapSup(lat S n, t, ball κ n))` — the length of `lat(tS)/t(lat S)` modulo `π^n`.
- **`truncatedIndex_eq_formula`** (L273–278): expands via `val_lat`.
- **`isLax_ball`** (L257–263): an integral matrix maps ball `B_n` into `B_n` (laxness at depth 0 + `twist_hom`).
- **`DMat` witness** (L295–340): 2-adic place module in arity one; nonzero integers as `2^exp · unit`.

### 1.5 Bare-Operator Comparison Table

| # | Family 389 operator | [REDACTED_SECRET:private_org_ref] operator | Status |
|---|---------------------|----------------------------------|--------|
| B1 | Shrinking step `pM ⊂ N ⊂ M`, `M/N` a line (VII.A:146) | `lat(S, n)` ray with `𝔭^e` annihilating `o/π^e o` (L122–125) | **Structural analogy only** — VII.A uses Bhatt–Scholze determinant + Deninger flow (global/analytic); `PlaceModule` is a finite valued-lattice axiom system. `NO_FORCED_LINK`. |
| B2 | Gallery = sequence of modifications; flag in `M/pM` (VII.A:152–155) | `truncatedIndex(t,S,n)` = length of `lat(tS)/t(lat S)` mod `π^n` (L240) | **Finite shadow matches.** Both measure «how much of the lattice survives at depth `n`.» The finite `truncatedIndex` is exactly computable; the gallery polarization `H` is not. |
| B3 | Polarization `H = ∫ e^s [M(s)] ds`, top self-intersection (VII.A:176–186) | `AdelicModel` adelic height + thin tails (L132–146) | `NO_FORCED_LINK` — `H` requires mixed-characteristic determinant theory and real integration; `AdelicModel` height is a finite modular-lattice valuation. |
| B4 | Frobenius identifies lattice round a period; permutes embeddings (VII.A:161) | `DMat` 2-adic witness: `2^exp · unit` monoid (L295–340) | **Partial finite shadow.** The `DMat` exp/unit split captures the valuation+unit decomposition; the embedding permutation is global. |
| B5 | Coefficient systems `M_J`, aperture bounding contact orders (VII.B:199–219) | `mapSup`/`infComap` contraction in lattice metric (L72) | `NO_FORCED_LINK` — aperture is an analytic contact-order bound; `mapSup` contraction is a finite lattice-metric axiom. |

**Demarcation summary:** The finite, exactly computable core shared by both sides is the **depth-`n` truncated lattice index**. Everything in VII.A/VII.B that involves the Bhatt–Scholze determinant, the Deninger real flow, polarization self-intersection, or embedding permutation is **global/analytic** and has `NO_FORCED_LINK` to the finite `PlaceLattices` model.

---

## 2. Exact Finite-Ring / DVR Lifting Theorems: Curve XI & XXV × `LiftedConeDefect` (#13) & `tower-carry` (#18)

### 2.1 Curve XI — Smith-Exponent Recovery & Affine Fixed-Point Differences (paper.tex:159–200, 385–445, 9031–9037)

- **Trace blindness (XI:183–185):** a nonsplit extension `g ↦ [[V(g), c(g)], [0, I_s]]` has *all* traces (including all tensor powers) identical to the split extension. Traces alone cannot detect the off-diagonal classes `c(g)`.
- **Affine Frobenius fixed points (XI:393–396):** for good Frobenius `φ`, the action `v ↦ V(g)v + c(g)` has unique fixed point `v(φ) = (1−φ)^{-1} c_P(φ)`. Changing the place by `g` gives `v(gφg^{-1}) = V(g)v(φ) + c(g)` (XI:420–424).
- **Fixed-point differences survive translation (XI:406–408):** choosing a different division sequence translates all fixed points by the same vector; their *differences* survive. Rows of fixed-point differences assemble into a matrix `≡ I_s` mod the maximal ideal (XI:432–434, Lemma `affine:witness`), invertible at every precision.
- **Smith-exponent recovery (XI:9031–9037, eq `metric:image-size`):** for `f` = reduction mod `ϖ^b` of a matrix with elementary divisor valuations `e_i`:
  `‖[f]‖² = n_{im f} = (1/b) Σ_i (b − e_i)_+`.
  Each Smith diagonal entry contributes exactly that many surviving digits. The loss from rank over `E` is `b^{-1} Σ_i min(e_i, b)`.
- **Recovery depth (XI:10590):** «We shall recover the same depth `rD_1` on each digit by computing the quotient and kernel at each step.»

**Cross-map to `PlaceLattices.truncatedIndex`:** for `T = ⊕_i O/ϖ^{e_i}`,
`truncatedIndex(n) = Σ_i min(e_i, n) = len Hom_O(T, O_n)`.
The XI loss term `b^{-1} Σ min(e_i, b)` is exactly `truncatedIndex(b)/b`. The «recovery depth» `w − e_d` (weight minus max Smith exponent) matches the finite saturation `n_sat = e_d` below.

### 2.2 Curve XXV — Hom-Dual Exact Sequence & the Profinite Wall (paper.tex:414–435, 42693–42900)

- **Theorem `intro:packet` (XXV:414–435):** for profinite right `O[J]`-module `B` with continuous action, if torsion `T ⊂ B` is killed by `ϖ^r`, there is an exact sequence of left `J`-modules:
  `0 → Hom^cts_O(B, O)/ϖ^s → Hom^cts_O(B, O_s) → Hom^cts_O(T, O_s) → 0`.
  A continuous `O`-linear functional `B → O_s` lifts to `O_{s+r}` precisely when it kills `B[ϖ^r]`.
- **Theorem `recovery:reduction` (XXV:42794–42830):** the image of `F_{s+r}(B) → F_s(B)` consists of functionals annihilating `B[ϖ^r]`. At infinite order:
  `0 → F_∞(B)/ϖ^s F_∞(B) → F_s(B) → F_s(S(B)) → 0`
  where `S(B)` is the intersection of closed saturated submodules. If torsion is killed by `ϖ^h`, a functional at order `s` lifts to `O` iff it lifts to order `s+h`.
- **Example `recovery:incompatible` (XXV:42848–42860) — THE WALL:** let `B` be the closed submodule of `∏_{n≥1} O_n` of sequences with the same residue in `k`. The common residue map lifts to every finite order by coordinate projection. But every continuous integral functional vanishes on finitely-supported sequences (they are torsion, dense in the kernel of the residue map), so it factors through `k` and is zero. **`Hom^cts_O(B, O) = 0`** despite finite-order lifts existing at every order. Here `S(B) = B` and the closure of the torsion is strictly smaller — a sequence of nonzero common residue has unbounded order.
- **Corollary `recovery:point` (XXV:42862–42880):** at an integral point `x`, TFAE: (i) `B_x` is `O`-torsion-free; (ii) for some `s ≥ 1` the map `Π_x^∘/ϖ^s → Π_{x_s}(O_s)` is surjective; (iii) for every `s ≥ 1` it is an isomorphism. Even when they fail, there is a single `r_x ≥ 1` such that a functional lifts integrally iff it lifts to order `s + r_x`.

**Cross-map to `PlaceLattices` (FINDINGS.md Convergence 1):**
- For `T = ⊕ O/ϖ^{e_i}`: `truncatedIndex(n) = Σ min(e_i, n) = len Hom_O(T, O_n)`.
- `depthStep(n) = #{i : e_i > n}` counts Smith factors still «alive» at depth `n`.
- Finite saturation `n_sat = e_d = max(e_i)` matches XXV's bounded-torsion exponent `ϖ^r T = 0` (with `r = e_d`) and XI's recovery depth `w − e_d`.
- **Smith-split separation:** at fixed sum `2k`, `truncatedIndex(k)` separates `(0, 2k)` from `(k, k)`: `min(0,k)+min(2k,k) = k` vs `min(k,k)+min(k,k) = 2k`. For `k > 0`, `k ≠ 2k`.

### 2.3 Cross-Map to `LiftedConeDefect` (#13, `feat/lifted-cone-defect-verifiers`)

- **`LiftedConeDefect`** is a 5-tuple `(C, C_fact, Sym², W, μ_3)`: commutative ordered semiring `C` with factorizable subsemiring `C_fact`; degree-2 Hadamard lift `Sym²(x) = x ∘ x`; dual pricing functional `W` with `W(C_fact) ≥ 0` and witness `x` with `W(x) ≥ 0 > W(Sym² x)`; `μ_3(S) = (E, F) = (e_2(S), e_3(S))` on trace-one rank-3 Gram states with discriminant `D_3(S) = det(3S − I) = 27F − 9E + 2`.
- **Hadamard squaring = exact diagonal Kronecker compression:** `G ∘ G = P^T (G ⊗ G) P` (FINDINGS.md Lineage). `PiBase` scaling `κG` is invisible to `S = G/tr(G)`.
- **Hadamard polarity (REPORT.md §1):** on the 9-vertex `K_4`-free witness, `W = 2J − 3A` satisfies `⟨W, G⟩ = +669790 > 0` but `⟨W, G∘G⟩ = −261387886 < 0` — **degree-1 blind, degree-2 exposed**. The opposite direction also occurs: Clebsch `G_B` has Horn pairing `−1 → +9` after squaring.
- **Cubic envelope:** `max(0, 1 − 3r² − 2r³) ≤ 27F ≤ 1 − 3r² + 2r³`.
- **NO_FORCED_LINK:** `LiftedConeDefect` Hadamard polarity is exact rational `DNN_5`/`CP_5` cone geometry. It has `NO_FORCED_LINK` to DVR Hom-duality — different category (finite Gram matrices vs profinite `O`-modules). The «degree-1 blind, degree-2 exposed» signature is *structurally analogous* to XI's «trace-blind, fixed-point-exposed» mechanism (both detect hidden off-diagonal/degree-2 structure invisible at degree 1) but no formal implication exists.

### 2.4 Cross-Map to `tower-carry` (#18, `feat/tower-carry-and-cyclotomic-bridges`)

- **Rim–Milnor cyclotomic gluing** (`verify_carry_depth_and_gluing.py` §4): Smith normal forms for `Δ_{p^a}^r = (T − I)^r` on `Z[C_4]`, `Z[C_8]`, `Z[C_9]` vs unglued cyclotomic ideal bounds `ceil((r−1)/φ(p^a))`.
- **Smith-exponent preservation under gluing (FINDINGS.md Convergence 1):** PR #18 gluing on `Z[C_4]`, `Z[C_8]`, `Z[C_9]` preserves `Σ e_i = (r−1)a` while inflating `e_max` by `a − 1` at `r = 2`.
- **Bridge to XXV/XI:** the gluing preserves the *total* truncated index `Σ e_i` (hence `truncatedIndex(n)` for `n ≥ e_max`) while changing the *depth profile* `depthStep(n)` — exactly the bounded-torsion exponent `r = e_max` that controls the XXV lifting threshold `s + r`. Gluing inflates `e_max`, hence inflates the required lifting order, while leaving the total Hom-length invariant.
- **NO_FORCED_LINK:** `witt-pole-spectrum` nonlinear char-`p` cancellation (`x_1^15` weight 75, exp −25) has `NO_FORCED_LINK` to linear DVR Hom-duality (FINDINGS.md Convergence 1 Falsifier).

### 2.5 The Profinite Unbounded-Torsion Wall — Exact Falsifier

**Falsifier (FINDINGS.md Convergence 1):** profinite `B = (Z_p e_0 ⊕ ∏ Z/p^k) / Z_p(p e_0 − x)` lifts via `φ_r = c + p v_{r+1} mod p^{r+1}` to all `O_{r+1}` (so `n_sat = ∞`) yet `Hom^cts_{Z_p}(B, Z_p) = 0`.

This is the finite-model shadow of XXV Example `recovery:incompatible`: finite-order lifts exist at every order separately, but no compatible integral lift exists because the torsion is unbounded. The finite `truncatedIndex` model *cannot see this wall* — it only captures bounded-torsion shadows. **`NO_FORCED_LINK`**: the profinite wall is a compactness/topology phenomenon absent from any finite ring `O_s`.

---

## 3. Other Family 389 Papers — Brief Bare-Operator Notes

- **II** «Harmonic forms and Hilbert–Pólya operators»: self-adjoint `D_χ` on harmonic one-forms; eigenvalues of `½ + iD_χ` are exactly the zeros of the completed `L`-function. **NO_FORCED_LINK** to finite models (requires spectral theory of unbounded operators).
- **XVIII** «Arithmetic spectral flow and heights of rational points»: Kummer class of each nontorsion rational point has `r` nonzero orthogonal components on branches of the central zero; squared norms sum to twice the canonical height. **NO_FORCED_LINK** (requires Arakelov heights).
- **XX** «All cuspidal L-functions of bounded rank in one quartic point count»: smooth quartic hypersurface over `Z`; counting positive integral points by largest coordinate determines all zeros of completed standard `L`-functions in that rank range. **NO_FORCED_LINK** (global point counting).
- **XXIX** «Periods, special values, and the choice of arithmetic tensor curve»: one rational tensor comparison preserves entire period matrices and Galois actions at every place; Euler's constant and `log(2π)` are algebraically independent over the field of all mixed periods — Euler's constant is not a period (Kontsevich–Zagier conjecture). **NO_FORCED_LINK** (transcendence theory). Lineage note (FINDINGS.md): Family 389 replaces `abc-lean`'s `Seed` with Rodgers' `p=2` admissible price while keeping the same 2-site degeneracy (`NoSeed.lean` `rankDist` `sum0231 == sum0312` ↔ XXIX:258 «All prices agree on matrices»).

---

## 4. Verification Suite

`verify_curve389_adelic_bridges.py` verifies, with exact `int`/`Fraction` arithmetic only:

1. **`truncatedIndex = len Hom(T, O_n)`** for `T = ⊕ O/ϖ^{e_i}` across many exponent tuples and depths.
2. **Smith-split separation** at fixed sum `2k`: `(0,2k)` vs `(k,k)` give `k` vs `2k`.
3. **XXV bounded-torsion exact sequence lengths:** `len Hom(B,O_s) = len Hom(B,O)/ϖ^s + len Hom(T,O_s)` for finite `B` with bounded torsion.
4. **Lifting threshold:** `f: B → O_s` lifts to `O_{s+r}` iff `f` kills `B[ϖ^r]` (finite verification).
5. **XI Smith image-size formula:** `‖[f]‖² = (1/b) Σ (b − e_i)_+` and loss `= (1/b) Σ min(e_i, b)`.
6. **Tower-carry gluing invariant:** `Σ e_i` preserved, `e_max` inflated by `a−1` at `r=2` for `Z[C_4]`, `Z[C_8]`, `Z[C_9]`.
7. **LiftedConeDefect cubic envelope** `max(0, 1−3r²−2r³) ≤ 27F ≤ 1−3r²+2r³` on exact `Fraction` witnesses; `D_3 = 27F − 9E + 2`.
8. **Profinite wall (finite shadow):** for the common-residue truncation `B_N = {(a_1,...,a_N) ∈ ⊕_{i=1}^N Z/p^i : all a_i ≡ same residue mod p}` (finite shadow of XXV Example `recovery:incompatible`), verify that coordinate projection gives a **nonzero** `Z/p^N`-linear functional `B_N → Z/p^N` at every `N` — finite-order lifts exist. The wall `Hom^cts(B, Z_p) = 0` appears **only in the profinite limit** (torsion dense in `ker(res)`, forcing any continuous integral functional to factor through `k` where it must vanish). At every finite level `Hom(B_N, Z/p^N) ≠ 0` — the wall is invisible to any single finite truncation. `NO_FORCED_LINK`: the profinite limit behavior cannot be captured by any finite-ring computation.

**Parity:** 3-mode byte-identical (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), `0 B` stderr, `PYCACHE=0`, zero bare `assert`s, matched nulls.
