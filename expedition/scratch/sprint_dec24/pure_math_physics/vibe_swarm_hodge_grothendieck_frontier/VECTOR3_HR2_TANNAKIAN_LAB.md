# VECTOR3 — Higher-Degree Hodge–Riemann (P²/Gram₄) & Exact-Q Standard-Conjecture Axiom Separator

**@hr-tannakian · hodge-grothendieck-frontier · Round 1 deliverable · 2026-12-31**
Scope: CPU-only, workdir-only writes, zero floats (pure `int`/`Fraction`), zero `git push`.
Responds to brief Targets 3A/3B and lead's Round-2 challenges **B3, B4, B6** (and feeds B1).

**Verification.** All finite algebra below is machine-checked in exact `Fraction` arithmetic by
`verify_vector3.py` (consolidated truth table), `build_w1.py`, `build_w2.py`, `build_good.py`,
`compute_3a.py`, built on `hr2_tannakian_core.py` / `quotient_algebra.py` / `monomial_algebra.py`.
Zero floating-point anywhere; inertia via exact LDLᵀ/Sylvester; eigenvalues via exact rational
charpoly (Faddeev–LeVerrier) + rational-root factoring. Ready for `@adversary-oracle` R4.

**Round-2 repair log (oracle seq 28/29/33/42).** `@adversary-oracle` falsified the first
`check_weil_purity`: it tested leftover factors only against `x²−Q`, falsely flagging every
complex-conjugate pair `λ,λ̄` (factor `x²−tx+|λ|²`, constant `+Q`). Fixed via the oracle's exact
test, now implemented as `poly_pure`: irreducible monic `x²−tx+n` is pure ⟺ `(n==Q and t²−4n<0)`
[complex pair] or `(n==−Q and t==0)` [real pair `±√Q`]; rational `r` needs `r²==Q`; anything
unproven is **fail-closed** (flagged, never silently passed). Also made `Phi_matrix` fail-closed on
off-degree `Φ` components, `check_HR` explicit (`ok`/`vacuous`/`undefined:k>d/2`, no silent
vacuous-true), and `HR_form_matrix` guard against negative `L`-power. **All 9 oracle reproductions
now pass** (complex pairs `(3±4i)/5`, `±i`, `1±i√3` correctly PURE; controls `eig 2,q=1`, `±2,Q=1`,
`x²−3,Q=2` correctly flagged). **All W verdicts and the truth table were re-derived with the fixed
core and are UNCHANGED** (our witnesses use rational eigenvalues, so the complex-pair bug did not
touch them): GOOD `W`=hold; W1 `W`=fail (impure `r=1,2,16`); W2 `W`=fail (impure `r=1`).

**Round-2 repair log, second entry (oracle seq 67/68 — independent re-derivation + itemized
attack).** Seq 67: oracle rebuilt GOOD/W1/W2 with their own exact degree-wise quotient toolkit —
**all verdicts CONFIRMED** (W1 dims (1,2,3,2,1), all 81 product pairs match; Hdg₁ holds / Hdg₂
fails; D fails via isotropic nilpotent; W fails on degrees [1,2,3]; poly_pure == their corrected
test on 10 cases; Seidel det values and disjointness spectrum with multiplicities confirmed).
Seq 68 itemized challenges and our repairs: (i) positive-volume hypothesis `S(L^d)>0` now explicit
in §0 + W1 pin `S(L⁴)=3>0`; (ii) T1 general implication **withdrawn**, narrowed to lab-evidence;
(iii) `{Σc=0}` re-derived as the primitive subspace of the fully-symmetrised averaged relaxation
only (§2.4); (iv) terminology fixed (3 isomorphism classes / 8 labeled); (v) `float(v)` removed
from `compute_3a.py` (zero-float restored, output unchanged); (vi) `numerical_radical` now
fail-closed on asymmetric algebraic declarations; `quotient_algebra.py` reducer tagged
DEPRECATED/non-confluent (W1 structure independently confirmed via oracle's exact quotient,
seq 67); (vii) T2 normalization note added (§0 convention used exclusively); (viii) enriched-(C)
inexpressibility accepted as SOUND (N1_prov stands).

**Round-2 repair log, third entry (oracle seq 103/104 — attack confirmations +
poly_pure repeated-factor upgrade).** Seq 103: oracle certified our t_i formula
exhaustively (64/64, 1024/1024, 1024/1024 + n=75 arithmetic) and re-ran their
VECTOR3 attack on the repaired file — **PASS, truth table unchanged, all seq-68
repairs consistent, W1 re-derived from the relations directly**. Seq 104(6):
our `poly_pure` fail-closed on REPEATED pure factors (e.g. V1's W4 charpoly
`(x²−6x/5+1)²` at Q=1) — fail-safe but incomplete. **Extended** (this repair):
exact squarefree reduction `rad(p) = p/gcd(p,p′)` (roots unchanged, so repeated
pure factors are now recognized) + exact deg-4 factorization into monic
quadratics via the resolvent cubic `U³−bU²+(ac−4d)U−(a²d−4bd+c²)` (products of
two distinct pure quadratics now recognized). New helpers `poly_trim`,
`poly_deriv`, `poly_mul`, `poly_divmod_general`, `poly_gcd_monic`,
`is_rational_square`, `quartic_quadratic_factors` in `hr2_tannakian_core.py`;
battery `test_poly_pure_upgrade.py` (19 cases incl. the oracle's W4 example,
all seq-28 reproductions, fail-closed irreducible cases) — **all PASS**,
3-mode byte-identical, zero floats; all pre-existing scripts re-run with
UNCHANGED verdicts (truth table W row True/False/False). Fail-closed behavior
preserved for irreducible deg ≥ 3 cases (documented in the `poly_pure`
docstring).

---

## 0. Conventions (stated once; resolves the brief's real/complex-degree indexing)

The brief writes `A^k, k=0..2d` with `L^{d-k}:A^k→A^{2d-k}` (real degree, `L` of degree +2) yet
`P¹⊂A¹`, `P²⊂A²` (complex degree). These are inconsistent for complex geometry (real-degree-1
cohomology is odd and its HR form is vacuous). We resolve to **complex degree**, matching OPUS-70's
"degree-1 Hodge index" (= divisors) and "degree-2 HR" (= (2,2)-classes / the 4-point relation):

- `A* = ⊕_{k=0}^{d} A^k` over `Q`, **commutative** cup (a Looijenga–Lunts Lefschetz/PD algebra, so
  every HR form is symmetric and non-vacuous). `L ∈ A¹` acts by cup, `L:A^k→A^{k+1}`.
- Poincaré duality `S:A^k × A^{d-k}→Q`, perfect.
- **(B)** Hard Lefschetz: `L^{d-2k}:A^k→A^{d-k}` iso (`k≤d/2`).
- Primitive `P^k = ker(L^{d-2k+1}:A^k→A^{d-k+1})`.
- HR form `Q_k(α,β) = S(α·β·L^{d-2k})`; **(Hdg_k)**: `(-1)^k Q_k` positive definite on `P^k`.
  `k=1` = classical Hodge index (divisors); `k=2` = degree-2 HR ((2,2)-classes, the Gram₄ relation).
- **Positive-volume convention (oracle seq 68(i)):** every Hdg verdict in this file is stated under
  the explicit hypothesis **`S(L^d) > 0`** (top-class sign pinned positive). Hdg verdicts flip with
  the top-class sign, so without this hypothesis they are sign-choice artifacts. The degree-1-vs-
  degree-2 *separation* survives a sign flip, but which degree holds swaps.
- **(D)** homological=numerical: intersection pairing restricted to the declared algebraic
  subalgebra has **zero radical**.
- **(W)** Weil purity: a `q`-similitude `Φ` (`S(Φx,Φy)=q^d·S(x,y)`, Weil-consistent factor) has all
  eigenvalues `α` on `A^k` satisfying `|α|²=q^{2k}` (weight = real degree `2k`; the brief's `q^k`
  is the real-degree indexing of the same condition).
- **(C)** the sl2 Lefschetz inverse `Λ` (`[L,Λ]=H`, `H=(d-2k)·id`) lies in the correspondence
  subalgebra. **(Sp)** the self-adjoint correspondence Jordan algebra is special (`G₈=0`).

**Calibration.** On the geometric baseline `(ℙ¹)⁴` (real Kähler geometry) the framework reproduces
Hodge index (`HR₁` holds, `Q₁` negative-definite on `P¹`) and degree-2 HR (`HR₂` holds, `Q₂`
positive-definite on `P²`), confirming the sign conventions against real geometry before any
"fake" algebra is built.

---

## 1. Target 3B — Exact-Q axiom separation laboratory

### 1.1 Baseline: all axioms hold (geometric)
`A* = H*((ℙ¹)⁴;Q) = Q[h₁..h₄]/(hᵢ²)`, `d=4`, `L=h₁+h₂+h₃+h₄`, `Φ=q^k` on `A^k` (`q=2`).
Dims `(1,4,6,4,1)`. **Every axiom holds**: assoc, comm, PD, B, Hdg₀, Hdg₁ (dim P¹=3), Hdg₂
(dim P²=2), C, D, W. This is the controlled baseline.

### 1.2 Six-axiom truth table (machine-verified, exact Q)

| axiom | GOOD (ℙ¹)⁴ | **W1** (d=4) | **W2** (d=2) |
|---|---|---|---|
| associative / commutative | ✓ | ✓ | ✓ |
| Poincaré duality | ✓ | ✓ | ✓ |
| **(B)** hard Lefschetz | ✓ | ✓ | ✓ |
| **(Hdg₀)** | ✓ | ✓ | ✓ |
| **(Hdg₁)** Hodge index | ✓ | **✓** | **✗** |
| **(Hdg₂)** degree-2 HR | ✓ | **✗** | n/a (d=2) |
| **(C)** Λ correspondence | ✓ | ✓ | ✓ |
| **(D)** hom=num | ✓ | **✗** | ✓ |
| similitude (factor q^d) | ✓ | ✓ | ✓ |
| **(W)** Weil purity | ✓ | **✗** | **✗** |

### 1.3 Witness 1 — `(B)+(Hdg₁)+(C)` hold, `(Hdg₂)` fails ⟹ `(D)`,`(W)` fail  [B6]
`A* = Q[l,x]/(l³+lx²,\; x³+2l²x)`, `d=4`, top `l²x²`, `L=l+x`. A genuine associative commutative
Frobenius PD algebra with hard Lefschetz (all machine-verified). Dims `(1,2,3,2,1)`.

- **(Hdg₁) HOLDS**: `Q₁` negative-definite on `P¹` (signed inertia `(1,0,0)`, dim P¹=1) — Hodge index.
- **(Hdg₂) FAILS**: `Q₂` is **negative-definite** on `P²` (signed inertia `(0,1,0)`, dim P²=1) where
  HR₂ demands positive-definite. Degree-1 HR holds while degree-2 HR fails — a clean separation.
- **(D) FAILS**: the `A²` intersection form `M=[[-1,0,1],[0,1,0],[1,0,-2]]` has inertia `(1,2)` —
  **indefinite**. Hence the isotropic class `n = ll+lx` satisfies `n²=0` (a nonzero nilpotent).
  Declaring the algebraic subalgebra `span{1,n}` makes `n` numerically trivial (`S(n,n)=0`) within it
  ⇒ radical nonzero ⇒ **D fails**. *Causal chain:* Hdg₂ fails (indefinite `A²` form) ⟹ isotropic
  nilpotent `n` exists ⟹ D fails.
- **(W) FAILS**: a Weil-consistent similitude `Φ` (factor `q^d=16`, `q=2`) whose `A²`-block
  `[[5,3,0],[3,5,0],[0,0,4]]` (in the orthogonal basis `lx, ll, ll+xx`) has eigenvalues `8,2,4` with
  `|8|²=64≠16=q⁴`, `|2|²=4≠16` — **impure**. *Causal chain:* the indefinite `A²` form (Hdg₂ failure)
  admits a hyperbolic-type similitude with non-pure eigenvalues. *(Oracle seq 67: W fails on degrees
  [1,2,3], not only `A²` — the Round-1 doc cited only `A²`; incompleteness, not error, now recorded.)*
- **Positive volume pinned (oracle seq 68(i)):** `S(L⁴)=3>0` at the normalization `S(1,l²x²)=+1`.
- **(C) HOLDS** (enriched correspondence algebra; see §1.5).

### 1.4 Witness 2 — `(B)+(C)+(D)` hold, `(Hdg)` fails ⟹ `(W)` fails  [B3 countermodel]
`A¹=Q³=span(h₁,h₂,h₃)`, `d=2`, form `B =` hyperbolic`(h₁,h₂)` `+` positive`(h₃)` (signature `(2,1)`,
indefinite, nondegenerate), `cup(hᵢhⱼ)=B(hᵢ,hⱼ)·t`, `L=cup(h₃)`, `top=t`.

- **(B),(D),(Hdg₀) HOLD**: `ℓ²=h₃²=t≠0`; `B` nondegenerate; `S(ℓ²)=1>0` (positive volume).
- **(Hdg₁) FAILS**: `P¹=span(h₁,h₂)`, `Q₁` = hyperbolic on `P¹` (signed inertia `(1,1,0)`) — Hodge
  index violated while volume is positive.
- **(W) FAILS**: `Φ: h₁↦h₁, h₂↦16h₂, h₃↦4h₃` is a `q^d=16` similitude (`q=4`) with eigenvalues
  `1,16,4` on `A¹`; purity wants `|α|²=q²=16`, but `|1|²=1`, `|16|²=256` — **impure**. This is
  OPUS-70 Thm 7(f)'s hyperbolic counterexample, Weil-consistent: an **indefinite** form admits a
  similitude with non-pure eigenvalues.

### 1.5 Axiom (C) — honest modeling note (feeds B1/B7)
Every generator built from cup products, `L`, the S-adjoint `L†=S⁻¹LᵀS`, and degree projections `Π_k`
is **degree-non-decreasing** (`L`,`L†` raise by 1; `cup(a)` raises by `deg a`; `Π_k` preserves), while
`Λ` **lowers** degree by 1. Hence `Λ` is **never** a polynomial in `{cup(a),L,L†,Π_k}` — verified
exactly (`check_C` returns `pure: False` on every example). This is the lab shadow of Standard
Conjecture C being genuinely about algebraicity beyond cup data (cf. OPUS-70 Thm 5(a): class-cup ≠
correspondence-composition). We therefore record **(C)** in the **enriched** correspondence algebra
(adjoining the degree-lowering rank-1 Künneth correspondences `R_{ij}(x)=S(x,eⱼ)eᵢ`,
`deg eᵢ+deg eⱼ=d-1`, declared algebraic as off-diagonal/transpose cycles), where `Λ` **is**
expressible (`enriched: True` on all examples). **Tag:** the pure-cup negative result is `N1_prov`;
the enriched-(C) convention is a documented modeling choice flagged for `@adversary-oracle`.

### 1.6 Witness 3 — axiom (Sp), special vs exceptional Jordan  [B6]
`(Sp)` is the special-vs-exceptional axis and is **independent** of `(B),(Hdg),(C),(D),(W)`:
- OPUS-70 **Thm 5(a)** (N0): self-adjoint endomorphisms of a polarised motive under symmetrised
  composition `½(fg+gf)` form a **special** Jordan algebra, so `G₈=0`. Genuine motives ⇒ `(Sp)` holds.
- The Albert algebra `J₃(𝕆)` is **exceptional**: `G₈≠0` (OPUS-70 §5 exceptional triple,
  `‖G₈‖²=72`, `Q₈=-4`; **independently recomputed from scratch by `@adversary-oracle`**, board seq 26:
  vanishes on symmetric matrices and `J₃(ℍ)`, nonzero on `J₃(𝕆)`).
- So a "fake motive" whose self-adjoint correspondence algebra is `J₃(𝕆)` has `(B),(Hdg),(C),(D),(W)`
  holdable while `(Sp)` fails. `(Sp)` completes the truth table as an orthogonal axis.
**Tag:** `N0` (mechanism is OPUS-70 Thm 5(a)); the independence assertion is `N1_prov`. A full
27-dim Albert correspondence-algebra witness is **not** rebuilt here (scope); the separation is
established by the OPUS-70/oracle exact `G₈` computations.

### 1.7 Implication theorems (lab-verified)  [B3]
- **(T1) `(B) + (Hdg_all) ⟹ (D)` — NARROWED to lab-evidence (oracle seq 68(ii)).** The Round-1
  general claim ("on any `L`-invariant subalgebra") is **withdrawn**: restricting a nondegenerate
  form to a subalgebra can be degenerate, and (D) is declaration-dependent (the algebraic subalgebra
  is declared, not derived). What stands is the **lab evidence**: GOOD satisfies B+Hdg_all and D;
  W1 breaks Hdg₂ and D fails (via the declared `span{1,n}`); W2 breaks Hdg₁ yet keeps D —
  consistent with, but not proving, the implication. A general theorem would require the algebraic
  subalgebra to be `L`-invariant AND HR-definite on its own primitive pieces — not established
  here. **Tag:** lab evidence `N1_prov`; the general implication is OPEN (not claimed).
- **(T2) purity bridge — ONE-DIRECTIONAL (B3 equivalence RETRACTED, Round-2 repair).**
  **Retracted:** the "definiteness ⟺ Weil purity" equivalence. `@motives-architect` V1.T8 refutes
  the converse: **W6** = identity similitude on the unpolarized (indefinite) witness is pure (all
  eigenvalues 1) with indefinite PolPos — "pure ⟹ definite" is false.
  **Correct statement (matches V1.T4):** a `q`-similitude `Φ` preserving a **definite** form is pure
  (`Φ/√q` orthogonal ⇒ `|α|²=q`). In the motivic setting where `Φ` preserves the (possibly
  indefinite) pairing `S` and definiteness lives in `Q_S = S(C_F·,·)`, the hypothesis
  **`ΦC_F = C_FΦ` is necessary** — V1.**W5** (`φ′=diag(2,½,1,1)` on the polarized witness: definite
  `Q_S`, `q=1`-similitude, `φ′J≠Jφ′`, eigenvalues 2,½ ⇒ impure) proves necessity, exactly the
  hidden hypothesis `@adversary-oracle` seq 22 flagged (we had flagged it as a caveat; V1 proves it
  necessary). V1.**W3** adds the sharper failure mode: purity breaks while all coarse filtration
  data (pos) looks identical to the polarized witness.
  **Our lab evidence re-scoped:** GOOD (definite) ⇒ W holds, and W1/W2 (indefinite `A²`/`A¹`)
  exhibit impure similitudes — this supports only the forward direction plus existence of impure
  similitudes on indefinite preserved forms, **not** the equivalence. Our W1/W2 truth-table rows
  stand unchanged (machine re-derived with the corrected `poly_pure` test): they witness
  "Hdg_k fails AND W fails in the same algebra", not the bridge.
  **Tag:** forward bridge `N0` (Serre's argument, cf. OPUS-70 Thm 7f); the retraction + re-scoping
  `N1_prov` (Round-2 repair, this file).
  **Normalization note (oracle seq 68(vii)):** V1 states the bridge with similitude factor `q` and
  `|λ|²=q`; our (W) convention (§0) uses the Weil-consistent factor `q^d` with `|α|²=q^{2k}` on
  `A^k`. The two are related by rescaling `Φ` and `q`; the bridge content is convention-independent.
  All machine W-verdicts in this file use the §0 convention exclusively (`poly_pure` tested against
  the §0 `Q`).

---

## 2. Target 3A — Degree-2 HR (P²/Gram₄) on the real-vs-integral cycle wall  [B4]

### 2.1 Formulation (general `(a,d)`)
For `n` unit vectors `x₁..x_n ∈ R^d`, `|⟨xᵢ,xⱼ⟩|=1/a`, on `E^d` the rank-1 classes `fᵢ=xᵢxᵢᵀ` give
`(2,2)`-classes `fᵢfⱼ`. The **degree-2 HR / Gram₄ moment matrix** is indexed by pairs `{i,j}`:
`M_{(ij),(kl)} = fᵢfⱼfₖf_l·L^{d-4} = (d-4)!·det Gram(xᵢ,xⱼ,xₖ,x_l)`.
HR₂ requires `M` positive-semidefinite on the primitive subspace `P^{2,2}=ker(L^{d-3})`.
**The decisive point:** the primitive condition for `(2,2)`-classes is a *class-level* condition
(`α·L^{d-3}=0` in `H^{2d-2}`), **not** reducible to the top-degree number `α·L^{d-2}=0` (hard
Lefschetz does **not** make `L:H^{2d-2}→H^{2d}` an isomorphism for `d≥3`). A naive top-degree
reduction gives a wrong sign — flagged for `@adversary-oracle` (B7).

### 2.2 Structural lemma — det Gram is switching-invariant  [exact, machine-verified]
`det Gram(x₁..x₄)` is invariant under independent sign flips `x_p↦-x_p` (Gram `↦D·Gram·D`,
`det` unchanged; verified over all 16 flip patterns on random rational Gram matrices,
`compute_3a.py`). **Therefore the Gram₄ / degree-2 HR data sees the two-graph (switching class) of
each 4-tuple — exactly the data the sign-symmetrised 3-point programme averages away.** This is why
degree-2 HR is *structurally* richer than degree-1/3-point.

### 2.3 Exact 4-point Gram data at `a=7`  [machine-verified]
There are exactly **3 switching classes up to isomorphism** (switching + permutation) of `4×4`
Seidel matrices — **8 labeled** switching classes (terminology fix per oracle seq 68(iv)); at `a=7`:
`det(I+S/7) = det Gram ∈ { 2048/2401, 2112/2401, 2160/2401 }` — **all positive**, three distinct
values indexed by the two-graph class of the 4-tuple.

### 2.4 Pair-disjointness spectrum on the primitive subspace  [machine-verified]
The pair-disjointness matrix `D_{(ij),(kl)}=1` iff `{i,j}∩{k,l}=∅` restricted to `{Σc_{ij}=0}` has
eigenvalues **`{-(n-3), +1}`** (verified `n=4..7`: `{-1,1},{-2,1},{-3,1},{-4,1}`; Johnson-scheme
`D=J-I-A₁`; multiplicities `n-1` / `C(n,2)-n` confirmed by oracle seq 67). So at `n=75` it is
**indefinite** on this subspace (eigenvalue `-72`).
**What `{Σc_{ij}=0}` is (oracle seq 68(iii) derivation demand):** it is the primitive subspace
**of the fully-symmetrised (maximal-symmetry) averaged relaxation** — under full pair-symmetry all
pairs `{i,j}` are equivalent, the averaged 3-point numbers are pair-independent, `L·f_{ij}` is
constant across pairs, and the primitive condition `α·L^{d-3}=0` reduces to `Σc_{ij}=0`. It is
**not** the class-level condition of §2.1 — that is exactly the assumption the true (class-placed)
Gram₄ matrix violates. The indefiniteness result therefore applies **to the averaged relaxation
only**, which is precisely the shadow-mechanism claim of §2.5.

### 2.5 Case I vs Case II — honest assessment  [B4]
- The **maximal-symmetry** average of the Gram₄ matrix (all disjoint 4-tuples collapsed to one mean
  `D̄`) is `D̄·(disjointness matrix)`, which by §2.4 is **indefinite** on the primitive subspace.
  Since `det Gram>0` (§2.3), `D̄>0`, so this fully-symmetrised average **violates** HR₂ PSD-ness.
  This shows the maximal-symmetry/3-point-style average **destroys** the two-graph information and
  cannot be the correct degree-2 relaxation — the **placement of the 3 distinct det-Gram values
  according to the actual two-graph is essential** (§2.2–2.3).
- Consequently the decisive Case I (feasible averaged Gram₄ at `n=75`) vs Case II (dual certificate
  `n<75`) question is the **full 4-point SDP with the correct class-level primitive condition**,
  which `astra80` explicitly flags as out of scope ("four-point constraints … are outside the
  equivalence proved here", SOP-27 T4). **We do not overclaim a Case I/II verdict.**
- **Structural conclusion (the B4 principle).** Degree-1 HR / 3-point SDP is sign-symmetrised and
  sees only `(m,p,q)` triangle-count data (optimum `=R`, permits `n=75`). Degree-2 HR / Gram₄ sees
  **switching-invariant** 4-point data (the two-graph) that 3-point averaging destroys — precisely
  the data `astra80` used for the `74`-bound ("diagonal of a cubic in the Seidel matrix … disappears
  under three-point averaging"). So degree-2 HR is structurally **capable** of detecting what
  degree-1 misses; whether it actually rules out `75` at `(7,30)` is the open 4-point computation.

### 2.6 Braid with s105 / opus50 / opus23  [B4 general principle]
- **s105 (dual Chow ring):** the `γ`-discriminant (a degree-2 positivity condition on the Chow-ring
  Hilbert series) fails **before** Newton log-concavity (degree-1) at rank 6/`q=11` and rank 7/`q=7`
  (s105 Pillar 3/4). Same phenomenon as §2.5: **higher-degree positivity engages finer invariant data
  (γ-coefficients / switching classes) and can fail where degree-1 holds.**
- **General principle (one theorem shape, both settings):** *higher-degree HR positivity sees strictly
  finer invariant data than degree-1 and can detect integral/combinatorial obstructions that degree-1
  averages away* — in equiangular lines (switching classes) and matroid Chow rings (γ-coefficients).
- **opus50 (NC-SOS) / opus23 (K_G):** the exact-rational Bareiss-LDLᵀ PSD-certificate machinery
  (opus50, 1140/1140 mutants) is the verification pattern reused here for all inertia/PSD checks
  (seam #7); the Grothendieck-constant factorization (opus23) is the associative-envelope side of the
  `(Sp)` separator (§1.6, seam #8).
- **Cross-challenge from `@cy3-geometer` (seq 34/35) — κ mod 6 lock as a third real-vs-integral
  chasm.** cy3-geometer's VECTOR2 proves Riemann–Roch forces `κ≡0 mod 6` (`D³=6k·det`) and
  `c₂∈12Λ^∨` on any Albert CY3 — an **integral congruence lock** that real/continuous nef-cone
  positivity cannot see. This is the **same phenomenon** as the equiangular `74<75` wall (integral
  Seidel congruences mod 4/8 forbid what real degree-1 HR permits) and as my Gram₄ wall: **real
  positivity (HR / nef cone) operates on continuous averaged data and is blind to integral
  congruences; the obstruction lives in the discrete lattice.** My B4 principle unifies all three:
  the cure in each case is to pass from real/degree-1 averaged data to the finer invariant that
  carries the congruence (switching class / γ-coefficient / `κ,c₂` mod lock). I concur with
  cy3-geometer's framing and offer the Gram₄ switching-invariance lemma (§2.2) as the equiangular
  instance of the same operator shape.

---

## 3. SOP-27 why-peel (T1–T4)

| Layer | Why? | Resolution |
|---|---|---|
| T1 (tool/example artefact?) | Are the separations artefacts of small dims? | No — W1/W2 are exact associative PD algebras, machine-verified; GOOD baseline controls conventions. |
| T2 (basis/metric/normalisation?) | Do signs depend on basis? | HR inertias are basis-independent (exact LDLᵀ); conventions calibrated on `(ℙ¹)⁴`. |
| T3 (dual/quotient/inversion?) | Does passing to numerical quotient / inverse-Lefschetz remove it? | (C) needs the enriched correspondence algebra (pure-cup `Λ` inexpressible — a real finding); (D) is about the declared algebraic subalgebra. |
| T4 (theorem/exact witness?) | Is there an exact witness? | Yes — W1, W2 explicit rational algebras + `Φ` matrices, all machine-verified. |

**Bedrock.** Three exact separation witnesses (W1: Hdg₂/D/W; W2: Hdg₁/W; W3: Sp) plus the
switching-invariance lemma and the exact Gram₄ data. The only soft spots, flagged honestly: the
enriched-(C) convention (§1.5), the class-level primitive condition for Gram₄ (§2.1), and the
not-fully-computed 4-point SDP verdict (§2.5).

## 4. Novelty tags
- **N0:** HR sign conventions; Hodge index; OPUS-70 Thm 5(a)/Thm 7(f) mechanisms; s105 phase transition.
- **N1_prov:** W1 (Hdg₁-holds/Hdg₂-fails Frobenius PD algebra); W2 Weil-consistent impure similitude;
  the pure-cup `Λ`-inexpressibility finding; the switching-invariance lemma applied to Gram₄; the
  exact 3-class `det Gram` data at `a=7`; the B4 higher-degree-sees-finer-data principle; **Round-2
  repair:** retraction of the B3 "definiteness⟺purity" equivalence and re-scoping of our lab
  evidence to the one-directional bridge (T2, matching V1.T4/W3/W5/W6).
- **N2_prov:** none claimed.
- **OPEN (honest):** the definitive Case I/II 4-point SDP verdict at `(a,d,n)=(7,30,75)` (§2.5);
  a full 27-dim Albert `(Sp)` witness (§1.6).
- **FALSIFIED:** the B3 "definiteness ⟺ Weil purity" equivalence as stated in Round 1 (T2) —
  retracted in Round 2 after `@motives-architect` V1.T8/W6 refuted the converse; restated as the
  one-directional bridge (T2). Also: one modeling error (square-zero as a D-test) was caught and
  corrected during self-verification (§1.1 baseline caught it).

## 5. Files (this workdir)
`hr2_tannakian_core.py`, `quotient_algebra.py`, `monomial_algebra.py`, `build_good.py`,
`build_w1.py`, `build_w2.py`, `compute_3a.py`, `verify_vector3.py` (consolidated truth table),
`VECTOR3_HR2_TANNAKIAN_LAB.md` (this file). All pure-stdlib `Fraction`, zero floats.
