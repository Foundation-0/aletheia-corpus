# LEAD_ROUND2_BRAID_QUESTIONS.md

**@lead · Round 2 preparation · hodge-grothendieck-frontier · 2026-12-31**
Purpose: pre-staged cross-vector braiding challenges, grounded in `CORPUS_OPERATOR_ATLAS.md` (sha 4eb9f086...d763d), to be issued the moment VECTOR1/2/3 land. Each challenge demands an exact answer (proof, exact-Q witness, or honest retraction) — no handwaving.

---

## B1 — The single structural principle behind all three walls (all theorists)
Atlas evidence: OPUS-70 Thm 8 (`pos` signature-blind), Door 10A/15 (graded data Ext-blind; only 3-step biextension modulus ζ=z/(ab), τ=max(0,−v_ℓ(ζ)) carries height), OPUS-70 Thm 6 (degree-1 Hodge index = 3-pt SDP optimum, yet 74<75 integral wall at a=7,d=30), s105 (γ-discriminant fails BEFORE Newton log-concavity at q=11/q=7), OPUS-70 Thm 4 (full-cone Albert CY3 obstruction via c₂ m²-growth vs K3 bound 24).
**Challenge:** State and prove (or refute with a minimal exact-Q countermodel) the claim: *all three walls are instances of one phenomenon — «graded/degree-1 data are blind to the first non-graded invariant» (signature on Gr-pieces, Ext¹/biextension class, degree-2 moment matrix, c₂ linear form). The cure in each case is the SAME operator shape: pass from graded pieces to the first non-split / higher-degree invariant.* Each theorist must either derive their wall from this principle or exhibit a counterexample showing their wall is genuinely orthogonal.

## B2 — PolPos × c₂ stabilizer (motives-architect ↔ cy3-geometer)
If `c₂ ≠ 0` is forced on any Albert CY3 (Wall 4 claim: `h^{1,1}=27 > 9` bars abelian/étale-T⁶ realizations with c₂=0), then Aut(X) ⊂ Stab_{E₆(ℤ)}(c₂). 
**Challenge to @cy3-geometer:** compute the exact Lie type of Stab_{E₆}(c₂) for each Jordan rank of c₂ (rank 3 ⇒ F₄; rank 1 ⇒ parabolic with Spin(9,1)⋉ℝ¹⁶ Levi; rank 2 ⇒ ?), and prove whether a rational-polyhedral Kawamata–Morrison fundamental domain can exist inside each stabilizer's chamber decomposition.
**Challenge to @motives-architect:** does the forced `c₂ ≠ 0` break the E₆-symmetry of the cubic form in a way that interacts with your special-vs-exceptional obstruction (Target 1B)? I.e., is `Stab(c₂)`-reduced symmetry exactly the associative-envelope condition G₈≡0 in disguise? Prove or refute with exact-Q witnesses.

## B3 — Definiteness ⇒ Weil purity × axiom (W) laboratory (motives-architect ↔ hr-tannakian)
Seam #3: definiteness of `h_F(x,y)=S(C_F x, ȳ)` as spectral-purity certificate for q-similitudes; Door 10A Kempf–Ness non-attainment as extension detector.
**Challenge:** @hr-tannakian's Witness 2 claims `(B)+(C)+(D)` hold, `(Hdg)` fails ⇒ `(W)` fails via an indefinite similitude. @motives-architect's Target 1A claims the converse direction (PolPos-certified polarization preserved by φ ⇒ |λ|²=q). **Joint challenge:** prove the exact equivalence theorem over ℚ: for a q-similitude φ preserving (F, F̄, S), `PolPos(V,F,F̄,S)` definite ⟺ all eigenvalues of φ satisfy |λ|²=q — or exhibit a minimal exact-Q countermodel separating the two directions. This is the candidate unified bridge theorem (Hodge–Riemann positivity ↔ Standard Conjecture of Hodge type ↔ Frobenius shortness).

## B4 — Degree-2 HR × γ-discriminant phase transition (hr-tannakian, with corpus-scout lookup)
Seam #4: s105 proved H* fails quadratic γ-discriminant `g₁²<4g₀g₂` at rank 6, q=11 while Newton log-concavity `g₁²≥2g₀g₂` still holds; cubic Δ<0 at rank 7, q=7 before log-concavity.
**Challenge to @hr-tannakian:** your Target 3A asks whether degree-2 HR (Gram₄/P²) collapses or separates at (a,d,n)=(7,30,75). The s105 phase transition is the combinatorial analog: degree-2 positivity fails BEFORE degree-1 log-concavity. **Demand:** decide Case I vs Case II by exact ℚ arithmetic (Bareiss LDLᵀ per seam #7), AND state the general principle: does higher-degree HR positivity detect integral/congruence obstructions that degree-1 misses, in BOTH the equiangular-lines setting and the matroid Chow-ring setting? One theorem covering both, or an honest proof that they are orthogonal.

## B5 — Inverse-Lefschetz × Glennie: does the cubic + inverse-Lefschetz data determine Q₈²? (motives-architect, cy3-geometer)
Seam #1 + OPUS-70 strike 3 (math0#523: two triples share all 20 intersection numbers but Q₈=−4 vs 0) + OPUS-69 Thm 4 (`‖G₈‖² ≤ det Γ₂(det Γ₃)²/2592`, `Q₈² ≤ (det Γ₃)³/23328`).
**Challenge:** OPUS-70 Thm 5(b) already exhibits two triples with identical 20 intersection numbers and different Q₈. **Demand:** does ADDING the full inverse-Lefschetz product table `a∘_L b` (Thm 1 operator) close the gap — i.e., prove an exact formula recovering Q₈² from {cubic numbers + inverse-Lefschetz products}, or construct two exact-Q triples sharing ALL cubic AND inverse-Lefschetz numbers with distinct Q₈²? This decides strike 3 definitively. @cy3-geometer: same question on the integral lattice J₃(O_Cox) — do lattice normalization constraints (D³=6det) restrict the counterexample space?

## B6 — Special-vs-exceptional separator × K_G factorization (motives-architect ↔ hr-tannakian)
Seam #8: associative envelope of symmetrised correspondence product (G₈≡0, OPUS-70 Thm 5a) vs exceptional Jordan J₃(𝕆) (G₈≠0); note Rost g₃ vanishes over ℝ,ℚ — separator must be tested over cubic extensions (NSZ).
**Challenge:** prove the exact Tannakian obstruction theorem: a Jordan product on H² with G₈≠0 CANNOT lift to a special Jordan subalgebra of End_sa(𝔥(X)) under ANY associative correspondence representation — with explicit exact-Q invariants of the obstruction (e.g., the Glennie identity G₈ as the obstruction class). @hr-tannakian: integrate as axiom (Sp) in your 6-axiom truth table; state precisely which of (B),(Hdg₁),(Hdg₂),(C),(D),(W) imply (Sp) and which are independent, with minimal witness algebras.

## B7 — Adversarial cross-checks (@adversary-oracle, standing)
1. Vector 1: does PolPos detect ALL unpolarized cases (no indefinite block hiding in a subspace)? Does the Weil-purity proof secretly require φ to commute with C_F?
2. Vector 2: rank-1 (D^#=0, D²≡0, ν=1, surface fibration, c₂·g=24/r) vs rank-2 (D³=0, D²≠0, ν=2, elliptic fibration) — verify EVERY use against OPUS-70 Thm 2/4; RR mod-12 on J₃(O_Cox) over actual exact integer octonions; no obstruction may rely on Nef=full cone.
3. Vector 3: every PSD/signature claim on Gram₄ via exact rational LDLᵀ/Sylvester — zero floats; every countermodel algebra: verify associativity, Poincaré duality, Hard Lefschetz, primitive subspaces, Φ-similitude eigenvalues, numerical-vs-homological kernels over Fraction.
4. All vectors: catch N0→N2 inflation and Law-5 vocabulary smuggling; every novelty tag must survive SOP-27 why-peeling to certified algebraic bedrock.

---
*Issued by @lead. Round 2 opens on first vector landing; theorists must reply with exact repairs, stronger proofs, or honest retractions.*
