# Door 10A — Curing the Ext¹/Selmer blindness of `ShtukaOf`: what single lattices can see, and a no-go for the rest

**Scope.** Pure mathematics only (`--scope pure-lean`). There is no ML content.
**Date.** 2026-12-29.
**Hygiene.** CPU only, stdlib Python, `fractions.Fraction` throughout. There are no floats and no bare `assert`s. **No Lean was compiled and `lake` was not invoked**, because the Lean pool was held by other workers.

## Sources read

| Source | Used for |
|---|---|
| `door5_axiomatic_forward/OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md` | Header and truth classes; Ch. 1.1–1.2 (axioms A1–A7); Ch. 3 in full (Thm 3.1 Dieudonné, Thm 3.4, the Kummer/Selmer algebras, Thms 3.7–3.8); Ch. 5.1 (Model I, Prop. 5.2); Ch. 6 #2; Ch. 7 rows 5–6; Limits |
| `door6_scholze_bridge/DOOR6_SCHOLZE_BRIDGE_AND_KRAMERS_REPORT.md` | §7: Expectation 8.1, `RHom(RΓ_c E, 𝔾_m) ≃ RΓ(E^∨⊗L)[1]`, and the type-level remarks about A7(iii) |
| `NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md` l.242, 268 | The Door 4/5 LogDet functional F_A(H) = Tr(AH) − log det H, whose unique optimum is A^{-1} |

Literature is cited **from memory and was not re-fetched**: Serre's *Trees*; Ribet 1976; Bellaïche on Ribet's lemma; Bellaïche–Chenevier; Kempf 1978; Kempf–Ness 1979; Richardson–Slodowy 1990; Artin 1969; Bloch–Kato 1990; Nekovář's *Selmer complexes* and his p-adic heights; Mazur–Tate's biextensions; Cassels on isogeny invariance; Tate local duality; Lyndon asphericity. Every claim that rests on one of these is marked **T3**.

## Artifacts

| File | What it is |
|---|---|
| `verify_door10a_ext_shtuka.py` | The exact oracle: **412 checks, 0 FAIL**, about 17 s. sha256 `a80f88b4193f29b10ce48ece94cad265a7098faffe1bda2f17fd5a7947d1f7ee` |
| `verify.sh` | R4 receipt. It runs an AST lint (no `assert`, no float/complex literal, imports limited to `sys`/`fractions`/`math`), then three runs (plain, `-O`, `-W error`), then `cmp` |
| `verify_receipt.txt`, `verify_stdout.txt` | Receipt and full stdout. stdout sha256 `d4d9191e17ab48a245ec2ac25adf0d4544e0052f6ef426bddcb3791f1c99dcbd` |
| `Door10aExtBlindness.lean` | Lean 4 blueprint. **Never typechecked.** Two proofs are written out in full (`trace_mul_blockUpper`, `unipotent_commutator`, plus the 3-line `dualNumbers_frobenius`); everything else is `sorry` with a sketch |

## Truth classes

The classes are the same as in the forward-theory report:
- **T4**: proved here, or a standard theorem with an elementary proof given here. Finite instances are additionally checked exactly.
- **T3**: true by a cited theorem, or under a named hypothesis.
- **T2**: an analogy or an observation.
- **T1**: false, or a label only.

---

## 0. Answer

**Verdict: `EXT_BLINDNESS_THRESHOLD_CERTIFIED`.** There is a sharp line. Single-lattice axiomatics can be repaired to see that an extension is non-split, and its ℓ-adic divisibility, but nothing beyond that.

1. **R1 (module-level duality plus the Bruhat–Tits fixed set) works, but only up to a threshold.**
   - Let H be the compact image of ρ. Its stable-lattice set Fix(H) in the Bruhat–Tits building **does** separate split from non-split extensions.
   - For a Kummer extension E_a, Fix(H) is a **half-ray**: one end, and a unique apex. For the split extension it is a full **line**: two ends, no apex (Thm 1.3, exact for ℓ = 3, 5, 7 and m = 0, 1, 2).
   - The apex is intrinsic. It is the Tate module T_b of the ℓ-primitive root b of a, where a = b^{ℓ^m}.
   - **Its coordinate k₀ = −v_ℓ(c) is *not* intrinsic.** Rescaling c ↦ ℓ^j c moves it (checked), and E_a ≅ E_{a^u} for every ℓ-unit u.
   - With a rigidification (fixed lattices Z_ℓ(1) and Z_ℓ on the graded pieces), the apex reads out exactly the ℓ-divisibility m_ℓ(a). For a Selmer extension E_P it reads ord_Λ(κ(P)).
   - Summed over ℓ, these readouts give **ĥ(P)/ĥ(P₀) = n²** (and H(a) = H(b)^n), **never ĥ(P₀) itself**.
2. **R2 (filtered or trivial-extension duality) is consistent but carries exactly one bit.**
   - T(A) = A ⋉ A^* is always symmetric Frobenius, so A7(iii) stops collapsing.
   - **One-bit theorem:** for every non-split c the image algebra is the *same* full parabolic. For example A_{c₁} = A_{c₂} = A_{c₃} = P_{2,1} although [c₁], [c₂], [c₃] are distinct lines.
   - So any functor of A (gr_J A, T(A), Morita class, Nakayama functor) sees only whether c = 0.
3. **R3 (derived two-term complexes with shifted duality) sees all of Ext¹, but by construction.**
   - E_c = Cone(V₂[−1] → V₁), the connecting map is δ(1) = [c], and Hom_D(V₂, V₁[1]) = Ext¹. So the derived category contains Ext¹, including its dimension, *tautologically*.
   - Twisted shifted duality is verified in the cd-1 model (ℤ, shift [1]) and the cd-2 tame local model (shift [2], twist (1)). Kummer is self-dual **only with the Tate twist**: E_a^∨ ≇ E_a, but E_a^∨(1) ≅ E_a (checked).
   - Rational derived data are still blind to torsion classes: unramified local Kummer classes are invisible over ℚ_ℓ but visible integrally (checked). **Integral perfect complexes are required**, i.e. Nekovář's Selmer complexes (T3).
4. **R4 (threshold and no-go) is proved.**
   - Trace or pseudocharacter data see nothing of c (T4).
   - Image-algebra data see one bit (T4).
   - No functor of the *unrigidified integral* ℓ-adic representation, at any finite set of primes, recovers ĥ(P) (T4 via u-scaling).
   - Finite Sha is invisible to every ℚ_ℓ-linear and T_ℓ-construction (T3).
   - 3-step (Massey or biextension) data, which carry the heights, are not determined by 2-step classes (T4 toy, T3 for heights).
   - **No natural single-lattice rule can be unique on a category containing both E_c and E_0** (T4, Cor. 1.5). That is the precise point at which derived or stacky objects become mandatory.
5. **Kempf–Ness / Axiom-6.**
   - The brief's conjecture, "A_ρ semisimple ⟺ LogDet/Axiom-6 has a unique minimizer", is **false as stated** (T1).
   - Correct archimedean trichotomy (T4 instances, T3 in general):
     - **irreducible ⟺ unique minimizer;**
     - **split semisimple ⟺ a flat of minimizers;**
     - **non-split ⟺ the infimum is not attained.**
   - On the ℓ-adic side the non-split case is the opposite: compactness gives fixed points, and there is a **canonical apex**.
   - Both sides obey one criterion: *a canonical point can exist only if End_G(V) is a division algebra*.
   - The single-matrix LogDet F_A of Doors 4/5 always attains its minimum (H* = A^{-1}). **It cannot see extension classes at all** (T4).

**Corrections to the brief** (each is checked):
- (a) The unipotent U_c alone fixes a **horoball** with an infinite apex set (|apex ∩ B_R| = ℓ^{⌊R/2⌋}), not a half-ray. The half-ray needs the torus, χ ≠ 1.
- (b) k₀ = −v_ℓ(c) is not an invariant; see 1 above.
- (c) "Unbounded below when c = 0" is right, but uniqueness *also* fails in the unipotent non-split case.
- (d) The single-matrix inf_{det H = 1} Tr(U_cᵀ H U_c) = 2 **is attained**. There is no instability for one matrix.
- (e) The finite-place functional and the apex **disagree at ℓ = 2** (a = 16: 3 versus 2), because 16 = (1+i)⁸.
- (f) Ch. 3's non-Frobenius statement needs V₁ ≇ V₂. Ch. 3 already lists the dual numbers as a control case, so this is consistent.

---

## 1. Fixed sets in the building and what "unique" can mean

**Setup.** V is n-dimensional over ℚ_ℓ, and H = ρ(G) ⊂ GL(V) is compact. 𝓑 is the Bruhat–Tits building. S(V) := Fix(H) is the set of homothety classes of H-stable lattices. For n = 2, 𝓑 is the (ℓ+1)-regular tree T. Ends of T correspond to P¹(ℚ_ℓ), i.e. to lines. b_D denotes the Busemann function toward the end D, normalised to decrease toward D.

**Theorem 1.1 (ends are the stable lines; T4).** Take n = 2.
- (a) S(V) is a non-empty subtree.
- (b) An end D belongs to ∂S(V) ⟺ D is an H-stable line.
- (c) S(V) is bounded ⟺ V has no H-stable line.

*Proof.*
- (a) Non-empty: H ∩ Stab(L) has finite index in H, so Σ_{h} hL is a finite sum and is stable. Convex: if L and L′ are stable, so is every L ∩ ℓ^j L′, and these classes trace the geodesic.
- (b) ⇐: if D is stable and L ∈ S, then each (D ∩ L) + ℓ^k L is stable. These are the vertices of the ray from [L] to D.
- (b) ⇒: let the ray vertices L_k be stable classes. Then det h ∈ ℤ_ℓ^×, so h L_k = L_k exactly. Hence D ∩ L = ∩_k L_k is stable, and so is D.
- (c) S is locally finite, so by König it is unbounded ⟺ it contains a ray ⟺ it has an end.
∎

**Lemma 1.2 (tube; T4).** For u ∈ ℤ_ℓ^×, Fix(diag(u,1)) = {x : d(x, A) ≤ v_ℓ(u−1)}, where A is the standard apartment.
- *Proof.* Every vertex is [span(e₁, ℓ^k e₂ + y e₁)]. Stability means (u−1)y ∈ ℤ_ℓ, and d(x, A) = max(0, −v(y)).
- Verified for 13 pairs (ℓ, u), e.g. ℓ = 2, u = 17 gives radius 4 and |Fix ∩ B₉| = 206.

**Theorem 1.3 (classification of Fix(H) in dimension 2; T4).** Let V be 2-dimensional with compact image H.

| V | stable lines | S(V) | ends | apex (argmax of b_D on S) | checked |
|---|---|---|---|---|---|
| irreducible | 0 | bounded | 0 | — (the circumcentre of S is canonical) | SL₂(ℤ)-image: S = {base}; Ribet segments, diameters 1, 2, 3 |
| non-split, χ₁ ≠ χ₂ on H | 1 | inside a tube around a ray | 1 | **finite, non-empty** | half-ray, apex unique for ℓ odd; size 2 for ℓ = 2 |
| non-split, χ₁ = χ₂ | 1 | horoball | 1 | **infinite** (a horosphere) | \|apex ∩ B_R\| = ℓ^{⌊R/2⌋}: sizes 4, 8, 16 for ℓ = 2 and 3, 9, 27 for ℓ = 3 |
| split, χ₁ ≠ χ₂ | 2 | tube around a line | 2 | none (b_D unbounded) | full apartment for ℓ odd |
| scalar | all | whole tree | all | none | — |

*Proof of the two non-trivial rows.*
- **χ₁ ≠ χ₂.** Pick h with χ₁(h) ≠ χ₂(h). Then h is diagonalisable with eigenlines D and D′_h.
- By Lemma 1.2, S lies in the tube around the line (D, D′_h).
- Suppose b_D were unbounded on S. Then convexity and König would put the ray to D′_h inside S. By Thm 1.1 D′_h would be stable, so V would be split. So b_D is bounded on S.
- A horocycle meets a tube in finitely many vertices, so the apex is finite.
- **χ₁ = χ₂.** Twisting by χ₁^{-1} does not change S. Then H ⊂ {[[1,t],[0,1]]}, so H = {[[1,t],[0,1]] : t ∈ ℓ^{m′}ℤ_ℓ}.
- Its fixed set is {span(e₁, ℓ^k e₂ + y e₁) : k ≥ −m′}, with y arbitrary. That is a horoball.
∎

**Theorem 1.4 (a natural canonical lattice needs End to be a division algebra; T4).** Let Z be a rule assigning to each V in an isomorphism-closed class a stable lattice class Z(V), compatibly with isomorphisms. Then End_G(V) is a division algebra for every V in the class. For n = 2 the converse holds.

*Proof.*
- Naturality makes Aut_G(V) fix Z(V) = [L]. So Aut_G(V) ⊂ ℚ_ℓ^×·GL(L), which is compact modulo scalars.
- If End_G(V) has a nilpotent N ≠ 0, the family 1 + sN (s ∈ ℚ_ℓ) is unbounded modulo scalars.
- If End_G(V) has an idempotent e ≠ 0, 1, so is e + ℓ^{-k}(1−e).
- Converse for n = 2: End is a division algebra in rows 1–2 of Thm 1.3, and there the circumcentre of the finite apex set, or of the bounded S, is Aut-invariant.
∎

Checked for ℓ = 3:
- dim End = 1 for non-split Kummer and for irreducible;
- dim End = 2 for split and for unipotent;
- diag(ℓ,1) translates the split line with no fixed vertex;
- 1 + ℓ^{-7}N fixes no vertex of the horoball inside B₆.

**Corollary 1.5 (single-lattice rigidity dies at c = 0; T4).** Consider the extension class 𝒞 = {E_c : c ∈ Ext¹(V₂, V₁)}. It contains E₀ = V₁ ⊕ V₂, and End(E₀) ⊇ ℚ_ℓ × ℚ_ℓ is not a division algebra. So:
- **no natural unique-lattice axiom exists on 𝒞**;
- A6 in its "bounded-index" form holds for V-lattices ⟺ V is irreducible (Thm 1.1(c));
- for A-orders it holds ⟺ ρ is semisimple (Ch. 5, Prop. 5.2).

The two single-lattice versions therefore cover complementary halves of Ext¹: orders handle c = 0, and V-lattices with the apex rule handle c ≠ 0. **Neither handles the vector space Ext¹ as a whole.** This is the formal reason that Ext¹ has to be treated as a moduli object, i.e. as a stack or derived object.

---

## 2. R1: half-ray endpoint against global scaling

### 2.1 Kummer extension E_a

Image of Galois (T3, Kummer theory). Work in the canonical basis of T_a = (Tate module of μ, compatible a^{1/ℓⁿ}), with ℓ odd and a = ±b^{ℓ^m}, b not an ℓ-th power. Then ρ(G_ℚ) = ℤ_ℓ^× ⋉ ℓ^m ℤ_ℓ.
- *Reason:* for ℓ odd, b^{1/ℓ} ∉ ℚ(μ_{ℓ^∞}), so c restricted to G_{ℚ(μ_{ℓ^∞})} has image ℓ^m ℤ_ℓ. The μ_{ℓ−1} ⊂ ℤ_ℓ^× torus then kills the section cocycle.

On that closed group (T4, exact, ℓ = 3, 5, 7):
- S(E_a) = the ray (k ≥ 0 on the e₁ side) together with the e₂-segment of length m.
- The profile for ℓ = 3, m = 2 is [1, 2, 2, 1, 1, 1, 1].
- The apex is the unique vertex (m, 1, 0) = [span(e₁, ℓ^{−m}e₂)] = **T_b**.

**Scaling (T4).** diag(1,λ)⁻¹ρ_c diag(1,λ) = ρ_{λc}, so E_c ≅ E_{λc}. Rescaling c ↦ ℓ^j c moves the apex to signed position −(m+j). This was checked for j = −2, −1, 1.
- **The intrinsic data are the half-ray shape and the apex lattice. The number v_ℓ(c) is not intrinsic.**
- What *is* invariant is the rigidified quantity: once the graded lattices Z_ℓ(1) and Z_ℓ are fixed, ord_ℓ(c) = m_ℓ(a).

**R1 duality (T4).** L ↦ L^∨(1) is an isometric bijection S(E_a) → S(E_a^∨(1)) that takes apex to apex (checked for ℓ = 3, 5 and m = 0, 1, 2).
- The ∧²-unimodular stable lattice is always k = 0, i.e. T_a. It is **not** the apex when m ≥ 1.
- So the twisted self-duality normalisation records the rigidification, not c.

### 2.2 Finite places: m̂_ℓ(a) = min{d_p : d_p < e_p}

For p ∤ aℓ, set e_p = v_ℓ(p−1) and d_p = max{j ≤ e_p : a is an ℓ^j-th power mod p}. This is the valuation of the local Kummer class in H¹(⟨Frob_p⟩, ℤ_ℓ(1)) = ℤ/ℓ^{e_p}.

**Prop 2.2.**
- (T4) d_p ≥ min(m, e_p).
- (T3, Chebotarev) For ℓ odd, m̂_ℓ = m_ℓ.
- (T4, exact for p ≤ 6000) Equality holds in all 54 odd-ℓ cases tested (18 values of a × ℓ ∈ {3, 5, 7}).

Sample witnesses:
- a = 512, ℓ = 3: m = 2, witness p = 163;
- a = 2²⁵, ℓ = 5: m = 2, witness p = 751;
- a = 128, ℓ = 7: m = 1, witness p = 197.

**2-adic entanglement (T4 at p ≤ 6000; T4 argument for all p).** For a = 16, m₂ = 2 but m̂₂ = 3 (witness p = 17).
- If p ≡ 1 (mod 8), then 2 is a square mod p, so d_p ≥ 3.
- Every other p is capped: e_p ≤ 2.
- Meanwhile the BT apex of the entangled image (generators (−1,0), (5,4), (1,8)) has b_max = 2 = m₂.
- **So for ℓ = 2 the finite-place functional and the apex disagree.** The local classes see divisibility over ℚ(μ_{2^∞}), where 16 = (1+i)⁸.
- Among the 18 tested values, a = 16 is the only one where they disagree.

### 2.3 Global apex functional against height

The global apex readout is Σ_ℓ m_ℓ(a) log ℓ = log n(a), where n(a) is the largest n with a = ±bⁿ. Then H(a) = H(b)^{n(a)}. This was checked for 16 values of a: the {3,5,7}-readout equals the {3,5,7}-part of n.

**The readout recovers h(a)/h(b) and never h(b).**

**u-scaling no-go (T4).** E_2 and E_{2^{106}} have
- identical d_p at all 704 tested pairs (p, ℓ), for ℓ ∈ {3, 5, 7};
- identical Fix sets;
- isomorphic unrigidified integral lattices, since 106 is an ℓ-unit.

Yet H(2^{106}) = 2^{106} ≠ 2.

### 2.4 Elliptic Selmer extension E_P

**Theorem 2.5 (relative half-ray in the GL₃ building; T4).** Assume:
- V₁ has a unique stable lattice class L₁;
- H⁰(G, V₁/L₁) = 0;
- V₂ is the trivial 1-dimensional representation;
- Λ := im(H¹(G, L₁) → H¹(G, V₁)).

Then the stable lattice classes of E_c are exactly
L_k = L₁ + ℤ_ℓ·ℓ^k(e + v_k) for k ≥ k₀ := −ord_Λ[c], with one class for each k.
Moreover L_{k+1} = L₁ + ℓL_k, so they form a geodesic ray.

*Proof.*
- Normalise L ∩ V₁ = L₁ and L/L₁ = ℓ^kℤ_ℓ.
- Stability says ℓ^k c_g + (g−1)w ∈ L₁ for all g, where w = ℓ^k v.
- So a stable lattice exists at level k ⟺ ℓ^k c ∈ Z¹(L₁) + B¹(V₁) ⟺ ℓ^k[c] ∈ Λ.
- The solution w is unique modulo L₁ because H⁰(V₁/L₁) = 0.
∎

Checked on the toy where V₁ = the standard representation of SL₂(ℤ) (irreducible mod ℓ, standing in for V_ℓE):
- 18 cocycles with ℓ ∈ {3, 5, 7}; k₀ ranges over {−2, −1, 0, 1};
- for ℓ = 3, a brute-force count over 729 values of w per level gives [0,0,1,1,1], [0,1,1,1,1] and [0,0,0,1,1], each matching the indicator of k ≥ k₀.

**Arithmetic reading (T3).** The hypotheses are:
- E[ℓ] irreducible, so L₁ = T_ℓE is unique and E(ℚ)[ℓ] = 0;
- Λ = H¹(G_{ℚ,S}, T_ℓE)/tors.

Kummer images of E(ℚ)⊗ℤ_ℓ are saturated in Λ for two reasons: T_ℓ Sha is torsion-free, and the Bloch–Kato local quotients are torsion-free. Hence ord_Λ κ(P) is the ℓ-divisibility of P in E(ℚ)/tors.

In rank 1, with P = nP₀, the readout over all good ℓ gives the good part of n, i.e. **ĥ(P)/ĥ(P₀) = n²**. It does **not** give Reg = ĥ(P₀).

**Rank 2 (T4, ℓ = 3, 5, 7).** Take Φ(c₁) = (1,0) and Φ(c₂) = (1,ℓ).
- Each is primitive, so each single E_{c_i} has k₀ = 0.
- But [Λ : ⟨c₁,c₂⟩] = ℓ.
- Only the **universal extension** (dimension 4, top = ℚ²) sees this: it has exactly one top lattice of index ℓ, namely ℤ² + (1/ℓ)(1, ℓ−1), and none of index ℓ².
- **A single E_c sees one line of Ext¹. The regulator index needs the whole Ext¹ at once.**

---

## 3. R2: graded / trivial-extension duality and the one-bit theorem

**Theorem 3.1 (one bit; T4).** Let V₁ and V₂ be absolutely simple and non-isomorphic, and let E_c be non-split. Then A_c := K[ρ_c(G)] = {[[a, x], [0, d]]} is the full parabolic.

*Proof.*
- By Burnside and density, A_c ↠ End(V₁) × End(V₂).
- A_c ∩ Hom(V₂, V₁) is a sub-bimodule of a simple bimodule. If it were 0, then A_c would be semisimple and E_c would split.
∎

So **every functor of A_c (gr_J, T(A), Nakayama, Morita class, centre, radical) depends only on whether c = 0.** Checked: A_{c₁} = A_{c₂} = A_{c₃} = P_{2,1} as subspaces of M₃, and coboundary cocycles give dim 5.

**Column lemma (T4; generalises Thm 3.4 of Ch. 3).** Suppose a right ideal R with dim R ≥ 2 has A acting on it through a character, x·y = χ(y)x. Then A is not Frobenius, because τ|_R has a non-zero kernel.
- For T₂, take R to be the second column (this is the witness γE₀₁ − αE₁₁ of Thm 3.4).
- For P_{2,1}, take R to be the third column (dim 3).

Symbolic Gram determinants (exact polynomial identities):

| algebra | Frobenius | det τ(b_i b_j) | dim rad(tr) = dim J |
|---|---|---|---|
| ℚ × ℚ (split Kummer) | yes | 1 monomial | 0 |
| T₂ (Kummer, χ ≠ 1) | **no** | ≡ 0 | 1 |
| ℚ[N]/N² (χ₁ = χ₂) | yes (τ = b) | −t_N² | 1 |
| M₂ × ℚ (split Selmer) | yes | 3 monomials | 0 |
| P_{2,1} (Selmer E_P) | **no** | ≡ 0 | 2 |

Trivial extension T(A) (T4: associativity, symmetry and non-degeneracy of τ(a,f) = f(1) all checked):

| A | dim T(A) | dim Z(T) | dim J(T) |
|---|---|---|---|
| ℚ×ℚ | 4 | 4 | 2 |
| T₂ | 6 | 3 | 4 |
| M₂×ℚ | 10 | 4 | 5 |
| P_{2,1} | 14 | 3 | 9 |

**The representation knows the line [c]; the algebra does not.** Hom computations (T4):

| pair | dim Hom | isomorphic? |
|---|---|---|
| E_{c₁} vs E_{3c₁} | 1 | yes |
| E_{c₁} vs E_{c₁ + coboundary} | 1 | yes |
| E_{c₁} vs E_{c₂} | 0 | no |
| E_{c₁} vs E_{c₃} | 0 | no |
| E_0 vs E_0 | 2 | — |

**Trace blindness (T4).** tr and det of ρ_c(w) equal those of ρ₀(w) for all 161 reduced words with |w| ≤ 4. This is why anything built from traces or pseudocharacters (A7(iii), `SmallTrace`, Brauer–Nesbitt) is c-blind.

**Verdict on R2.** Replacing A by T(A) restores a non-degenerate A7(iii), so the axiom is consistent. But it is information-theoretically **one bit**.

---

## 4. R3: derived two-term complexes, the cone, and shifted duality

### 4.1 The connecting map is c (T4)

Take G = F₂ and V₁ = std (so H*(V₁) = (0, 2)). The 2-term complex E_c → E_c² gives:
- H*(E₀) = (1, 4);
- H*(E_c) = (0, 3) for c ≠ 0;
- Euler characteristic −3 in every case;
- coboundary cocycles behave like c = 0.

The long exact sequence identifies δ(1) = [c]. Since E_c = Cone(V₂[−1] → V₁), the class c *is* the morphism V₂ → V₁[1]. **So the derived category contains Ext¹, including its dimension, by definition.** R3 is a cure, but a tautological one. Its content lies in constructing the derived shtuka category and its duality.

### 4.2 Shifted, twisted duality (the bridge to Expectation 8.1)

**Z (unramified local group, cd 1).** H^i(M)^∨ ≅ H^{1−i}(M^∨) through the evaluation pairing. The pairing is well-defined and perfect for 5 test modules, including the 3×3 Selmer type. This is RΓ(M)^∨ ≅ RΓ(M^∨)[1] (T4).

**Tame local group ⟨F, σ | FσF^{-1} = σ^p⟩ (Fox-calculus complex, d₁d₀ = 0 checked).** h^i(M) = h^{2−i}(M^∨(1)) for p = 2, 3, 5 and six modules. For example:
- h(ℚ) = (1,1,0) and h(ℚ(1)) = (0,1,1);
- h(ramified Kummer) = (0,0,0);
- this is the rational shadow of local Tate duality, with shift [2] and twist (1).

The numbers are T4. The duality theorem is T3 (Tate, plus Lyndon asphericity).

**The twist is essential (T4).** E_a ≇ E_a^∨, but E_a^∨(1) ≅ E_{−a} ≅ E_a (Hom-iso test for r = 2, 3, 5). This resolves obstruction (i) of Ch. 7 row 5: A7(iii) has no twist, but Kummer self-duality *requires* the twist L = ℤ_ℓ(1). In dimension 2, this self-duality is just ∧², and it carries no information about c (§2.1).

### 4.3 Rational versus integral (T4)

- Over ℚ_ℓ, unramified Kummer classes are invisible:
  - h*(E[x=1]) = h*(split);
  - H¹(⟨F⟩, ℚ_ℓ(1)) = 0.
- Integrally, H¹(⟨F⟩, ℤ_ℓ(1)) = ℤ/ℓ^{e_p} carries a class of order ℓ^{e_p − d_p}. Examples:
  - a = 2, ℓ = 3, p = 7: order 3;
  - a = 5, ℓ = 3, p = 19: order 9.
- **Torsion classes, and with them Sha and the Tamagawa factors, need integral perfect complexes.** This means Nekovář's Selmer complexes RΓ_f(ℚ, T), together with determinants (Burns–Flach) (T3).

### 4.4 Beyond Ext¹: cup products and Massey data (T4 toy, T3 arithmetic)

- **Z² (an abelian toy).** [X, Y] = (a₁b₂ − a₂b₁)E₁₃ (identity, 256-point grid). So a 3-step unipotent lift exists ⟺ a ∪ b = 0 in H². This is an **Ext²** obstruction.
- **F₂.** Three 3-step objects have *identical* 2-step pieces (a = b = x*), but their top corners z₂ ∈ {0, 1, 2} make them pairwise non-isomorphic. So the Massey datum is new information.
- **Arithmetic (T3).** ℓ-adic and archimedean height pairings live exactly in this datum: the top corner of 3-step mixed objects with graded pieces ℚ_ℓ, V_ℓE, ℚ_ℓ(1), in Ext¹(ℚ_ℓ, ℚ_ℓ(1)) = ℚ^×⊗ℚ_ℓ modulo indeterminacy (Mazur–Tate biextensions; Nekovář). **No functor of 2-step extensions sees heights.**

---

## 5. R4: the threshold theorem and the no-go theorem

**Theorem 5.1 (threshold).** Rows are invariants. Columns are the structure available. ✓ means "determined by"; ✗ means "provably not determined by".

| invariant | traces / pseudochar | image algebra A, T(A) | unrigidified Fix(H) shape | rigidified integral lattice at finite S | universal-extension lattices | derived RΓ over ℚ_ℓ | integral Selmer complex + pairing |
|---|---|---|---|---|---|---|---|
| c = 0 ? | ✗ (§3) | ✓ (one bit) | ✓ (#ends, apex) | ✓ | ✓ | ✓ | ✓ |
| line [c] ∈ P(Ext¹) | ✗ | ✗ (Thm 3.1) | ✗ (all half-rays look alike) | ✓ | ✓ | ✓ | ✓ |
| dim Ext¹ (algebraic rank) | ✗ | ✗ | ✗ | ✗ (one E_c sees one line) | ✓ (by dimension) | ✓ (dim Hom_D) | ✓ |
| ord_ℓ(c): index of P, n(a) | ✗ | ✗ | ✗ (coordinate moves) | ✓ (apex; Thm 2.5) | ✓ | ✗ (rational) | ✓ |
| [E(ℚ) : ⟨P_i⟩] = (Reg(⟨P_i⟩)/Reg)^{1/2} | ✗ | ✗ | ✗ | ✗ (rank-2 toy) | ✓ | ✗ | ✓ |
| Reg(E) = det ĥ, h(b) | ✗ | ✗ | ✗ | ✗ (u-scaling, NG-3) | ✗ | ✗ | needs the archimedean pairing (T3) |
| #Sha (finite) | ✗ | ✗ | ✗ | ✗ (T_ℓ Sha = 0) | ✗ | ✗ (NG-4) | ✓ (H², T3) |
| Massey / 3-step corner, heights | ✗ | ✗ | ✗ | ✗ | ✗ | partly (Ext² obstruction) | ✓ (T3) |
| L^{(r)}(E,1), Ω_E | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | conjectural (BSD / TNC) |

**Theorem 5.2 (no-go).**
- **NG-1 (T4).** Any function of the traces or characteristic polynomials of ρ_c is independent of c. *Proof:* block upper-triangular words (§3).
- **NG-2 (T4).** Any function of the abstract image algebra is a function of the bit "c = 0" (Thm 3.1).
- **NG-3 (T4, given the standard identity ĥ(uP) = u²ĥ(P)).** Let S be any finite set of primes and u = 1 + ∏_{ℓ∈S} ℓ. Then the unrigidified integral representations satisfy T_P ≅ T_{uP} at every ℓ ∈ S, via diag(1,1,u) with u ∈ ℤ_ℓ^×. But ĥ(uP) = u²ĥ(P) ≠ ĥ(P). So no functor of these data recovers ĥ, and therefore not Reg.
  - The Kummer analogue is checked exactly: a = 2 versus 2^{106}.
- **NG-4 (T3).** Any construction factoring through ℚ_ℓ-representations, or through Tate modules T_ℓ, is blind to finite #Sha[ℓ^∞], because T_ℓ of a finite group is 0. Isogenous curves have isomorphic V_ℓ but can have different #Sha (Cassels).
- **NG-5 (T4).** Natural unique single-lattice axioms cannot exist on any category containing both E₀ and E_c (Cor. 1.5).
- **NG-6 (T4 toy, T3 arithmetic).** The 3-step Massey datum is not a function of the 2-step classes (§4.4), and heights live there.

**What suffices (T3, literature).** The ℓ-part of BSD needs:
- integral perfect Selmer complexes (Nekovář);
- the height pairing, i.e. a 3-step/biextension datum;
- an archimedean period;
- the determinant functor (Burns–Flach / Fontaine–Perrin-Riou).

This is precisely the derived, twisted, integral and paired structure that §§1–4 show cannot be produced by single-lattice axioms.

---

## 6. Kempf–Ness against Axiom 6

**Prop 6.1 (Door 4/5 LogDet is c-blind; T4).** For every A ≻ 0, F_A(H) = Tr(AH) − log det H has the unique minimizer A^{-1}.
- For A = U_cU_cᵀ (c ∈ {1, 2, 1/3, 5}): det A^{-1} = 1, Tr(AA^{-1}) = 2, and AM–GM gives Tr(AH)² ≥ 4 det(AH).
- So **the infimum is attained for every unipotent U_c.**
- A single matrix cannot carry an extension class: rationally, H¹(ℤ, χ) = 0 when χ(F) ≠ 1.

**Theorem 6.2 (archimedean trichotomy).** Let ρ: Γ → GL_n(ℝ) with generators M_i, and set Φ_ρ(H) = Σ_i tr(H M_i H^{-1} M_iᵀ). This is the conjugation-orbit norm with H = gᵀg.

| ρ | inf Φ attained? | minimizer set (H up to scalar) | 2×2 instance (T4) |
|---|---|---|---|
| irreducible | yes | **unique** | M₂ = [[1,1],[1,2]]: normal locus = scalars, Φ(I) = 12 = Schur bound |
| split semisimple, χ₁ ≠ χ₂ | yes | a **flat** {diag(t, 1/t)} | normal locus = diagonal (dimension 2) |
| non-split | **no** | ∅ | Φ(diag(t,1)) = 10 + t → 10; normal locus {H₀₀ = H₀₁ = 0} contains no positive-definite H |

*Proofs of the instances.*
- Schur's inequality: ‖X‖²_F ≥ Σ|λ_i|², with equality ⟺ X is normal.
- A real matrix with real eigenvalues is normal ⟺ it is symmetric ⟺ H M = Mᵀ H. That condition is linear in H.

General case (T3): Kempf–Ness and Richardson–Slodowy give closed orbit ⟺ a minimal vector exists; Artin and Birkes give closed orbit ⟺ semisimple. The minimizers form one Z(ρ)^×-orbit, so they are unique ⟺ End_Γ(V) is a division algebra and V is semisimple ⟺ V is irreducible.

**Prop 6.3 (a real compact image is semisimple; T4).** Averaging gives an invariant inner product, whose orthogonal complements split every subrepresentation.
- Checked: for ⟨[[−1,1],[0,1]]⟩ ≅ ℤ/2, the averaged form H = I + gᵀg is invariant and positive definite, and the representation splits.
- For the non-compact pair diag(−1,1), [[−1,1],[0,1]], no positive-definite invariant form exists, and the representation is not isomorphic to its semisimplification.

**Theorem 6.4 (the dichotomy, corrected).**

| | archimedean (Sym⁺, Kempf–Ness) | ℓ-adic (Bruhat–Tits, Thm 1.3) |
|---|---|---|
| irreducible | unique minimizer | bounded Fix; circumcentre |
| non-split, End = ℚ_ℓ | **no minimizer** (escapes to the boundary point ξ = V₁) | **canonical apex**, one end ξ = V₁ |
| non-split, χ₁ = χ₂ | no minimizer | horoball, no canonical point |
| split | a flat of minimizers | a line, no canonical point |
| criterion for canonical | semisimple **and** End division | End division (compactness supplies Fix ≠ ∅) |

- The ℓ-adic and archimedean sides differ **exactly** on the non-split extensions with End = ℚ_ℓ. Those are the Kummer and Selmer objects.
- The archimedean side detects them only as *instability*: the infimum escapes, and the escape direction is Kempf's optimal destabilising flag V₁ ⊂ V.
- The ℓ-adic side gives them a canonical lattice, the apex, at the end of the ray toward that same flag (T4 that the end is V₁; T2 that this is Kempf's flag).
- Relation to Expectation 8.1 (T2): Scholze stresses that archimedean and non-archimedean Cartier duality differ (ℝ^∨ = ℝ[−1]). Thm 6.4 is a concrete shadow of that difference at the level of extension classes.

**Open target ML-Apex (T2).** For n ≥ 3, compact H, and End_G(V) a division algebra, is there a natural canonical point of Fix(H)? A candidate is the circumcentre of the argmax of the Busemann function toward the canonical Kempf/HN boundary point. Theorem 2.5 settles the Selmer shape, (V₁ irreducible) + (1-dimensional quotient).

---

## 7. Truth-class ledger

| # | Claim | Class | Evidence |
|---|---|---|---|
| 1 | Ends of Fix(H) = H-stable lines; bounded ⟺ irreducible (n = 2) | T4 | proof; A2–A4 |
| 2 | Tube lemma | T4 | proof; 13 exact cases |
| 3 | Classification of Fix(H) (Thm 1.3) | T4 | proof; A2, A3, A4, A5 |
| 4 | U_c alone ⇒ horoball, infinite apex (brief's half-ray is wrong without χ) | T4 | A3: ℓ^{⌊R/2⌋} |
| 5 | Natural canonical lattice ⇒ End division; converse for n = 2 | T4 | proof; A7 |
| 6 | No natural unique single-lattice axiom on {E_c} ∋ E₀ | T4 | Cor. 1.5 |
| 7 | Galois image of E_a = ℤ_ℓ^× ⋉ ℓ^mℤ_ℓ (ℓ odd) | T3 | Kummer theory |
| 8 | Apex of E_a = T_b; coordinate −v(c) not intrinsic; rescaling shifts it | T4 (given 7) | A2 rescale |
| 9 | L ↦ L^∨(1) isometry with apex ↦ apex; ∧²-unimodular = T_a ≠ apex | T4 | A6 |
| 10 | m̂_ℓ = m_ℓ for ℓ odd | T3 (all p); T4 (54 cases, p ≤ 6000) | B |
| 11 | ℓ = 2 entanglement: m̂₂(16) = 3 ≠ 2 = apex level | T4 | B, A5 |
| 12 | Global apex readout = log n(a); recovers h(a)/h(b), not h(b) | T4 | B |
| 13 | u-scaling no-go (Kummer and ĥ) | T4 (given ĥ(uP) = u²ĥ(P)) | B; NG-3 |
| 14 | Relative half-ray in the GL₃ building (Thm 2.5) | T4 | proof; F (brute force) |
| 15 | ord_Λ κ(P) = ℓ-divisibility of P; readout gives ĥ(P)/ĥ(P₀) = n² | T3 (E[ℓ] irreducible; Bloch–Kato saturation) | — |
| 16 | Single E_c misses the rank-2 index; the universal extension sees it | T4 | F |
| 17 | One-bit theorem (image algebra = full parabolic) | T4 | proof; C |
| 18 | Column lemma: T₂ and P_{2,1} not Frobenius; dual numbers Frobenius | T4 | C (symbolic) |
| 19 | T(A) symmetric Frobenius; invariants table | T4 | C |
| 20 | Rep sees [c]; algebra and traces do not | T4 | C (Hom, 161 words) |
| 21 | δ(1) = [c]; H*(E_c) table | T4 | D1 |
| 22 | ℤ-duality with shift [1]; tame local h^i = h^{2−i}(M^∨(1)) | T4 numbers; T3 theorem | D2, D3 |
| 23 | Kummer self-duality needs the twist: E^∨ ≇ E, E^∨(1) ≅ E | T4 | D2b |
| 24 | Rational data blind to unramified local classes; integral data see them | T4 | D3, D4 |
| 25 | Cup obstruction on ℤ²; Massey datum new on F₂ | T4 | D5 |
| 26 | Heights live in 3-step/biextension data | T3 | Mazur–Tate, Nekovář |
| 27 | Finite Sha invisible to ℚ_ℓ/T_ℓ data (NG-4) | T3 | T_ℓ(finite) = 0; Cassels |
| 28 | Single-matrix LogDet always attained (Door 4/5 Axiom-6 is c-blind) | T4 | E |
| 29 | Archimedean trichotomy (instances) | T4 | E |
| 30 | Archimedean trichotomy (general) | T3 | Kempf–Ness, Richardson–Slodowy, Artin |
| 31 | "semisimple ⟺ unique LogDet minimizer" (brief) | **T1 (false)** | split pair: flat of minimizers |
| 32 | Real compact ⇒ semisimple; ℓ-adic compact can be non-split | T4 | E, A2 |
| 33 | Apex end = Kempf's optimal destabilising flag | T4 (end = V₁) / T2 (Kempf identification) | — |
| 34 | Shadow of Exp. 8.1 (twist + shift needed; arch ≠ non-arch) | T2 | §4.2, §6 |
| 35 | ML-Apex in rank ≥ 3 | T2 (open) | — |

---

## 8. Lean 4 blueprint (`Door10aExtBlindness.lean`, **not typechecked**)

| Lean name | Content | Status |
|---|---|---|
| `conj_diag_upper` | diag(1,t)⁻¹[[u,b],[0,1]]diag(1,t) = [[u,tb],[0,1]] | `sorry` + sketch |
| `halfray_iff` | (∀t ∈ ℤ_ℓ, ‖ℓ^{k+m}t‖ ≤ 1) ↔ 0 ≤ k+m | `sorry` + sketch |
| `scaling_iso` | block form of E_c ≅ E_{sc} | `sorry` + sketch |
| `trace_mul_blockUpper` | tr of a product of block upper-triangular matrices = tr(A₁A₂) + tr(D₁D₂) | proof written (`simp`) |
| `trace_blind_word` | block upper-triangular form is closed under words in FreeGroup | `sorry` + sketch |
| `lastColumn_mul`, `parabolic21_no_frobenius_form` | column lemma for P_{2,1}, generalising `LPI425.upperTriangular_no_frobenius_form` | `sorry` + sketch |
| `dualNumbers_frobenius` | control case | proof written |
| `unipotent_commutator` | [X,Y] = (a₁b₂ − a₂b₁)E₁₃ | proof written (`fin_cases; simp; ring`) |
| `kummer_twisted_dual` | swap·u(gᵀ)⁻¹·swap = [[u,−b],[0,1]] | `sorry` + sketch |
| `nonsplit_no_normalizing_posDef`, `orbitNorm_path` | Kempf–Ness non-attainment | `sorry` + sketch |
| prose targets | `ends_eq_stableLines`, `fix_pentachotomy`, `canonicalLattice_needs_division`, `selmer_relative_halfray`, `one_bit` | Mathlib has no BT tree; these need an abstract `LatticeClass` API first |

**Recommended order for the next build slot:**
1. `unipotent_commutator` and `trace_mul_blockUpper` (closest to compiling as written);
2. `parabolic21_no_frobenius_form`;
3. `nonsplit_no_normalizing_posDef`;
4. `halfray_iff`.

## 9. R4 3/3 receipt

```
$ ./verify.sh
a80f88b4193f29b10ce48ece94cad265a7098faffe1bda2f17fd5a7947d1f7ee  verify_door10a_ext_shtuka.py
Python 3.14.8
AST lint passed: zero bare asserts, zero float/complex literals, imports = sys, fractions, math
SUMMARY: 412 PASS, 0 FAIL
RESULT: ALL CHECKS PASS
R4 3/3 byte-identical stdout (plain, -O, -W error), SHA-256 d4d9191e17ab48a245ec2ac25adf0d4544e0052f6ef426bddcb3791f1c99dcbd
```

Section counts (from `verify_stdout.txt`): A (tree) 133 · B (finite places) 146 · C (algebras) 36 · D (complexes) 49 · E (Kempf–Ness) 15 · F (Selmer) 33 = 412.

## 10. Limits

- **Finite models stand in for Galois groups.**
  - The Kummer images are modelled by explicit topological generators; identifying them with the Galois image is T3 (row 7). The ℓ = 2 entangled generators are likewise T3.
  - The Selmer toy uses the SL₂(ℤ) standard representation of F₂ in place of V_ℓE. Thm 2.5 is proved for any such V₁, but the elliptic reading (row 15) is T3.
- **Finite radii.** Tree computations use radius R ≤ 9 balls. "Ends" are a finite-radius proxy. The infinite statements are carried by the proofs, not by the computations.
- **Finitely many primes.** The finite-place functional is computed for p ≤ 6000 only. Equality for all p is Chebotarev (T3).
- **The tame local model is discrete.** It uses the discrete group BS(1,p) over ℚ, not the pro-ℓ local Galois group, so it is a dimension shadow of local Tate duality.
- **No Lean was compiled.** The `.lean` file is a blueprint.
- **ShtukaOf internals not read.** I did not re-read the S1 definitions (`Flag`, `Mor`, `Bdd`). The repaired axiom A7(iii′) is therefore stated at the level of Model I (lattices/orders), as in Ch. 5.1. The full statement of A7(iii′) is: module-level duality with twist, `Vec(Y,x,b) ⟺ ⟨·,x⟩ : Y^∨(1) → β bounded at b`, together with A6′, "apex or circumcentre of Fix". Its transfer to the asymptotic `Same`/`Bdd` layer inherits the hidden hypotheses H-disc and H-nat of Ch. 1/3.
- **Literature citations are from memory** and were not re-fetched.

# VERDICT: EXT_BLINDNESS_THRESHOLD_CERTIFIED
