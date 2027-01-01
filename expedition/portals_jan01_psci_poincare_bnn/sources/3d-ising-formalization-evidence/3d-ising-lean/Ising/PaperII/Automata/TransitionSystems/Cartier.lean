import Ising.PaperII.Automata.TransitionSystems.StateSys
import Ising.PaperII.Automata.TransitionSystems.Denominator

/-!
# Cartier operators modulo `2^p` and rational coefficient arrays

Stage AL, part 4: `manuscript/cubic_ising_ams.tex`, Theorem `mod:thm-rational`
(tex 2513-2575) and the uniform degree bounds after it (tex 2577-2586, generic part).

Let `P, Q ∈ ℤ[X_0, …, X_{d-1}]` with `Q(0) = 1`, `μ = μ_p = 2^{p-1}`, `D = Q^μ`,
`N_0 = P Q^{μ - 1}` and `D_i = max(deg_{X_i} N_0, μ deg_{X_i} Q)` (`cubAL_D P Q p i`). Over
`R_p = ZMod (2^p)`:

* `cubAL_polySection ε N` is the section `Λ_ε` of a polynomial (`cubAL_coe_polySection`: it
  agrees with the coefficient section of power series);
* `cubAL_seriesSection_mul_expand`: `Λ_ε(U(X) V(X²)) = (Λ_ε U)(X) V(X)`;
* `cubAL_cartier Q p ε N = Λ_ε(N D) mod 2^p` is the numerator transition; by
  `cubAL_cartier_spec`, if `F D = N` in `R_p⟦X⟧` (that is `F = N/D`), then
  `(Λ_ε F) D = Λ_ε(N D)`, i.e. `Λ_ε(N/D) = Λ_ε(N D)/D`;
* `cubAL_degreeOf_cartier_le`: `deg_{X_i} Λ_ε(N D) ≤ ⌊(deg_{X_i} N + μ deg_{X_i} Q)/2⌋`, so the
  transition preserves every admissible bound `deg_{X_i} N ≤ D_i`;
* `cubAL_numState p D` is the set of numerators `N ∈ R_p[X]` with `deg_{X_i} N ≤ D_i`; it has at
  most `(2^p)^{∏ (D_i + 1)}` elements (`cubAL_numState_card_le`);
* `cubAL_cartierSys Q p D hD` is the explicit finite transition system (numerators as states,
  Cartier transitions, output `N(0)`); `cubAL_cartierSys_gen`: started at `N` it produces the
  coefficient array of `N/D`;
* `cubAL_ratSys P Q p`, `cubAL_initState P Q p` are the system and initial state of the theorem,
  and `cubAL_rational_gen` proves that they produce the coefficient array of `P/Q` modulo `2^p`
  (`cubAL_ratSeries P Q = P · Q⁻¹ ∈ ℤ⟦X⟧`);
* `cubAL_rational_isAuto`: that array has a finite binary kernel with at most
  `(2^p)^{∏ (D_i + 1)}` elements;
* `cubAL_D_le_of_bounds`, `cubAL_uniform_gen`: if `deg_{X_i} P ≤ c_i` and `deg_{X_i} Q ≤ c_i`,
  then the uniform bounds `μ c_i` are admissible, and one system (depending only on `Q`, `p`,
  `c`) serves every numerator `P` obeying these bounds (the generic content of the uniform
  choices `D_z = 18μ_p`, `D_{X_i} = 36μ_p` of tex 2577-2586).
-/

set_option autoImplicit false

namespace Ising3D

open MvPolynomial

/-! ### Sections of polynomials -/

/-- The digit vector `ε ∈ {0,1}^d` as a finitely supported exponent vector. -/
noncomputable def cubAL_epsVec {d : ℕ} (ε : Fin d → Fin 2) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (ε i : ℕ)

/-- The exponent map `m ↦ 2m + ε`. -/
noncomputable def cubAL_twiceAdd {d : ℕ} (ε : Fin d → Fin 2) (m : Fin d →₀ ℕ) : Fin d →₀ ℕ :=
  2 • m + cubAL_epsVec ε

/-- The coordinates of `2m + ε`. -/
theorem cubAL_twiceAdd_apply {d : ℕ} (ε : Fin d → Fin 2) (m : Fin d →₀ ℕ) (i : Fin d) :
    cubAL_twiceAdd ε m i = 2 * m i + (ε i : ℕ) := by
  simp [cubAL_twiceAdd, cubAL_epsVec]

/-- The exponent map `m ↦ 2m + ε` is injective. -/
theorem cubAL_twiceAdd_injective {d : ℕ} (ε : Fin d → Fin 2) :
    Function.Injective (cubAL_twiceAdd ε) := by
  intro m m' h
  ext i
  have := congrArg (fun x : Fin d →₀ ℕ ↦ x i) h
  simp only [cubAL_twiceAdd_apply] at this
  omega

/-- The binary section `Λ_ε N = ∑_m [X^{2m+ε}]N · X^m` of a polynomial. -/
noncomputable def cubAL_polySection {d : ℕ} {R : Type*} [CommSemiring R] (ε : Fin d → Fin 2)
    (N : MvPolynomial (Fin d) R) : MvPolynomial (Fin d) R :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (cubAL_twiceAdd ε) N.coeff (cubAL_twiceAdd_injective ε).injOn)

/-- The coefficients of the section of a polynomial: `[X^m] Λ_ε N = [X^{2m+ε}] N`. -/
theorem cubAL_coeff_polySection {d : ℕ} {R : Type*} [CommSemiring R] (ε : Fin d → Fin 2)
    (N : MvPolynomial (Fin d) R) (m : Fin d →₀ ℕ) :
    (cubAL_polySection ε N).coeff m = N.coeff (cubAL_twiceAdd ε m) :=
  Finsupp.comapDomain_apply _ _ _ _

/-- A coefficient of the coefficient section of a power series: `[X^m] Λ_ε F = [X^{2m+ε}] F`. -/
theorem cubAL_coeff_seriesSection_twiceAdd {d : ℕ} {R : Type*} [Semiring R]
    (ε : Fin d → Fin 2) (F : MvPowerSeries (Fin d) R) (m : Fin d →₀ ℕ) :
    MvPowerSeries.coeff m (cubAL_seriesSection ε F) =
      MvPowerSeries.coeff (cubAL_twiceAdd ε m) F := by
  have h : cubAL_twiceAdd ε m = Finsupp.equivFunOnFinite.symm fun i ↦ 2 * m i + (ε i : ℕ) := by
    ext i
    simp [cubAL_twiceAdd_apply]
  rw [h]
  rfl

/-- The section of a polynomial is the coefficient section of the polynomial viewed as a power
series. -/
theorem cubAL_coe_polySection {d : ℕ} {R : Type*} [CommSemiring R] (ε : Fin d → Fin 2)
    (N : MvPolynomial (Fin d) R) :
    ((cubAL_polySection ε N : MvPolynomial (Fin d) R) : MvPowerSeries (Fin d) R) =
      cubAL_seriesSection ε (N : MvPowerSeries (Fin d) R) := by
  ext m
  rw [MvPolynomial.coeff_coe, cubAL_coeff_seriesSection_twiceAdd, MvPolynomial.coeff_coe,
    cubAL_coeff_polySection]

/-- The coefficient section of power series is additive. -/
theorem cubAL_seriesSection_add {d : ℕ} {R : Type*} [Semiring R] (ε : Fin d → Fin 2)
    (F G : MvPowerSeries (Fin d) R) :
    cubAL_seriesSection ε (F + G) = cubAL_seriesSection ε F + cubAL_seriesSection ε G := by
  ext m
  simp only [map_add, cubAL_coeff_seriesSection_twiceAdd]

/-- `2b ≤ 2m + ε` if and only if `b ≤ m`. -/
theorem cubAL_two_smul_le_twiceAdd {d : ℕ} (ε : Fin d → Fin 2) (b m : Fin d →₀ ℕ) :
    2 • b ≤ cubAL_twiceAdd ε m ↔ b ≤ m := by
  simp only [Finsupp.le_def, cubAL_twiceAdd_apply, Finsupp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  have := (ε i).isLt
  omega

/-- `(2m + ε) - 2b = 2(m - b) + ε` when `b ≤ m`. -/
theorem cubAL_twiceAdd_sub {d : ℕ} (ε : Fin d → Fin 2) {b m : Fin d →₀ ℕ} (h : b ≤ m) :
    cubAL_twiceAdd ε m - 2 • b = cubAL_twiceAdd ε (m - b) := by
  ext i
  have hi := Finsupp.le_def.1 h i
  simp only [Finsupp.tsub_apply, cubAL_twiceAdd_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

/-- `Λ_ε(U(X) · c X^{2b}) = (Λ_ε U)(X) · c X^b`. -/
theorem cubAL_seriesSection_mul_monomial {d : ℕ} {R : Type*} [Semiring R]
    (ε : Fin d → Fin 2) (U : MvPowerSeries (Fin d) R) (b : Fin d →₀ ℕ) (c : R) :
    cubAL_seriesSection ε (U * MvPowerSeries.monomial (2 • b) c) =
      cubAL_seriesSection ε U * MvPowerSeries.monomial b c := by
  ext m
  rw [cubAL_coeff_seriesSection_twiceAdd, MvPowerSeries.coeff_mul_monomial,
    MvPowerSeries.coeff_mul_monomial]
  by_cases h : b ≤ m
  · have h' : 2 • b ≤ cubAL_twiceAdd ε m := (cubAL_two_smul_le_twiceAdd ε b m).2 h
    simp only [h, h', ↓reduceIte]
    rw [cubAL_twiceAdd_sub ε h, cubAL_coeff_seriesSection_twiceAdd]
  · have h' : ¬ 2 • b ≤ cubAL_twiceAdd ε m := mt (cubAL_two_smul_le_twiceAdd ε b m).1 h
    simp only [h, h', ↓reduceIte]

/-- `Λ_ε(U(X) V(X²)) = (Λ_ε U)(X) V(X)` for a power series `U` and a polynomial `V`
(proof of Theorem `mod:thm-rational`, tex 2540-2549). -/
theorem cubAL_seriesSection_mul_expand {d : ℕ} {R : Type*} [CommSemiring R]
    (ε : Fin d → Fin 2) (U : MvPowerSeries (Fin d) R) (V : MvPolynomial (Fin d) R) :
    cubAL_seriesSection ε (U * (MvPolynomial.expand 2 V : MvPowerSeries (Fin d) R)) =
      cubAL_seriesSection ε U * (V : MvPowerSeries (Fin d) R) := by
  induction V using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.coe_monomial, MvPolynomial.coe_monomial,
      cubAL_seriesSection_mul_monomial]
  | add V W hV hW =>
    rw [map_add, MvPolynomial.coe_add, mul_add, cubAL_seriesSection_add, hV, hW,
      MvPolynomial.coe_add, mul_add]

/-! ### The Cartier transition modulo `2^p` -/

/-- The denominator `D = Q^{μ_p}` reduced modulo `2^p`. -/
noncomputable def cubAL_denP {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    MvPolynomial (Fin d) (ZMod (2 ^ p)) :=
  MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (Q ^ cubAL_mu p)

/-- The numerator transition `N ↦ Λ_ε(N D) mod 2^p` of Theorem `mod:thm-rational`
(tex 2527-2529). -/
noncomputable def cubAL_cartier {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ)
    (ε : Fin d → Fin 2) (N : MvPolynomial (Fin d) (ZMod (2 ^ p))) :
    MvPolynomial (Fin d) (ZMod (2 ^ p)) :=
  cubAL_polySection ε (N * cubAL_denP Q p)

/-- `D(X)^2 = D(X²)` in `ZMod (2^p)[X]` (Lemma `mod:lem-denominator`). -/
theorem cubAL_denP_sq {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    cubAL_denP Q p ^ 2 = MvPolynomial.expand 2 (cubAL_denP Q p) :=
  cubAL_den_sq Q p

/-- The constant coefficient of a polynomial viewed as a power series. -/
theorem cubAL_constantCoeff_coe {d : ℕ} {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin d) R) :
    MvPowerSeries.constantCoeff (G : MvPowerSeries (Fin d) R) = MvPolynomial.constantCoeff G := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    MvPolynomial.constantCoeff_eq]

/-- `D(0) = 1` when `Q(0) = 1`. -/
theorem cubAL_constantCoeff_denP {d : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) :
    MvPolynomial.constantCoeff (cubAL_denP Q p) = 1 := by
  simp [cubAL_denP, MvPolynomial.constantCoeff_map, hQ]

/-- The Cartier identity `Λ_ε(N/D) = Λ_ε(N D)/D` in `ZMod (2^p)⟦X⟧` (tex 2533-2552), in
denominator-free form: if `F · D = N`, then `(Λ_ε F) · D = Λ_ε(N D)`. -/
theorem cubAL_cartier_spec {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ) (ε : Fin d → Fin 2)
    (N : MvPolynomial (Fin d) (ZMod (2 ^ p))) (F : MvPowerSeries (Fin d) (ZMod (2 ^ p)))
    (hF : F * (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) = N) :
    cubAL_seriesSection ε F * (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) =
      (cubAL_cartier Q p ε N : MvPowerSeries (Fin d) (ZMod (2 ^ p))) := by
  rw [← cubAL_seriesSection_mul_expand, ← cubAL_denP_sq, cubAL_cartier, cubAL_coe_polySection,
    MvPolynomial.coe_pow, MvPolynomial.coe_mul, sq, ← mul_assoc, hF]

/-- The Cartier identity with the inverse series: `Λ_ε(N · D⁻¹) = Λ_ε(N D) · D⁻¹` in
`ZMod (2^p)⟦X⟧` (tex 2552), when `Q(0) = 1`. -/
theorem cubAL_cartier_spec_inv {d : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) (ε : Fin d → Fin 2)
    (N : MvPolynomial (Fin d) (ZMod (2 ^ p))) :
    cubAL_seriesSection ε ((N : MvPowerSeries (Fin d) (ZMod (2 ^ p))) *
        MvPowerSeries.invOfUnit (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) 1) =
      (cubAL_cartier Q p ε N : MvPowerSeries (Fin d) (ZMod (2 ^ p))) *
        MvPowerSeries.invOfUnit (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) 1 := by
  set Ds : MvPowerSeries (Fin d) (ZMod (2 ^ p)) :=
    (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p)))
  have hc : MvPowerSeries.constantCoeff Ds = ((1 : (ZMod (2 ^ p))ˣ) : ZMod (2 ^ p)) := by
    rw [Units.val_one, cubAL_constantCoeff_coe, cubAL_constantCoeff_denP hQ]
  have hinv : Ds * MvPowerSeries.invOfUnit Ds 1 = 1 := MvPowerSeries.mul_invOfUnit _ _ hc
  have h := cubAL_cartier_spec Q p ε N (↑N * MvPowerSeries.invOfUnit Ds 1) (by
    rw [mul_assoc, mul_comm (MvPowerSeries.invOfUnit Ds 1), hinv, mul_one])
  calc cubAL_seriesSection ε (↑N * MvPowerSeries.invOfUnit Ds 1)
      = cubAL_seriesSection ε (↑N * MvPowerSeries.invOfUnit Ds 1) * Ds *
          MvPowerSeries.invOfUnit Ds 1 := by rw [mul_assoc, hinv, mul_one]
    _ = _ := by rw [h]

/-! ### Degree bounds -/

/-- `deg_{X_i} Λ_ε G ≤ ⌊deg_{X_i} G / 2⌋`. -/
theorem cubAL_degreeOf_polySection_le {d : ℕ} {R : Type*} [CommSemiring R]
    (ε : Fin d → Fin 2) (G : MvPolynomial (Fin d) R) (i : Fin d) :
    degreeOf i (cubAL_polySection ε G) ≤ degreeOf i G / 2 := by
  rw [degreeOf_le_iff]
  intro m hm
  rw [mem_support_iff, cubAL_coeff_polySection, ← mem_support_iff] at hm
  have h := degreeOf_le_iff.1 (le_refl (degreeOf i G)) _ hm
  rw [cubAL_twiceAdd_apply] at h
  omega

/-- Reduction of coefficients does not raise degrees. -/
theorem cubAL_degreeOf_map_le {d : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (G : MvPolynomial (Fin d) R) (i : Fin d) :
    degreeOf i (MvPolynomial.map f G) ≤ degreeOf i G := by
  rw [degreeOf_le_iff]
  intro m hm
  exact degreeOf_le_iff.1 (le_refl (degreeOf i G)) _ (support_map_subset f G hm)

/-- `deg_{X_i} D ≤ μ_p deg_{X_i} Q`. -/
theorem cubAL_degreeOf_denP_le {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ) (i : Fin d) :
    degreeOf i (cubAL_denP Q p) ≤ cubAL_mu p * degreeOf i Q :=
  (cubAL_degreeOf_map_le _ _ i).trans (degreeOf_pow_le i Q _)

/-- The degree estimate of the proof of Theorem `mod:thm-rational` (tex 2555-2560):
`deg_{X_i} Λ_ε(N D) ≤ ⌊(deg_{X_i} N + μ_p deg_{X_i} Q) / 2⌋`. -/
theorem cubAL_degreeOf_cartier_le {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ)
    (ε : Fin d → Fin 2) (N : MvPolynomial (Fin d) (ZMod (2 ^ p))) (i : Fin d) :
    degreeOf i (cubAL_cartier Q p ε N) ≤ (degreeOf i N + cubAL_mu p * degreeOf i Q) / 2 := by
  refine (cubAL_degreeOf_polySection_le ε _ i).trans (Nat.div_le_div_right ?_)
  exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add_left (cubAL_degreeOf_denP_le Q p i) _)

/-- The Cartier transition preserves every admissible degree bound: if
`μ_p deg_{X_i} Q ≤ D_i` and `deg_{X_i} N ≤ D_i`, then `deg_{X_i} Λ_ε(N D) ≤ D_i`. -/
theorem cubAL_degreeOf_cartier_le_bound {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ)
    (D : Fin d → ℕ) (hD : ∀ i, cubAL_mu p * degreeOf i Q ≤ D i) (ε : Fin d → Fin 2)
    {N : MvPolynomial (Fin d) (ZMod (2 ^ p))} (hN : ∀ i, degreeOf i N ≤ D i) (i : Fin d) :
    degreeOf i (cubAL_cartier Q p ε N) ≤ D i := by
  have h := cubAL_degreeOf_cartier_le Q p ε N i
  have h1 := hN i
  have h2 := hD i
  omega

/-! ### The finite state set -/

/-- The numerator states: polynomials `N ∈ ZMod (2^p)[X]` with `deg_{X_i} N ≤ D_i` for all
`i`. -/
abbrev cubAL_numState {d : ℕ} (p : ℕ) (D : Fin d → ℕ) : Type :=
  {N : MvPolynomial (Fin d) (ZMod (2 ^ p)) // ∀ i, degreeOf i N ≤ D i}

/-- The coefficient table of a numerator state on the box `∏_i {0, …, D_i}`. -/
noncomputable def cubAL_numTable {d : ℕ} (p : ℕ) (D : Fin d → ℕ) (N : cubAL_numState p D) :
    ((i : Fin d) → Fin (D i + 1)) → ZMod (2 ^ p) :=
  fun k ↦ N.1.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ (k i : ℕ))

/-- A numerator state is determined by its coefficients on the box `∏_i {0, …, D_i}`. -/
theorem cubAL_numTable_injective {d : ℕ} (p : ℕ) (D : Fin d → ℕ) :
    Function.Injective (cubAL_numTable p D) := by
  intro N N' h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : ∀ i, m i ≤ D i
  · have := congrFun h fun i ↦ ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have hm' : (Finsupp.equivFunOnFinite.symm fun i ↦ m i) = m := by
      ext i
      simp
    simpa [cubAL_numTable, hm'] using this
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hz : ∀ M : cubAL_numState p D, M.1.coeff m = 0 := by
      intro M
      by_contra hne
      have := degreeOf_le_iff.1 (M.2 i) m (mem_support_iff.2 hne)
      omega
    rw [hz N, hz N']

/-- The numerator states form a finite set. -/
instance cubAL_numState_finite {d : ℕ} (p : ℕ) (D : Fin d → ℕ) :
    Finite (cubAL_numState p D) :=
  Finite.of_injective _ (cubAL_numTable_injective p D)

/-- There are at most `(2^p)^{∏_i (D_i + 1)}` numerator states (tex 2561-2564). -/
theorem cubAL_numState_card_le {d : ℕ} (p : ℕ) (D : Fin d → ℕ) :
    Nat.card (cubAL_numState p D) ≤ (2 ^ p) ^ ∏ i, (D i + 1) := by
  refine (Nat.card_le_card_of_injective _ (cubAL_numTable_injective p D)).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_pi, ZMod.card]
  simp

/-! ### The explicit finite transition system -/

/-- The Cartier transition system for the denominator `Q`, precision `p` and an admissible
degree bound `D` (`μ_p deg_{X_i} Q ≤ D_i`): the numerator states, the transitions
`N ↦ Λ_ε(N D) mod 2^p` and the output `N(0)` (proof of Theorem `mod:thm-rational`,
tex 2565-2575). -/
noncomputable def cubAL_cartierSys {d : ℕ} (Q : MvPolynomial (Fin d) ℤ) (p : ℕ)
    (D : Fin d → ℕ) (hD : ∀ i, cubAL_mu p * degreeOf i Q ≤ D i) :
    cubAL_StateSys d (cubAL_numState p D) (ZMod (2 ^ p)) where
  trans ε N := ⟨cubAL_cartier Q p ε N.1, cubAL_degreeOf_cartier_le_bound Q p D hD ε N.2⟩
  out N := MvPolynomial.constantCoeff N.1

/-- Started at the numerator `N`, the Cartier system produces the coefficient array of `N/D`,
i.e. of every power series `F` with `F · D = N` (when `Q(0) = 1`). -/
theorem cubAL_cartierSys_gen {d : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) (D : Fin d → ℕ)
    (hD : ∀ i, cubAL_mu p * degreeOf i Q ≤ D i) (N : cubAL_numState p D)
    (F : MvPowerSeries (Fin d) (ZMod (2 ^ p)))
    (hF : F * (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) = N.1) :
    cubAL_Gen (cubAL_cartierSys Q p D hD) N (cubAL_coeffArray F) := by
  intro ℓ
  induction ℓ generalizing N F with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by
      funext i
      have := hn i
      simp only [pow_zero] at this
      simp only [Pi.zero_apply]
      omega
    subst hn0
    simp only [cubAL_run, cubAL_cartierSys, cubAL_coeffArray]
    have h0 : (Finsupp.equivFunOnFinite.symm (0 : Fin d → ℕ)) = 0 := by
      ext i
      simp
    rw [h0, ← cubAL_constantCoeff_coe, ← hF, map_mul, cubAL_constantCoeff_coe (cubAL_denP Q p),
      cubAL_constantCoeff_denP hQ, mul_one, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ ℓ ih =>
    intro n hn
    rw [cubAL_run]
    have hF' := cubAL_cartier_spec Q p (cubAL_digit n) N.1 F hF
    rw [ih _ (cubAL_seriesSection (cubAL_digit n) F) hF', cubAL_coeffArray_seriesSection]
    · simp only [cubAL_section]
      rw [cubAL_two_mul_half_add_digit]
    · intro i
      have := hn i
      simp only [cubAL_half]
      rw [pow_succ] at this
      omega

/-- The Cartier system is padding-invariant: `Λ_0(N D)(0) = N(0)` since `D(0) = 1`. -/
theorem cubAL_cartierSys_padInv {d : ℕ} {Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) (D : Fin d → ℕ)
    (hD : ∀ i, cubAL_mu p * degreeOf i Q ≤ D i) :
    cubAL_PadInv (cubAL_cartierSys Q p D hD) := by
  intro N
  simp only [cubAL_cartierSys, cubAL_cartier]
  rw [MvPolynomial.constantCoeff_eq, cubAL_coeff_polySection]
  have h0 : cubAL_twiceAdd (0 : Fin d → Fin 2) 0 = 0 := by
    ext i
    simp [cubAL_twiceAdd_apply]
  rw [h0, ← MvPolynomial.constantCoeff_eq, map_mul, cubAL_constantCoeff_denP hQ, mul_one]

/-! ### The theorem on rational coefficient arrays -/

/-- The numerator `N_0 = P Q^{μ_p - 1}` of Theorem `mod:thm-rational` (tex 2521). -/
noncomputable def cubAL_num0 {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    MvPolynomial (Fin d) ℤ :=
  P * Q ^ (cubAL_mu p - 1)

/-- The degree bounds `D_i = max(deg_{X_i} N_0, μ_p deg_{X_i} Q)` of Theorem
`mod:thm-rational` (tex 2522). -/
noncomputable def cubAL_D {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) (i : Fin d) : ℕ :=
  max (degreeOf i (cubAL_num0 P Q p)) (cubAL_mu p * degreeOf i Q)

/-- The bounds `D_i` are admissible: `μ_p deg_{X_i} Q ≤ D_i`. -/
theorem cubAL_D_admissible {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) (i : Fin d) :
    cubAL_mu p * degreeOf i Q ≤ cubAL_D P Q p i :=
  le_max_right _ _

/-- The Cartier system of Theorem `mod:thm-rational` for `P/Q` modulo `2^p`, with the bounds
`D_i`. -/
noncomputable def cubAL_ratSys {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    cubAL_StateSys d (cubAL_numState p (cubAL_D P Q p)) (ZMod (2 ^ p)) :=
  cubAL_cartierSys Q p (cubAL_D P Q p) (cubAL_D_admissible P Q p)

/-- The initial state `N_0 mod 2^p` of Theorem `mod:thm-rational`. -/
noncomputable def cubAL_initState {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    cubAL_numState p (cubAL_D P Q p) :=
  ⟨MvPolynomial.map (Int.castRingHom (ZMod (2 ^ p))) (cubAL_num0 P Q p),
    fun i ↦ (cubAL_degreeOf_map_le _ _ i).trans (le_max_left _ _)⟩

/-- The power series `P/Q = P · Q⁻¹ ∈ ℤ⟦X⟧` (`Q⁻¹` is the inverse with constant term `1`; it is
the inverse of `Q` when `Q(0) = 1`, see `cubAL_mul_ratSeries`). -/
noncomputable def cubAL_ratSeries {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) :
    MvPowerSeries (Fin d) ℤ :=
  (P : MvPowerSeries (Fin d) ℤ) * MvPowerSeries.invOfUnit (Q : MvPowerSeries (Fin d) ℤ) 1

/-- `Q · (P/Q) = P` when `Q(0) = 1`. -/
theorem cubAL_mul_ratSeries {d : ℕ} (P : MvPolynomial (Fin d) ℤ) {Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) :
    (Q : MvPowerSeries (Fin d) ℤ) * cubAL_ratSeries P Q = P := by
  have hc : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin d) ℤ) = ((1 : ℤˣ) : ℤ) := by
    rw [Units.val_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hQ]
  rw [cubAL_ratSeries, mul_comm, mul_assoc, mul_comm (MvPowerSeries.invOfUnit _ _),
    MvPowerSeries.mul_invOfUnit _ _ hc, mul_one]

/-- Reduction of coefficients commutes with viewing polynomials as power series. -/
theorem cubAL_coe_map {d : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (G : MvPolynomial (Fin d) R) :
    ((MvPolynomial.map f G : MvPolynomial (Fin d) S) : MvPowerSeries (Fin d) S) =
      MvPowerSeries.map f (G : MvPowerSeries (Fin d) R) := by
  ext m
  rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_map, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_map]

/-- The reduction modulo `2^p` of a series `F = P/Q` (i.e. `Q F = P`) satisfies
`F · D = N_0` in `ZMod (2^p)⟦X⟧`. -/
theorem cubAL_map_mul_denP {d : ℕ} {P Q : MvPolynomial (Fin d) ℤ} (p : ℕ)
    {F : MvPowerSeries (Fin d) ℤ} (hF : (Q : MvPowerSeries (Fin d) ℤ) * F = P) :
    MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) F *
        (cubAL_denP Q p : MvPowerSeries (Fin d) (ZMod (2 ^ p))) =
      ((cubAL_initState P Q p).1 : MvPowerSeries (Fin d) (ZMod (2 ^ p))) := by
  obtain ⟨k, hk⟩ : ∃ k, cubAL_mu p = k + 1 := ⟨cubAL_mu p - 1, by have := cubAL_mu_pos p; omega⟩
  simp only [cubAL_initState, cubAL_denP, cubAL_num0, cubAL_coe_map]
  rw [← map_mul]
  congr 1
  rw [MvPolynomial.coe_pow, MvPolynomial.coe_mul, MvPolynomial.coe_pow, hk, Nat.add_sub_cancel,
    ← hF]
  ring

/-- The coefficient array of `P/Q` modulo `2^p`. -/
noncomputable def cubAL_ratArray {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ) :
    (Fin d → ℕ) → ZMod (2 ^ p) :=
  fun n ↦ ((cubAL_coeffArray (cubAL_ratSeries P Q) n : ℤ) : ZMod (2 ^ p))

/-- Reducing the coefficient array modulo `2^p` is taking the coefficient array of the reduced
series. -/
theorem cubAL_coeffArray_map_int {d : ℕ} (p : ℕ) (F : MvPowerSeries (Fin d) ℤ) :
    (fun n ↦ ((cubAL_coeffArray F n : ℤ) : ZMod (2 ^ p))) =
      cubAL_coeffArray (MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) F) := by
  funext n
  simp [cubAL_coeffArray, MvPowerSeries.coeff_map]

/-- The residues modulo `2^p` of the coefficient array of any `F = P/Q` (`Q F = P`) are produced
by the Cartier system from the initial state `N_0` (when `Q(0) = 1`). -/
theorem cubAL_rational_gen_of_mul {d : ℕ} {P Q : MvPolynomial (Fin d) ℤ}
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) {F : MvPowerSeries (Fin d) ℤ}
    (hF : (Q : MvPowerSeries (Fin d) ℤ) * F = P) :
    cubAL_Gen (cubAL_ratSys P Q p) (cubAL_initState P Q p)
      (fun n ↦ ((cubAL_coeffArray F n : ℤ) : ZMod (2 ^ p))) := by
  rw [cubAL_coeffArray_map_int]
  exact cubAL_cartierSys_gen hQ p (cubAL_D P Q p) (cubAL_D_admissible P Q p)
    (cubAL_initState P Q p) _ (cubAL_map_mul_denP p hF)

/-- The Cartier system of Theorem `mod:thm-rational` produces the coefficient array of `P/Q`
modulo `2^p` from the initial state `N_0 mod 2^p`. -/
theorem cubAL_rational_gen {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) :
    cubAL_Gen (cubAL_ratSys P Q p) (cubAL_initState P Q p) (cubAL_ratArray P Q p) :=
  cubAL_rational_gen_of_mul hQ p (cubAL_mul_ratSeries P hQ)

/-- The coefficient array of `P/Q` modulo `2^p` has a finite binary kernel, with at most
`(2^p)^{∏_i (D_i + 1)}` elements. -/
theorem cubAL_rational_isAuto {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) :
    cubAL_IsAuto (cubAL_ratArray P Q p) ∧
      (cubAL_kernel (cubAL_ratArray P Q p)).ncard ≤ (2 ^ p) ^ ∏ i, (cubAL_D P Q p i + 1) :=
  ⟨cubAL_isAuto_of_gen _ _ (cubAL_rational_gen P Q hQ p),
    (cubAL_kernel_ncard_le _ _ (cubAL_rational_gen P Q hQ p)).trans
      (cubAL_numState_card_le p _)⟩

/-! ### Uniform bounds for a common denominator -/

/-- If `deg_{X_i} P ≤ c_i` and `deg_{X_i} Q ≤ c_i`, then `D_i ≤ μ_p c_i`. -/
theorem cubAL_D_le_of_bounds {d : ℕ} {P Q : MvPolynomial (Fin d) ℤ} (p : ℕ) (c : Fin d → ℕ)
    (hP : ∀ i, degreeOf i P ≤ c i) (hQc : ∀ i, degreeOf i Q ≤ c i) (i : Fin d) :
    cubAL_D P Q p i ≤ cubAL_mu p * c i := by
  have hmu := cubAL_mu_pos p
  refine max_le ?_ (Nat.mul_le_mul_left _ (hQc i))
  calc degreeOf i (cubAL_num0 P Q p)
      ≤ degreeOf i P + (cubAL_mu p - 1) * degreeOf i Q :=
        (degreeOf_mul_le i _ _).trans (Nat.add_le_add_left (degreeOf_pow_le i Q _) _)
    _ ≤ c i + (cubAL_mu p - 1) * c i :=
        Nat.add_le_add (hP i) (Nat.mul_le_mul_left _ (hQc i))
    _ = cubAL_mu p * c i := by
        obtain ⟨k, hk⟩ : ∃ k, cubAL_mu p = k + 1 := ⟨cubAL_mu p - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]
        ring

/-- The uniform bounds `μ_p c_i` are admissible when `deg_{X_i} Q ≤ c_i`. -/
theorem cubAL_uniform_admissible {d : ℕ} {Q : MvPolynomial (Fin d) ℤ} (p : ℕ) (c : Fin d → ℕ)
    (hQc : ∀ i, degreeOf i Q ≤ c i) (i : Fin d) :
    cubAL_mu p * degreeOf i Q ≤ cubAL_mu p * c i :=
  Nat.mul_le_mul_left _ (hQc i)

/-- The initial state `N_0 mod 2^p` of `P/Q` in the uniform state set `deg_{X_i} N ≤ μ_p c_i`. -/
noncomputable def cubAL_uniformInit {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ) (p : ℕ)
    (c : Fin d → ℕ) (hP : ∀ i, degreeOf i P ≤ c i) (hQc : ∀ i, degreeOf i Q ≤ c i) :
    cubAL_numState p (fun i ↦ cubAL_mu p * c i) :=
  ⟨(cubAL_initState P Q p).1,
    fun i ↦ ((cubAL_initState P Q p).2 i).trans (cubAL_D_le_of_bounds p c hP hQc i)⟩

/-- Common denominator, uniform bounds (generic part of tex 2577-2586): for a denominator `Q`
with `Q(0) = 1` and `deg_{X_i} Q ≤ c_i`, the single Cartier system with state set
`deg_{X_i} N ≤ μ_p c_i` produces, from the initial state `N_0 = P Q^{μ_p - 1} mod 2^p`, the
coefficient array of `P/Q` modulo `2^p` for every numerator `P` with `deg_{X_i} P ≤ c_i`. -/
theorem cubAL_uniform_gen {d : ℕ} (P Q : MvPolynomial (Fin d) ℤ)
    (hQ : MvPolynomial.constantCoeff Q = 1) (p : ℕ) (c : Fin d → ℕ)
    (hP : ∀ i, degreeOf i P ≤ c i) (hQc : ∀ i, degreeOf i Q ≤ c i) :
    cubAL_Gen (cubAL_cartierSys Q p (fun i ↦ cubAL_mu p * c i) (cubAL_uniform_admissible p c hQc))
      (cubAL_uniformInit P Q p c hP hQc) (cubAL_ratArray P Q p) :=
  by
  unfold cubAL_ratArray
  rw [cubAL_coeffArray_map_int]
  exact cubAL_cartierSys_gen hQ p (fun i ↦ cubAL_mu p * c i) (cubAL_uniform_admissible p c hQc)
    (cubAL_uniformInit P Q p c hP hQc) _ (cubAL_map_mul_denP p (cubAL_mul_ratSeries P hQ))

/-! ### The uniform choices `D_z = 18μ_p`, `D_{X_i} = 36μ_p` (tex 2577-2586) -/

/-- The degree budget `(18, 36, 36, 36)` in the variables `(z, X_1, X_2, X_3)` (indices
`0, 1, 2, 3`) of the ordinary Green matrix `Ĝ(z, X)`: its common denominator has degree at most
`18` in `z` and `36` in each `X_i`, and the adjugate entries at most `17` and `34`
(tex 2419-2422). -/
def cubAL_greenDeg : Fin 4 → ℕ :=
  ![18, 36, 36, 36]

/-- The uniform bounds `D_z = 18μ_p` and `D_{X_i} = 36μ_p` of tex 2577-2586. -/
def cubAL_greenBound (p : ℕ) (i : Fin 4) : ℕ :=
  cubAL_mu p * cubAL_greenDeg i

/-- `D_z = 18μ_p` and `D_{X_i} = 36μ_p` (tex 2582-2583). -/
theorem cubAL_greenBound_eq (p : ℕ) :
    cubAL_greenBound p 0 = 18 * cubAL_mu p ∧
      ∀ i : Fin 4, i ≠ 0 → cubAL_greenBound p i = 36 * cubAL_mu p := by
  refine ⟨by simp [cubAL_greenBound, cubAL_greenDeg, mul_comm], fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [cubAL_greenBound, cubAL_greenDeg, mul_comm]

/-- Degree bounds `18` in `z` and `36` in each `X_i` give `deg ≤ cubAL_greenDeg`. -/
theorem cubAL_le_greenDeg {G : MvPolynomial (Fin 4) ℤ} (hz : degreeOf 0 G ≤ 18)
    (hX : ∀ i : Fin 4, i ≠ 0 → degreeOf i G ≤ 36) (i : Fin 4) :
    degreeOf i G ≤ cubAL_greenDeg i := by
  fin_cases i
  · exact hz
  all_goals exact hX _ (by decide)

/-- Generic form of the claim of tex 2577-2586: for a common denominator `Q(z, X)` with
`Q(0) = 1`, `deg_z Q ≤ 18` and `deg_{X_i} Q ≤ 36`, and every numerator `P` with `deg_z P ≤ 17`
and `deg_{X_i} P ≤ 34`, the bounds `D_i` of Theorem `mod:thm-rational` are at most the uniform
choices `D_z = 18μ_p`, `D_{X_i} = 36μ_p`, and the single Cartier system with these uniform
bounds produces the coefficient array of `P/Q` modulo `2^p` from `N_0 = P Q^{μ_p - 1}`. The
instantiation with the entries of `Ĝ` needs the degree bounds of tex 2419-2422 (stage AK). -/
theorem cubAL_green_uniform (Q : MvPolynomial (Fin 4) ℤ) (hQ : MvPolynomial.constantCoeff Q = 1)
    (hQz : degreeOf 0 Q ≤ 18) (hQX : ∀ i : Fin 4, i ≠ 0 → degreeOf i Q ≤ 36) (p : ℕ)
    (P : MvPolynomial (Fin 4) ℤ) (hPz : degreeOf 0 P ≤ 17)
    (hPX : ∀ i : Fin 4, i ≠ 0 → degreeOf i P ≤ 34) :
    (∀ i, cubAL_D P Q p i ≤ cubAL_greenBound p i) ∧
      cubAL_Gen
        (cubAL_cartierSys Q p (cubAL_greenBound p)
          (cubAL_uniform_admissible p cubAL_greenDeg (cubAL_le_greenDeg hQz hQX)))
        (cubAL_uniformInit P Q p cubAL_greenDeg
          (cubAL_le_greenDeg (hPz.trans (by norm_num)) fun i hi ↦ (hPX i hi).trans (by norm_num))
          (cubAL_le_greenDeg hQz hQX))
        (cubAL_ratArray P Q p) := by
  have hP := cubAL_le_greenDeg (hPz.trans (by norm_num)) fun i hi ↦ (hPX i hi).trans (by norm_num)
  exact ⟨cubAL_D_le_of_bounds p cubAL_greenDeg hP (cubAL_le_greenDeg hQz hQX),
    cubAL_uniform_gen P Q hQ p cubAL_greenDeg hP (cubAL_le_greenDeg hQz hQX)⟩

end Ising3D
