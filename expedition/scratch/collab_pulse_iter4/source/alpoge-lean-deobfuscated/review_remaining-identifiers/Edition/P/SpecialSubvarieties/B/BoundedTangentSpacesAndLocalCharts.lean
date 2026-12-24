/- Reading edition
Defines tangent spaces cut out by bounded integer equations via directional derivatives,
proves derivative calculus rules, and constructs separable local charts from independence
stability.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.T.TranscendenceInputAssembly

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.matrixTracedHeight
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
variable {ι σ τ γ ν F A : Type} [Field F] [CommRing A]

abbrev Condition (Y : ℕ) (f : MvPolynomial ι ℤ) : Prop := HasPermutationExpansion f Y (2 ^ Y)
def coordWeight [Fintype ι] (z v : ι → A) (f : MvPolynomial ι ℤ) : A := ∑ l, v l * aeval z (pderiv l f)
def tangentSpace3 [Fintype ι] (Y : ℕ) (z : ι → F) : Submodule F (ι → F) where
  carrier := {v | ∀ f, Condition Y f → aeval z f = 0 → coordWeight z v f = 0}
  add_mem' a b f h e := by
    have := congrArg₂ (· + ·) (a f h e) (b f h e)
    simpa only [coordWeight, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_zero] using this
  zero_mem' f _ _ := by simp [coordWeight]
  smul_mem' c v a f h e := by
    have := congrArg (c * ·) (a f h e)
    simpa only [coordWeight, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_zero] using this
def relativeTangent [Fintype γ] [Fintype ν] (Y : ℕ) (κ : γ → F) (x : ν → F) : Submodule F (ν → F) := (tangentSpace3 Y (Sum.elim κ x)).comap
  (⟨⟨Sum.elim 0, fun _ _ => funext (Sum.rec (fun _ => (add_zero _).symm) fun _ => rfl)⟩,
    fun c _ => funext (Sum.rec (fun _ => (mul_zero c).symm) fun _ => rfl)⟩ : (ν → F) →ₗ[F] γ ⊕ ν → F)
theorem mem_relative_tangent_iff [Fintype γ] [Fintype ν] {Y : ℕ} {κ : γ → F} {x v : ν → F} :
    v ∈ relativeTangent Y κ x ↔ Sum.elim (0 : γ → F) v ∈ tangentSpace3 Y (Sum.elim κ x) := Iff.rfl
def Stab (X Z : ℕ) (z : ι → F) : Prop := ∀ (σ : Type) (I : σ → ι), Indep (z ∘ I) X → Indep (z ∘ I) Z
structure HasLocalProductExpansion [Fintype ι] (X Y : ℕ) (z : ι → F) : Prop where
  hundred_le_lam : ScaleAtLeast65536 X
  card : Fintype.card ι ≤ X
  le : slotDegree 4 X ≤ Y
  diagonal_equalizer_stable : Stab X (slotDegree 40 Y) z

theorem Condition.mono {Y Y' : ℕ} {f : MvPolynomial ι ℤ} (h : Condition Y f) (l : Y ≤ Y') : Condition Y' f :=
  HasPermutationExpansion.mono h l (pow_le_pow_right₀ one_le_two l)
theorem rename6 {D : ℕ} {B : ℝ} {f : MvPolynomial σ ℤ} (h : HasPermutationExpansion f D B) (e : σ → τ) : HasPermutationExpansion (rename e f) D B :=
  fun t ρ h1 h2 => by rw [aeval_rename]; exact h _ ρ h1 fun i => h2 _
theorem bounded_X_sub_X2 (i j : ι) : Condition 1 (X i - X j) := ((HasPermutationExpansion.X i).sub2 (HasPermutationExpansion.X j)).mono le_rfl (by norm_num)

section
variable [Fintype ι] {z v : ι → A} {Y Y' : ℕ}
theorem coordWeight_C (a : ℤ) : coordWeight z v (C a) = 0 := by simp only [coordWeight, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
theorem coeff_deriv_X (i : ι) : coordWeight z v (X i) = v i := by
  classical
  rw [coordWeight, Finset.sum_eq_single i (fun l _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp), pderiv_X_self]; simp
theorem directional_deriv_add2 (f g : MvPolynomial ι ℤ) : coordWeight z v (f + g) = coordWeight z v f + coordWeight z v g := by
  simp only [coordWeight, map_add, mul_add, Finset.sum_add_distrib]
theorem directional_deriv_sub3 (f g : MvPolynomial ι ℤ) : coordWeight z v (f - g) = coordWeight z v f - coordWeight z v g := by
  simp only [coordWeight, map_sub, mul_sub, Finset.sum_sub_distrib]
theorem directional_deriv_mul2 (f g : MvPolynomial ι ℤ) : coordWeight z v (f * g) = aeval z f * coordWeight z v g + aeval z g * coordWeight z v f := by
  simp only [coordWeight, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm]
theorem derivative_sum2 {α : Type} (s : Finset α) (f : α → MvPolynomial ι ℤ) : coordWeight z v (∑ a ∈ s, f a) = ∑ a ∈ s, coordWeight z v (f a) := by
  simp only [coordWeight, map_sum, Finset.mul_sum]; exact Finset.sum_comm
theorem derivative_aeval_comp [Fintype τ] (G : τ → MvPolynomial ι ℤ) (f : MvPolynomial τ ℤ) :
    coordWeight z v (aeval G f) = coordWeight (fun j => aeval z (G j)) (fun j => coordWeight z v (G j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, coordWeight_C]; exact coordWeight_C a
  | add p q hp hq => rw [map_add, directional_deriv_add2, directional_deriv_add2, hp, hq]
  | mul_X p i hp => rw [map_mul, directional_deriv_mul2, directional_deriv_mul2, hp, aeval_X, aeval_X, coeff_deriv_X, comp_aeval_apply]
theorem derivative_rename [Fintype τ] (e : τ → ι) (f : MvPolynomial τ ℤ) : coordWeight z v (rename e f) = coordWeight (z ∘ e) (v ∘ e) f := by
  rw [rename_eq_aeval, derivative_aeval_comp]
  simp only [Function.comp_def, aeval_X, coeff_deriv_X]
theorem ring_hom_aeval_derivative {B : Type} [CommRing B] (φ : A →+* B) (f : MvPolynomial ι ℤ) : φ (aeval z f) = aeval (φ ∘ z) f ∧
    φ (coordWeight z v f) = coordWeight (φ ∘ z) (φ ∘ v) f := by
  have : ∀ f : MvPolynomial ι ℤ, φ (aeval z f) = aeval (φ ∘ z) f := comp_aeval_apply z φ.toIntAlgHom
  exact ⟨this f, by simp only [coordWeight, map_sum, map_mul, this, Function.comp_apply]⟩
theorem aeval_derivation_poly (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : aeval z (coordWeight X 𝒟 f) = coordWeight z (fun l => aeval z (𝒟 l)) f :=
  (ring_hom_aeval_derivative (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom f).2.trans (congrArg (coordWeight · _ f) (funext (aeval_X z)))
theorem derivation_poly_eq_sum (𝒟 : ι → MvPolynomial ι ℤ) (f : MvPolynomial ι ℤ) : coordWeight X 𝒟 f = ∑ l, 𝒟 l * pderiv l f :=
  Finset.sum_congr rfl fun l _ => congrArg _ (by
    convert aeval_X_left_apply (pderiv l f) <;> exact Subsingleton.elim _ _)
variable {z v : ι → F}
theorem tangent_space_antitone (l : Y ≤ Y') : tangentSpace3 Y' z ≤ tangentSpace3 Y z := fun _ h f s => h f (s.mono l)
theorem tangent_space_comp [Fintype τ] (h : v ∈ tangentSpace3 Y z) (e : τ → ι) : v ∘ e ∈ tangentSpace3 Y (z ∘ e) := fun f s h0 => by
  rw [← derivative_rename]; exact h _ (rename6 s e) (by rwa [aeval_rename])
end
theorem relative_tangent_comp {γ' ν' : Type} [Fintype γ] [Fintype ν] [Fintype γ'] [Fintype ν'] {Y Y' : ℕ} {κ : γ → F} {κ' : γ' → F}
    {x v : ν' → F} (h : v ∈ relativeTangent Y' κ' x) (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') (e : ν → ν') :
    v ∘ e ∈ relativeTangent Y κ (x ∘ e) := by
  choose b hb using fun i => hκ ⟨i, rfl⟩
  have := tangent_space_comp (tangent_space_antitone l (mem_relative_tangent_iff.1 h)) (Sum.map b e)
  rw [Sum.elim_comp_map, Sum.elim_comp_map, show κ' ∘ b = κ from funext hb] at this
  exact this

theorem indep_mono2 {t : σ → F} {X Z : ℕ} (h : Indep t Z) (l : X ≤ Z) : Indep t X := fun f s => h f (Condition.mono s l)
theorem indep_comp_injective {t : σ → F} {X : ℕ} (h : Indep t X) {e : τ → σ} (he : Function.Injective e) : Indep (t ∘ e) X :=
  fun f s h0 => rename_injective e he ((h _ (rename6 s e) (by rwa [aeval_rename])).trans (map_zero _).symm)
theorem indep_congr {t t' : σ → F} {X : ℕ} (h : Indep t X) (e : ∀ i, t' i = t i) : Indep t' X := funext e ▸ h
theorem injective_of_indep {z : ι → F} {I : σ → ι} {X : ℕ} (h : Indep (z ∘ I) X) (l : 1 ≤ X) : Function.Injective I :=
  fun i j e => X_injective (sub_eq_zero.1 (h _ ((bounded_X_sub_X2 i j).mono l) (by simp [e])))
theorem Stab.comp {z : ι → F} {X Z : ℕ} (h : Stab X Z z) (e : τ → ι) : Stab X Z (z ∘ e) := fun σ I => h σ (e ∘ I)
theorem HasLocalProductExpansion.comp [Fintype ι] [Fintype τ] {z : ι → F} {X Y : ℕ} (h : HasLocalProductExpansion X Y z) (e : τ → ι) (l : Fintype.card τ ≤ X) :
    HasLocalProductExpansion X Y (z ∘ e) := ⟨h.hundred_le_lam, l, h.le, h.diagonal_equalizer_stable.comp e⟩
theorem HasLocalProductExpansion.mono [Fintype ι] {z : ι → F} {X Y Y' : ℕ} (h : HasLocalProductExpansion X Y z) (l : slotDegree 4 X ≤ Y') (l' : Y' ≤ Y) : HasLocalProductExpansion X Y' z :=
  ⟨h.hundred_le_lam, h.card, l, fun σ I a => indep_mono2 (h.diagonal_equalizer_stable σ I a) (GrowthBounds.tower_mono_base 40 l')⟩

theorem stab_of_subsets {z : ι → F} {X Z : ℕ} (l : 1 ≤ X)
    (h : ∀ s : Set ι, Indep (z ∘ (Subtype.val : s → ι)) X → Indep (z ∘ (Subtype.val : s → ι)) Z) : Stab X Z z := by
  intro σ I hI
  have inj := injective_of_indep hI l
  have e : z ∘ (Subtype.val : Set.range I → ι) = (z ∘ I) ∘ (Equiv.ofInjective I inj).symm :=
    funext fun x => congrArg z (Equiv.apply_ofInjective_symm inj x).symm
  have := h (Set.range I) (by rw [e]; exact indep_comp_injective hI (Equiv.injective _))
  exact indep_congr (indep_comp_injective this (Equiv.ofInjective I inj).injective) fun _ => rfl

theorem diagonal_equalizer_stable [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ slotDegree (a * 2 ^ Fintype.card ι) P ∧ Stab X (slotDegree a X) z := by
  classical
  by_contra hn
  obtain ⟨A, mem⟩ : ∃ A : ℕ → Finset (Set ι), ∀ n s, s ∈ A n ↔ Indep (z ∘ (Subtype.val : s → ι)) (slotDegree (a * n) P) :=
    ⟨fun n => Finset.univ.filter fun s => Indep (z ∘ (Subtype.val : s → ι)) (slotDegree (a * n) P), fun n s => by
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
  have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (A n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
    induction n with
    | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
    | succ n ih =>
      intro h
      have e : slotDegree (a * (n + 1)) P = slotDegree a (slotDegree (a * n) P) := by rw [GrowthBounds.tower_comp, mul_add, mul_one, add_comm]
      have : (A (n + 1)).card < (A n).card := by
        refine Finset.card_lt_card ⟨fun s hs => (mem _ _).2 (indep_mono2 ((mem _ _).1 hs) ((GrowthBounds.exponent_le_slotDegree _ _).trans e.ge)),
          fun sub => hn ⟨_, GrowthBounds.exponent_le_slotDegree (a * n) P, GrowthBounds.tower_mono_height (Nat.mul_le_mul_left a (by omega)) P, ?_⟩⟩
        rw [← e]
        exact stab_of_subsets (hP.trans (GrowthBounds.exponent_le_slotDegree _ _)) fun s hs => (mem _ _).1 (sub ((mem _ _).2 hs))
      have := ih (by omega)
      omega
  have := key _ le_rfl
  omega

theorem intStep [Fintype ι] (z : ι → F) (a : ℕ) {P : ℕ} (hP : ScaleAtLeast65536 P) (l : Fintype.card ι ≤ P) :
    ∃ X, P ≤ X ∧ X ≤ slotDegree ((44 + a) * 2 ^ Fintype.card ι) P ∧ HasLocalProductExpansion X (slotDegree (4 + a) X) z := by
  obtain ⟨X, h1, h2, h3⟩ := diagonal_equalizer_stable z (44 + a) (le_trans (by norm_num) hP)
  exact ⟨X, h1, h2, hP.mono h1, l.trans h1, GrowthBounds.tower_mono_height (Nat.le_add_right 4 a) X, by
    rwa [GrowthBounds.tower_comp, ← add_assoc]⟩

def extendIndex (I : σ → ι) (j : ι) : Option σ → ι := fun o => o.elim j I
structure LocalAlgebraicChart (X Z : ℕ) (z : ι → F) (I : σ → ι) (P : ι → MvPolynomial (Option σ) ℤ) : Prop where
  ind : Indep (z ∘ I) Z
  sz : ∀ j, Condition X (P j)
  root : ∀ j, aeval (z ∘ extendIndex I j) (P j) = 0
  sep : ∀ j, aeval (z ∘ extendIndex I j) (pderiv none (P j)) ≠ 0
  free : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)

abbrev U (f : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial σ ℤ) := optionEquivLeft ℤ σ f
theorem aeval_eq_eval_option (x : Option σ → F) (f : MvPolynomial (Option σ) ℤ) : aeval x f = (U f).eval₂ (intPolyEval (x ∘ some)) (x none) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [U, optionEquivLeft_C, Polynomial.eval₂_C, eval_hom_apply, aeval_C, aeval_C]
  | add p q hp hq => rw [U, map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [U, map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
theorem pderiv_none_eq_derivative2 (f : MvPolynomial (Option σ) ℤ) : U (pderiv none f) = Polynomial.derivative (U f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [U, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [U, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Polynomial.derivative_mul] at hp ⊢
    rw [hp]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some, mul_comm, add_comm]
theorem coeff_bound_option {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : HasPermutationExpansion f D B) (k : ℕ) : HasPermutationExpansion ((U f).coeff k) D B :=
  fun t ρ h1 h2 => by
    rw [← eval_hom_apply, ← Polynomial.coeff_map]
    refine coeff_norm_le_of_unit_circle_bound _ (fun V hV => ?_) k
    rw [Polynomial.eval_map]
    exact (congrArg norm (aeval_eq_eval_option (fun o => o.elim V t) f)).symm.trans_le (h _ ρ h1 (Option.rec (hV.trans_le h1) h2))
theorem pi_mul_U [Fintype σ] {f : MvPolynomial (Option σ) ℤ} {D : ℕ} {B : ℝ} (h : HasPermutationExpansion f D B) : (U f).natDegree ≤ D :=
  ((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree f none)).trans (PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ f D B h).1

theorem exists_relation_with_pderiv_ne_zero [Fintype σ] [CharZero F] {x : Option σ → F} {X : ℕ} (h : Indep (x ∘ some) X) (hn : ¬ Indep x X) :
    ∃ P, Condition (X + X * X) P ∧ aeval x P = 0 ∧ aeval x (pderiv none P) ≠ 0 := by
  classical
  simp only [Indep, not_forall] at hn
  obtain ⟨f, s, h0, hPolyBound⟩ := hn
  have e : ∀ k, U ((pderiv none)^[k] f) = Polynomial.derivative^[k] (U f) ∧ HasPermutationExpansion ((pderiv none)^[k] f) X (2 ^ (X + k * X)) :=
    fun k => by
      induction k with
      | zero => exact ⟨rfl, by simpa using s⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_none_eq_derivative2, ih.1]
        exact ⟨rfl, ((PolynomialCoefficientEstimates.hStep16 _ _ _ _ none).1 ih.2).mono le_rfl (le_of_eq (by ring))⟩
  have top : aeval x ((pderiv none)^[(U f).natDegree] f) ≠ 0 := by
    rw [aeval_eq_eval_option, (e _).1, Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_iterate_derivative _ _).trans_eq
      (Nat.sub_self _)), Polynomial.eval₂_C, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, map_mul, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun a =>
      Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 hPolyBound) (h _ (coeff_bound_option s _) a)
  have ex : ∃ k, aeval x ((pderiv none)^[k] f) ≠ 0 := ⟨_, top⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => Nat.find_spec ex (by rw [a]; exact h0)
  have l := (Nat.find_min' ex top).trans (pi_mul_U s)
  refine ⟨_, (e k).2.mono (Nat.le_add_right _ _) (pow_le_pow_right₀ one_le_two (Nat.add_le_add_left
    (Nat.mul_le_mul_right X (by omega)) X)), not_not.1 (Nat.find_min ex (by omega)), ?_⟩
  have := Nat.find_spec ex
  rwa [hk, Function.iterate_succ_apply'] at this

variable [CharZero F] [Fintype ι] {z : ι → F} {X Z : ℕ}

omit [Fintype ι] in
theorem exists_local_chart [Fintype σ] (h : Stab X Z z) (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X)
    (hm : ∀ j, ¬ Indep (z ∘ extendIndex I j) X) : ∃ P, LocalAlgebraicChart (X + X * X) Z z I P := by
  have : ∀ j, ∃ P, (Condition (X + X * X) P ∧ aeval (z ∘ extendIndex I j) P = 0 ∧ aeval (z ∘ extendIndex I j) (pderiv none P) ≠ 0) ∧
      ∀ s, I s = j → P = MvPolynomial.X none - MvPolynomial.X (some s) := fun j => by
    classical
    by_cases a : ∃ s, I s = j
    · obtain ⟨s, rfl⟩ := a
      exact ⟨_, ⟨(bounded_X_sub_X2 none (some s)).mono (by omega), by simp [extendIndex], by simp⟩, fun s' e => by rw [injective_of_indep hI l e]⟩
    · exact (exists_relation_with_pderiv_ne_zero (x := z ∘ extendIndex I j) hI (hm j)).imp fun P b => ⟨b, fun s e => absurd ⟨s, e⟩ a⟩
  choose P a b using this
  exact ⟨P, h σ I hI, fun j => (a j).1, fun j => (a j).2.1, fun j => (a j).2.2, fun s => b _ s rfl⟩

omit [CharZero F] in
theorem ext (l : 1 ≤ X) {I : σ → ι} (hI : Indep (z ∘ I) X) : ∃ (n : ℕ) (J : Fin n → ι),
    Indep (z ∘ Sum.elim J I) X ∧ ∀ j, ¬ Indep (z ∘ extendIndex (Sum.elim J I) j) X := by
  have hIndepSizesBdd : BddAbove {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fintype.card ι, fun n ⟨J, h⟩ => by
    simpa using Fintype.card_le_of_injective _ ((injective_of_indep h l).comp Sum.inl_injective)⟩
  have ne : 0 ∈ {n | ∃ J : Fin n → ι, Indep (z ∘ Sum.elim J I) X} := ⟨Fin.elim0, by
    convert indep_comp_injective hI (Equiv.emptySum (Fin 0) σ).injective using 1
    exact funext (Sum.rec (fun i => i.elim0) fun _ => rfl)⟩
  obtain ⟨J, hMaxIndep⟩ := Nat.sSup_mem ⟨0, ne⟩ hIndepSizesBdd
  refine ⟨_, J, hMaxIndep, fun j h => Nat.not_succ_le_self _ (le_csSup hIndepSizesBdd ⟨Fin.cons j J, ?_⟩)⟩
  convert indep_comp_injective h (e := Sum.elim (Fin.cases none (some ∘ .inl)) (some ∘ .inr))
    (Function.LeftInverse.injective (g := fun o => o.elim (.inl 0) (Sum.map Fin.succ id))
      (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)) using 1
  exact funext (Sum.rec (Fin.cases rfl fun _ => rfl) fun _ => rfl)

theorem exists_compatible_local_charts [Fintype γ] (h : Stab X Z z) (l : 1 ≤ X) (l' : X ≤ Z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι)
    (I : Fin n → γ) (P : _) (Q : _), LocalAlgebraicChart (X + X * X) Z z (Sum.elim J (c ∘ I)) P ∧ LocalAlgebraicChart (X + X * X) Z (z ∘ c) I Q := by
  obtain ⟨n, I, a, b⟩ := ext (z := z ∘ c) (I := Empty.elim) l fun f _ e => by
    rw [eq_C_of_isEmpty f] at e ⊢
    simpa using e
  obtain ⟨Q, hQ⟩ := exists_local_chart (h.comp c) l (I := I) (indep_congr (indep_comp_injective a Sum.inl_injective) fun _ => rfl) fun j e => b j
    (indep_congr (indep_comp_injective e (Option.map_injective (Equiv.sumEmpty (Fin n) Empty).injective))
      (Option.rec rfl (Sum.rec (fun _ => rfl) fun i => i.elim)))
  obtain ⟨ρ, J, a, b⟩ := ext (z := z) (I := c ∘ I) l (indep_congr (indep_mono2 hQ.ind l') fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_local_chart h l a b
  exact ⟨ρ, n, J, I, P, Q, hP, hQ⟩

omit [CharZero F] in
theorem derivative_rename_option [Fintype σ] (v : ι → F) (I : σ → ι) (j : ι) (f : MvPolynomial (Option σ) ℤ) :
    coordWeight z v (rename (extendIndex I j) f) = v j * aeval (z ∘ extendIndex I j) (pderiv none f) +
      ∑ s, v (I s) * aeval (z ∘ extendIndex I j) (pderiv (some s) f) := by
  rw [derivative_rename, coordWeight, Fintype.sum_option]; rfl

omit [CharZero F] in
theorem LocalAlgebraicChart.model_hom_ext_of_projection [Fintype σ] {I : σ → ι} {P} (h : LocalAlgebraicChart X Z z I P) {v : ι → F} (hWitness : v ∈ tangentSpace3 X z) (h0 : v ∘ I = 0) : v = 0 :=
  funext fun j => by
    have := hWitness _ (rename6 (h.sz j) (extendIndex I j)) (by rw [aeval_rename, h.root])
    rw [derivative_rename_option, Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (show v (I s) = 0 from congrFun h0 s) _, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.sep j)

end ZilberPink3.matrixTracedHeight
