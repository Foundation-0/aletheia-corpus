/- Reading edition
Collects lemmas on algebraicity from vanishing relations, monomial expansions, homogeneous
relations along lines and integer equations for cut out sets, and assembles a
specialization result preserving bounded integer relations.
-/

import P.MixedShimura.A.AlgebraicClosureAndBoundedPolynomials

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem isAlgebraic_of_vanish_nonvanish {κ : Type} {K : Subfield ℂ} {f : (Option κ → ℂ) → ℂ} (h : IsPolynomialOver K f) {x : κ → ℂ} (hx : ∀ i, x i ∈ K) {y t : ℂ}
    (h0 : f (fun o => o.elim y x) = 0) (h1 : f (fun o => o.elim t x) ≠ 0) : IsAlgebraic K y := by
  obtain ⟨_, o, e⟩ := h
  obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 o
  let u : Option κ → Polynomial K := fun o => o.elim Polynomial.X fun i => Polynomial.C ⟨x i, hx i⟩
  have ev : ∀ t : ℂ, Polynomial.aeval t (aeval u Q) = f fun o => o.elim t x := fun t => by
    rw [e, eval_map, ← AlgHom.comp_apply, comp_aeval, aeval_def]
    congr 1
    ext (_ | i) <;> simp [u]; rfl
  exact ⟨aeval u Q, fun z => h1 (by rw [← ev, z, map_zero]), (ev y).trans h0⟩
theorem definedOver_pow {σ : Type} {K : Subfield ℂ} {f : (σ → ℂ) → ℂ} (h : IsPolynomialOver K f) (n : ℕ) : IsPolynomialOver K fun x => f x ^ n := by
  simpa using IsPolynomialOver.abelianProd (Finset.range n) fun _ => h
theorem exists_monomial_expansion6 {κ : Type} [Fintype κ] [DecidableEq κ] {δ : ℕ} {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ δ) :
    ∃ a : (κ → Fin (δ + 1)) → ℂ, ∀ x, eval x P = ∑ m, a m * ∏ i, x i ^ (m i : ℕ) := by
  choose k k1_2 k2 using fun i : Fin (P.totalDegree + 1) => (⟨i, Nat.le_of_lt_succ i.2 |>.trans h,
    homogeneousComponent_isHomogeneous i P⟩ : ∃ k ≤ δ, (homogeneousComponent i P).IsHomogeneous k)
  refine ⟨fun m => ∑ i : Fin (P.totalDegree + 1), (homogeneousComponent i P).coeff
    (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)), fun x => ?_⟩
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum, Finset.sum_range]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => ZilberPink3.ProjectiveTransfer.aeval_eq_sum_box_of_homogeneous (k2 i) (k1_2 i) x
theorem exists_homogeneous_on_line {σ : Type} {Z : ℕ} {f : MvPolynomial σ ℤ} (hAtZero3 : f ≠ 0) (b : BoundedWittIndex Z f) {u : σ → ℂ}
    (h : ∀ t : ℂ, aeval (t • u) f = 0) (s : ℂ) : ∃ f : MvPolynomial σ ℤ, f ≠ 0 ∧ BoundedWittIndex Z f ∧ (∃ k, f.IsHomogeneous k) ∧
      aeval (s • u) f = 0 := by
  classical
  have hs : ∀ (k : ℕ) (t : ℂ), aeval (t • u) (homogeneousComponent k f) = t ^ k * aeval u (homogeneousComponent k f) :=
    fun k t => by rw [← eval_map_int_cast_eq_aeval2, ← eval_map_int_cast_eq_aeval2, toFiltration_smul2 ((homogeneousComponent_isHomogeneous k f).map _)]
  obtain ⟨k, k1_2, k2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent f).trans_ne hAtZero3)
  have z : (∑ i ∈ Finset.range (f.totalDegree + 1), Polynomial.monomial i (aeval u (homogeneousComponent i f))) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← h t]
      conv_rhs => rw [← sum_homogeneousComponent f, map_sum]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_monomial, hs, mul_comm]
  have z' := congrArg (Polynomial.coeff · k) z
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', k1_2, if_true,
    Polynomial.coeff_zero] at z'
  refine ⟨_, k2, ⟨(homogeneousComponent_isHomogeneous k f).totalDegree_le.trans
    ((Nat.le_of_lt_succ (Finset.mem_range.1 k1_2)).trans b.1), fun m => ?_⟩, ⟨k, homogeneousComponent_isHomogeneous k f⟩,
    by rw [hs, z', mul_zero]⟩
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [b.2 m, by rw [abs_zero]; positivity]

section
variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ}
theorem exists_int_equations_of_cut_out {V : Set A} {δ R : ℕ} (h : IsCutOutByHomogeneousEquations Y θ Set.univ δ V) (h1 : δ + 1 ≤ R) (h2 : (δ + 1) ^ Fintype.card κ ≤ R) :
    ∃ μ ≤ R * R, ∃ (n : ℕ) (e : Fin n → κ) (a : Fin μ → ℂ) (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin n) ℤ)),
      (∀ F ∈ 𝒢, HasPermutationExpansion F R (2 ^ R)) ∧ ∀ T ∈ Y, ∀ x, NonzeroScalarProportional (θ T) x →
        (T ∈ V ↔ ∀ F ∈ 𝒢, aeval (Sum.elim a fun i => x (e i)) F = 0) := by
  classical
  obtain ⟨𝒢, g1, rfl⟩ := h
  obtain ⟨μ, m1, a, 𝒢', hGSpec, -, hGBound⟩ := ZilberPink3.ProjectiveTransfer.exists_bounded_coefficient_presentation (Fintype.equivFin κ).symm 𝒢 (fun P h => (g1 P h).1) h1 h2
  refine ⟨μ, m1.trans (Nat.mul_le_mul h2 h2), _, _, a, 𝒢', fun F h => (hGSpec F h).1, fun T t x ⟨s, s0, hsMem⟩ =>
    ((and_iff_right t).trans (forall₂_congr fun P h => ?_)).trans (hGBound x).symm⟩
  obtain ⟨k, -, y⟩ := (g1 P h).1
  change _ ↔ eval x P = 0
  simp [hsMem, toFiltration_smul2 y, s0]
end

theorem theta_const_pow_eq_one {M : ℕ} (hM : 0 < M) : Special2.seq2 M ^ (8 * M ^ 2) = 1 := by
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Special2.seq2, ← ex_nat_mul2, show ((8 * M ^ 2 : ℕ) : ℂ) * (1 / (8 * M ^ 2)) = 1 by push_cast; field_simp, ex, mul_one]
  exact Complex.exp_two_pi_mul_I
def intStep {α₀ α β : Type} {j M : ℕ} (c : PreservesUpper g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) (p : Fin j → CoordinateFamily (g + r)) :
    (α₀ ⊕ α) ⊕ β ⊕ Fin j × PreservesUpper g r M → ℂ := Sum.elim (Sum.elim a₀ a) (Sum.elim b fun x => F.embed2 (co M) c (p x.1) x.2)
theorem exists_lift_preserving_relations (hRelation3 : BoundedRelationPrimeExtension) (hStepAux5 : F.GenericPointOverCountable) {α₀ α β : Type} [Fintype α₀] [Fintype α] [Fintype β] {R j M : ℕ} (hRBound19 : GrowthBounds.ScaleAtLeast65536 R)
    (hM : 0 < M) (blockSumEmbedding : ThetaFamilyStructure g r M (admissibleFamilies g M)) (eq : hasEliminationPolynomials g r M R) (c0 : 8 * M ^ 2 ≤ R) (c1 : Fintype.card (α₀ ⊕ α) ≤ R)
    (c2 : Fintype.card β + j * Fintype.card (PreservesUpper g r M) + 1 ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (c : PreservesUpper g r M) (a₀ : α₀ → ℂ) (a : α → ℂ) (b : β → ℂ) {p : Fin j → CoordinateFamily (g + r)}
    (hp : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M (p i) c ≠ 0) : (∃ f : MvPolynomial (α₀ ⊕ α) ℤ, HasPermutationExpansion f (E 2 R) (2 ^ E 2 R) ∧
      aeval (Sum.elim a₀ a) f = 0 ∧ ∃ y, aeval (Sum.elim a₀ y) f ≠ 0) ∨ ∃ a' b' p', AlgebraicIndependent K a' ∧
      (∀ i, p' i ∈ siegelBlockMatrices g r ∧ co M (p' i) c ≠ 0) ∧ (∀ f, HasBoundedIntegerCoefficients R f → f (intStep c a₀ a b p) = 0 → f (intStep c a₀ a' b' p') = 0) ∧
      ∀ f, IsPolynomialOver K f → f (intStep c a₀ a' b' p') = 0 → f (intStep c a₀ a b p) = 0 := by
  refine (exists_specialization_preserving_relations2 hRelation3 hStepAux5 hRBound19 c1 (β := Option (β ⊕ Fin j × PreservesUpper g r M)) (by simpa using c2) K a₀ a
    fun o => o.elim (Special2.seq2 M) (Sum.elim b fun x => F.embed2 (co M) c (p x.1) x.2)).imp_right ?_
  rintro ⟨a', b', h1, h2, h3⟩
  have hOneLeR : 1 ≤ R := le_trans (by norm_num) hRBound19
  have hRootOfUnity : b' none ^ (8 * M ^ 2) - 1 = 0 := h2 _ (HasBoundedIntegerCoefficients.sub2 (((IsUnitHeightPolyFun.coord3 (Sum.inr none)).pow _).mono c0)
    (IsUnitHeightPolyFun.one2.mono (Nat.zero_le _)) hOneLeR) (sub_eq_zero.2 (theta_const_pow_eq_one hM))
  have hConstEq : Special2.seq2 M - b' none = 0 := h3 _ ((IsPolynomialOver.coord3 (Sum.inr none)).sub2 (IsPolynomialOver.const (algebraic_numbers_le_alg_closed K (mem_algebraic_numbers_iff.2
    (IsAlgebraic.of_pow (by positivity : 0 < 8 * M ^ 2) (by rw [sub_eq_zero.1 hRootOfUnity]; exact isAlgebraic_one)))))) (sub_self _)
  obtain ⟨𝓔, e1, e2⟩ := eq c
  choose p' p1 p2 hStep16 using fun i => e2 (fun k => b' (some (Sum.inr (i, k)))) (fun f hf => by
    have key := h2 _ (HasBoundedIntegerCoefficients.comp (d := 1) (e1 f hf).1 (σ := (α₀ ⊕ α) ⊕ Option (β ⊕ Fin j × PreservesUpper g r M))
      (e := fun x o => o.elim (x (Sum.inr none)) fun k => x (Sum.inr (some (Sum.inr (i, k)))))
      (fun o => by cases o <;> exact IsUnitHeightPolyFun.coord3 _) (by omega) le_rfl)
    simp only [Sum.elim_inr, Option.elim_none, Option.elim_some, ← sub_eq_zero.1 hConstEq] at key
    exact key ((e1 f hf).2 _ (hp i).1 (hp i).2)) (by
    obtain ⟨⟨U, u1, hUSpec⟩, hOffSpec⟩ := blockSumEmbedding.off _ (hp i).1
    have nz : ∀ k, co M (p i) k ≠ 0 → b' (some (Sum.inr (i, k))) ≠ 0 := fun k h z =>
      div_ne_zero h (hp i).2 (h3 _ (IsPolynomialOver.coord3 (Sum.inr (some (Sum.inr (i, k))))) z)
    exact ⟨⟨U, u1, Finset.prod_ne_zero_iff.2 fun x hx => nz _ (Finset.prod_ne_zero_iff.1 hUSpec x hx)⟩,
      fun o => (hOffSpec o).imp fun x => nz _⟩)
  have s1 : intStep c a₀ a' (fun i => b' (some (Sum.inl i))) p' = fun i => Sum.elim (Sum.elim a₀ a') b' (Sum.map id some i) := by
    ext (i | i | i)
    exacts [rfl, rfl, congrFun (hStep16 i.1) i.2]
  have s2 : intStep c a₀ a b p = fun i => Sum.elim (Sum.elim a₀ a) (fun o : Option _ => o.elim (Special2.seq2 M)
      (Sum.elim b fun x : Fin j × PreservesUpper g r M => F.embed2 (co M) c (p x.1) x.2)) (Sum.map id some i) := by
    ext (i | i) <;> rfl
  refine ⟨a', fun i => b' (some (Sum.inl i)), p', h1, fun i => ⟨p1 i, p2 i⟩, fun f hf => ?_, fun f hf => ?_⟩ <;> rw [s1, s2]
  exacts [h2 _ (hf.comp_reindex2 (Sum.map id some)), h3 _ (definedOver_reindex hf (Sum.map id some))]
end MixedShimura2.periodMatrix3
