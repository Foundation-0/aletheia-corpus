/- Reading edition
Shows that ideals in a Lie algebra with nondegenerate Killing form are complemented, using
diagonalizable ad-operators. It obtains semisimple parts of elements over algebraically
closed fields and rational twists of diagonalizable elements.
-/

import P.PureShimura.W.WeightGradingAndKillingForm

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A.K
open Matrix PureShimura2.L Module Polynomial
open PureShimura2.GeometricPointStabilizers (centralizerSet wt integerAdjointEigenspaceSum lieNormalizer SupportingConsequences center2 IsOptimalLieSubalgebra ReductionDataExists CharpolyMatchesInCentralizer)
open Algebra (adjoin)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {A M N : SquareMatrix n K} {V W I subalg : centralizerSet n K} {a b c s h u v w x y z : Vec2 n K}
  {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
variable (L I) in
def IsAdStable : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem mem_normalizer_iff4 : x ∈ lieNormalizer L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [lieNormalizer, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm x, neg_mem_iff]
omit [CharZero K] in
theorem normalizer_eq_top_iff_ideal : lieNormalizer L I = ⊤ ↔ IsAdStable L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => mem_normalizer_iff4)
omit [CharZero K] in
theorem IsAdStable.r (i : IsAdStable L I) (m : x ∈ I) (y : Vec2 n K) : ad L K x *ᵥ y ∈ I := by rw [ad_mul_vec_antisymm]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem exists_scaled_trace_projection (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, killingForm2 L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, killingForm2 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, hLeMul3⟩ := exists_killing_orthogonal_projection V nd z
  refine ⟨u, u1, fun w d => ⟨hLeMul3 w d, nd _ (by rw [ad_sub, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [ad_mul_vec_antisymm, map_neg, LinearMap.neg_apply, killingForm_ad_skew2, neg_neg]
  exact hLeMul3 _ (s w d x f)
variable (L I a) in
def adjoinCentralizer : centralizerSet n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (adLinear L K)
include hIndexJ
theorem exists_eq_ad_of_derivation (d : extendedDegree A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  exists_ad_of_derivation hIndexJ (d (LinearMap.eqLocus (adLinear L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ adLinear L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : extendedDegree (ad L K s)) (f : K →+ K) : ∃ t, ActsByFunctionOnEigen (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := exists_mem_adjoin_eigen_action (ad L K s) f
  obtain ⟨t, rfl⟩ := exists_eq_ad_of_derivation hIndexJ d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [base_scale_input, g, g', ad_smul, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', ad_smul, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem exists_rational_semisimple_twist (d : extendedDegree (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : Vec2 n K), k ≠ 0 ∧ integerAdjointEigenspaceSum L t = ⊤ ∧ ActsByFunctionOnEigen (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, hK6⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep hIndexJ d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero hK6, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, mem_spectrum_iff_exists_eigenvector2.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact mem_fullWeight_iff.2 (mem_weightSum_of_eigen (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem basisEq {m : ℕ} (e : Basis (Fin m) K (Vec2 n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  ad_injective hIndexJ (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := bracketBilin L x) (f₂ := bracketBilin L y) k)))
theorem eq_zero_of_killing_adjoin (d : extendedDegree (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → killingForm2 L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.right_independent_of_basis_change
  refine basisEq hIndexJ e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, ad_zero, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep hIndexJ d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((trace_eq_sum_eigenvalues3 e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((killing_eq_trace_ad_mul s u).symm.trans (k u (d.mem_hom_iff_intertwines g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem mem_of_split_adjoin (d : extendedDegree (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → integerAdjointEigenspaceSum L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.right_independent_of_basis_change
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (bracketBilin L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((mem_span_iff_functionals
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, huMem, g, g'⟩ := exists_rational_semisimple_twist hIndexJ d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.mem_hom_iff_intertwines g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [ad_smul, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 huMem)]⟩)
  rwa [basisEq hIndexJ e fun i => (f i).trans (congrFun g' i).symm]
theorem reg2 (d : extendedDegree (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ integerAdjointEigenspaceSum L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, hK6, f, g⟩ := exists_rational_semisimple_twist hIndexJ d φ
  obtain ⟨M, -, l⟩ := exists_mem_adjoin_eigen_action (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.mem_hom_iff_intertwines g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 hK6) (Rat.cast_ne_zero.2 (e ⟨μ, mem_spectrum_iff_exists_eigenvector2.2 ⟨v, v0, o⟩, m0⟩)))]
theorem exists_jordan_semisimple_part [IsAlgClosed K] (b : Vec2 n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ extendedDegree (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, mulVec_eq_zero_of_det_ne_zero⟩ : ∃ S ∈ adjoin K {ad L K b}, extendedDegree S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, diagonalizable_of_isSemisimple (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at mulVec_eq_zero_of_det_ne_zero
  have hEigenCommute : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, rho_inv_mul_rho⟩ := s2.inv2 (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, mulVec_eq_zero_of_det_ne_zero⟩).isUnit_one_add
    have hCommuteSub := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, ad_zero, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := base_scale_input (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, ad_add, ad_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, hCommuteSub, ← mulVec_mulVec, ← rho_inv_mul_rho, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (hEigenCommute μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (hEigenCommute ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := exists_eq_ad_of_derivation hIndexJ s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [mulVec_eq_zero_of_det_ne_zero, zero_mulVec]) (by rw [mulVec_eq_zero_of_det_ne_zero, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, ad_smul, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [ad_sub, e, add_sub_cancel_right, mulVec_eq_zero_of_det_ne_zero]⟩

variable (i : IsAdStable L I)
include i
theorem eq_zero_of_central_in_ideal (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := eq_zero_of_killing_eq_zero hIndexJ fun z => (killing_eq_trace_ad_mul w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem killing_nondegenerate_on_ideal : ∀ w ∈ I, (∀ y ∈ I, killingForm2 L w y = 0) → w = 0 := fun _ m e => eq_zero_of_central_in_ideal hIndexJ i m fun y f => ad_swap_eq_zero (eq_zero_of_killing_eq_zero hIndexJ fun z => by
  rw [killingForm_ad_skew2, e _ (i.r f z), neg_zero])
theorem exists_ideal_projection (z : Vec2 n K) : ∃ u ∈ I, ∀ w ∈ I, killingForm2 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  exists_scaled_trace_projection (fun x _ => i x) (killing_nondegenerate_on_ideal hIndexJ i) (i z)
theorem mem_of_ad_mem_adjoin (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, hLeMul3⟩ := exists_ideal_projection hIndexJ i s
  rwa [sub_eq_zero.1 (eq_zero_of_ad_eq_zero hIndexJ (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := exists_ideal_projection hIndexJ i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (hLeMul3 v v1).2, ad_sub, sub_mulVec, ad_eq_zero_of_mem_adjoin hIndexJ e (ad_swap_eq_zero (v2 b m).2),
    ad_swap_eq_zero (v2 u u1).2, sub_self, add_zero]
variable (d : extendedDegree (ad L K a))
include d
theorem eq_zero_of_killing_orth_centralizer (m : s ∈ adjoinCentralizer L I a) (e : ∀ t ∈ adjoinCentralizer L I a, killingForm2 L s t = 0) : s = 0 :=
  eq_zero_of_killing_adjoin hIndexJ (d.of_dist_le2 m.2) fun t f => e t ⟨mem_of_ad_mem_adjoin hIndexJ i m.1 f, mem_adjoin_trans m.2 f⟩
variable [IsAlgClosed K] (le : subalg ≤ I) (haMem14 : a ∈ subalg)
  (hMaxSpectrum : ∀ b ∈ subalg, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le haMem14 hMaxSpectrum
theorem exists_mem_adjoinCentralizer_isNilpotent_ad_sub (m : b ∈ subalg) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ adjoinCentralizer L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := exists_jordan_semisimple_part hIndexJ b
  refine ⟨s, ⟨mem_of_ad_mem_adjoin hIndexJ i (le m) s1, ?_⟩, mulVec_eq_zero_of_det_ne_zero⟩
  have hSemisimple := ad_eq_zero_of_mem_adjoin hIndexJ s1 (ad_swap_eq_zero e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [base_scale_input, ad_swap_eq_zero hSemisimple, ad_zero, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have hFiniteSpec : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨mem_spectrum_iff_exists_eigenvector2.2 ⟨v, f, g.1⟩, mem_spectrum_iff_exists_eigenvector2.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (hFiniteSpec.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) hFiniteSpec).infinite_compl.nonempty
  have hCombination := (sameCharpoly_of_nilpotent_commuting hIndexJ (x := a + τ • s) (y := a + τ • b) (by
    simp only [ad_add, ad_smul, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_mulVec_self, e, hSemisimple, ad_eq_zero_of_mem_adjoin hIndexJ s1 (ad_mulVec_self b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, ad_smul]; exact mulVec_eq_zero_of_det_ne_zero.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le hFiniteSpec).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, hCombination, ← mem_spectrum_iff_isRoot_charpoly]
      exact mem_spectrum_iff_exists_eigenvector2.2 ⟨v, f, by rw [ad_add, ad_smul, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((hMaxSpectrum _ (add_mem haMem14 (subalg.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, hwMem, f⟩ := mem_spectrum_iff_exists_eigenvector2.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := exists_eigenvector_in_invariant (st μ) (End.mem_eigenspace_iff.2 f) hwMem
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (hFiniteSpec.image _))))) hFiniteSpec
  refine d.mem_hom_iff_intertwines (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := exists_eigenvector_in_invariant (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.inv2 ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem exists_semisimple_component (st : ∀ y ∈ subalg, ad L K a *ᵥ y ∈ subalg) : ∀ b ∈ subalg ⊔ adjoinCentralizer L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ adjoinCentralizer L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ subalg ⊔ adjoinCentralizer L I a, killingForm2 L y (b - s) = 0 := by
  have ta : ∀ s ∈ adjoinCentralizer L I a, ad L K a *ᵥ s = 0 := fun s m => ad_swap_eq_zero (ad_eq_zero_of_mem_adjoin hIndexJ m.2 (ad_mulVec_self a))
  have c1 : ∀ b ∈ subalg ⊔ adjoinCentralizer L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ adjoinCentralizer L I a, (b - s ∈ subalg ⊔ adjoinCentralizer L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := exists_mem_adjoinCentralizer_isNilpotent_ad_sub hIndexJ i d le haMem14 hMaxSpectrum f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ adjoinCentralizer L I a, killingForm2 L t x = 0 := fun x e k t m =>
    killing_eq_zero_of_nilpotent (ad_eq_zero_of_mem_adjoin hIndexJ m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, mulVec_eq_zero_of_det_ne_zero⟩, hsSpec⟩ := c1 b m e
  refine ⟨s, s1, hsSpec, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, rho_inv_mul_rho⟩ := d.exists_iterated_contraction
  have st' : ∀ y ∈ subalg ⊔ adjoinCentralizer L I a, ad L K a *ᵥ y ∈ subalg ⊔ adjoinCentralizer L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, htEq⟩, htSpec⟩ := c1 _ (sub_mem f (diagonal_equalizer_stable m1 st' _ (st' y f))) (rho_inv_mul_rho y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, huEq⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, htEq, mulVec_eq_zero_of_det_ne_zero, add_zero])
  obtain rfl := eq_zero_of_killing_orth_centralizer hIndexJ i d u1 fun v g => by
    have := c2 _ huEq u4 v g
    rwa [map_sub, map_add, c2 z htEq htSpec v g, c2 x mulVec_eq_zero_of_det_ne_zero hsSpec v g, add_zero, zero_sub, neg_eq_zero, killing_symm2] at this
  have := killing_eq_zero_of_nilpotent (ad_mulVec_self _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, killing_eq_zero_of_nilpotent (ad_mulVec_self _) htSpec, killing_eq_zero_of_nilpotent (ad_mulVec_self _) hsSpec, killing_symm2 x z, (rho_inv_mul_rho y).2, killingForm_ad_skew2, mulVec_eq_zero_of_det_ne_zero,
    c2 x mulVec_eq_zero_of_det_ne_zero hsSpec t t1, map_zero] at this ⊢
  linear_combination this / 2

end PureShimura2.LT.A.K
