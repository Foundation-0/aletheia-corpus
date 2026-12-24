/- Reading edition
Builds bounded tower data for finite sets of algebraic values by induction on
transcendence degree, using a normalization step and explicit iterated bounds, then
derives the monotone tower statement.
-/

import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.PureShimura.V.ValuationOrderBranchWitness

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura2.H.IsNoetherNormal
open Siegel2.FrobeniusProjectiveFiltration PureShimura2.N PureShimuraBounds2.EffectiveResidueSeparation
open GrowthBounds (E le_E E_comp E_mono_index ScaleAtLeast65536)
attribute [local irreducible] GrowthBounds.E
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {n X Y : ℕ}

def BoundedPresentation3 (x : Fin n → K) (Φ : Finset K) (Y : ℕ) : Prop := ∃ (Ψ B : Finset K) (N A : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧
  (0 < A ∧ N ≤ Y ∧ A ≤ Y ∧ Ψ.card ≤ Y) ∧ (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ Condition x ψ Y) ∧ (∀ b ∈ B, Condition x b Y) ∧
    ∀ a, ∃ t, AuxiliaryBounds x Ψ B N a t ∧ ∀ i, Condition t (A * x i) Y
section
open Polynomial
theorem exists_bounded_conjugate_set {x : Fin n → K} {φ : K} (h : Condition x φ X) : ∃ s : Finset K, s.card ≤ X ∧ (∀ r ∈ s, Condition x r X) ∧
    ∀ (L : Type) [Field L] (j : K →+* L) (ι : L ≃+* L), (∀ i, ι (j (x i)) = j (x i)) → ∃ r ∈ s, j r = ι (j φ) := by
  classical
  obtain ⟨P, hP2, e⟩ := h
  have p0 := (hP2.1.map (intPolyEval x)).ne_zero
  obtain ⟨s, s1, s2⟩ := exists_finite_root_set hP2 x
  refine ⟨s, s1, fun r hr => ⟨P, hP2, (s2 r).1 hr⟩, fun L _ j ι hι => ?_⟩
  have z : ((P.map (intPolyEval x)).map j).IsRoot (ι (j φ)) := by
    have := congrArg ((ι : L →+* L).comp j) e
    rwa [hom_eval₂, map_zero, show ((ι : L →+* L).comp j).comp (intPolyEval x) = j.comp (intPolyEval x) from RingHom.ext
      (aeval_mem (((ι : L →+* L).comp j).eqLocus j) hι), ← eval_map, ← Polynomial.map_map] at this
  obtain ⟨r, hr⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot p0 z
  exact ⟨r, (s2 r).2 ((eval_map _ _).symm.trans ((isRoot_map_iff j.injective).1 (hr ▸ z))), hr⟩

theorem normalization_step_bounded {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x) {F : MvPolynomial (Fin (n + 1)) ℤ} (hFirstFamily : F ≠ 0) (hX : ScaleAtLeast65536 X)
    (hSuccLe4 : n + 1 ≤ X) (hF : Height3.productCoeff F X) : ∃ (x' : Fin n → K) (P : Finset K) (y : K) (N : ℕ) (S : Multiset K) (μ : ℕ) (ν : ℤ) (k : ℕ), 0 < N ∧
      (N ≤ E 5 X ∧ P.card ≤ E 5 X ∧ ∀ i, Condition (fun o : Option (Fin n) => o.elim y x') (μ * x i) (E 5 X)) ∧
      (∀ i, Condition x (x' i) (E 5 X)) ∧ Condition x y (E 5 X) ∧ y ∈ P ∧ (∀ p ∈ P, p ≠ 0 ∧ Condition x' (p - y) (E 5 X)) ∧
      (∀ A : Subring K, (∀ i, x' i ∈ A) → y ∈ A → (N : K)⁻¹ ∈ A → ∀ i, x i ∈ A) ∧ (∀ p ∈ S, p ∈ P) ∧ μ ∣ N ∧ ν ∣ N ∧
      (μ : ℤ) ^ k * intPolyEval x F = ν * S.prod := by
  classical
  obtain ⟨c, ν, Q, hCSpec, hc, hd, dX, hl, hQ, ev⟩ := Height3.exists_bounded_shear_poly PolynomialCoefficientEstimates.weight_polynomial_matrix_bound everyAtom.shear_to_monic_leading_term hFirstFamily hF
  replace ev := ev K (fun i => x i - c i * (x 0 / c 0)) (x 0 / c 0)
  simp only [sub_add_cancel] at ev
  have c0 : (c 0 : K) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  replace hQ : ∀ k, Height3.productCoeff (Q.coeff k) (E 1 X) := fun k => Height3.permutation_expansion_mono (hQ k) (tower_bound_of_le hX)
  have h1 := hX.E 1
  have h2 := h1.E 1
  have h3 := h2.E 1
  have l1 := le_E 1 X
  have routing_lower_bound := le_E 1 (E 1 X)
  have exists_singleton_norm_lower_bound := le_E 1 (E 1 (E 1 X))
  have hIterateLeFive : E 1 (E 1 (E 1 (E 1 (E 1 X)))) ≤ E 5 X := by simp only [E_comp]; rfl
  have hTripleLeFive : E 1 (E 1 (E 1 X)) ≤ E 5 X := ((le_E 1 _).trans (le_E 1 _)).trans hIterateLeFive
  have hCBound : ∀ i, c i ≤ E 1 (E 1 X) := fun i => (le_trans (hc i).2 (tower_bound_of_le hX)).trans routing_lower_bound
  have hNuNatAbsBound : ν.natAbs ≤ E 1 (E 1 X) := le_trans (Height3.natAbs_le_of_const_polyBounded (hl ▸ hQ _)) (tower_bound_of_le h1)
  have c1 := hCBound 0
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, ∀ i, x' i = c 0 * x i.succ - c i.succ * x 0 := ⟨_, fun _ => rfl⟩
  have hw : ∀ i, Condition x' (c 0 * (x i - c i * (x 0 / c 0))) (E 1 (E 1 X)) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [mul_div_cancel₀ _ c0, sub_self, mul_zero]
      exact integral_zero2 h2
    · rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ c0, ← hx']
      exact integral_generator h2 i
  have lc : intPolyEval (fun i => x i - c i * (x 0 / c 0)) Q.leadingCoeff = ν := by rw [leadingCoeff, hd, hl, eq_intCast, map_intCast]
  have hr : ∀ ρ ∈ (Q.map (intPolyEval fun i => x i - c i * (x 0 / c 0))).roots,
      Condition x' (c 0 ^ Height3.scaledRootBound (E 1 (E 1 X)) * (ν * ρ)) (E 1 (E 1 (E 1 X))) := fun ρ h => bounded_algebraic_relation _ _ K x' _ _ _ _ h2 (by rw [Fintype.card_fin]; omega)
    (hc 0).1 c1 hw (lc ▸ lead h1 (by omega) hQ ((eval_map _ ρ).symm.trans (isRoot_of_mem_roots h)))
  have hRootsCardBound := (card_roots' (Q.map (intPolyEval fun i => x i - c i * (x 0 / c 0)))).trans (natDegree_map_le.trans (hd.le.trans dX))
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots, leadingCoeff_map_of_leadingCoeff_ne_zero _
    (lc ▸ Int.cast_ne_zero.2 hCSpec), lc] at ev
  generalize (Q.map (intPolyEval fun i => x i - c i * (x 0 / c 0))).roots = Z at hr ev hRootsCardBound
  obtain ⟨M, hMEq10⟩ : ∃ M, M = c 0 ^ Height3.scaledRootBound (E 1 (E 1 X)) * (ν * ν).natAbs := ⟨_, rfl⟩
  have M0 : 0 < M := hMEq10 ▸ mul_pos (pow_pos (hc 0).1 _) (Int.natAbs_pos.2 (mul_ne_zero hCSpec hCSpec))
  have MX : M * c 0 * ν.natAbs ≤ E 1 (E 1 (E 1 X)) := by rw [hMEq10, Int.natAbs_mul]; exact tower_bound_of_le h2
  have hMBound : M ≤ E 1 (E 1 (E 1 X)) := by rw [hMEq10, Int.natAbs_mul]; exact tower_bound_of_le h2
  have hM : (M : K) = c 0 ^ Height3.scaledRootBound (E 1 (E 1 X)) * (ν * ν) := by
    rw [hMEq10, Nat.cast_mul, Nat.cast_pow, ← Int.cast_natCast (Int.natAbs _), Int.natAbs_of_nonneg (mul_self_nonneg ν), Int.cast_mul]
  have ln : ∀ {τ : Type} [Fintype τ] {T : τ → K} {a b z : K} (u v : ℤ), Condition T a (E 1 (E 1 (E 1 X))) → Condition T b (E 1 (E 1 (E 1 X))) →
      u.natAbs ≤ E 1 (E 1 (E 1 X)) → v.natAbs ≤ E 1 (E 1 (E 1 X)) → z = u * a - v * b → Condition T z (E 5 X) :=
    fun u v a b c d e => e ▸ (a.ratio_scalar_descends h3 b u v c d).mono hIterateLeFive
  have m0 : (M : K) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hPos13 : 0 < M * c 0 * ν.natAbs := mul_pos (mul_pos M0 (hc 0).1) (Int.natAbs_pos.2 hCSpec)
  refine ⟨x', insert (M * x 0) (Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ)).toFinset, M * x 0, _,
    Z.map fun ρ => M * c 0 * (x 0 / c 0 - ρ), M * c 0, ν, Z.card, hPos13, ⟨MX.trans hTripleLeFive, (Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ ((Multiset.toFinset_card_le _).trans ((Multiset.card_map _ _).trans_le hRootsCardBound))).trans
        (le_trans (tower_bound_of_le (a := X + 1) hX) (by omega))), Fin.cases (ln (c 0) 0 (integral_generator h3 none) (integral_zero2 h3) (c1.trans exists_singleton_norm_lower_bound) (Nat.zero_le _)
          (by simp only [Option.elim]; push_cast; ring)) fun i => ln M (-c i.succ) (integral_generator h3 (some i)) (integral_generator h3 none) hMBound
            ((Int.natAbs_neg _).trans_le ((hCBound _).trans exists_singleton_norm_lower_bound)) (by simp only [Option.elim, hx']; push_cast; ring)⟩,
    fun i => ln (c 0) (c i.succ) (integral_generator h3 _) (integral_generator h3 _) (c1.trans exists_singleton_norm_lower_bound) ((hCBound _).trans exists_singleton_norm_lower_bound) (by rw [hx']; simp; rfl),
    ln M 0 (integral_generator h3 0) (integral_zero2 h3) hMBound (Nat.zero_le _) (by simp),
    Finset.mem_insert_self _ _, fun p hp => ?_, fun A a b d => ?_, fun p h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.2 h),
    dvd_mul_right _ _, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)), ?_⟩
  · obtain rfl | hp := Finset.mem_insert.1 hp
    · exact ⟨mul_ne_zero m0 (hx.ne_zero 0), by rw [sub_self]; exact integral_zero2 (hX.E 5)⟩
    obtain ⟨ρ, h, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toFinset.1 hp)
    refine ⟨mul_ne_zero (mul_ne_zero m0 c0) fun e => (has_small_quotient_adjoin hx).discriminant_ne_zero_of_adjoint hFirstFamily (ev.symm.trans (mul_eq_zero_of_right _
      (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨ρ, h, e⟩)))), ?_⟩
    refine ln 0 (c 0 * ν) (hr ρ h) (hr ρ h) (Nat.zero_le _) (by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact tower_bound_of_le h2) ?_
    rw [hM]
    push_cast
    field_simp
    ring
  · have x0 : x 0 ∈ A := inv_mul_cancel_left₀ m0 (x 0) ▸ mul_mem (inv_cast_mem_of_dvd d hPos13 ((dvd_mul_right _ _).mul_right _)) b
    refine Fin.cases x0 fun i => inv_mul_cancel_left₀ c0 (x i.succ) ▸ mul_mem (inv_cast_mem_of_dvd d hPos13 ((dvd_mul_left _ _).mul_right _)) ?_
    exact sub_add_cancel (c 0 * x i.succ) (c i.succ * x 0) ▸ add_mem (hx' i ▸ a i) (mul_mem (natCast_mem _ _) x0)
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, eval_hom_apply, ← ev]
    push_cast
    ring

end

theorem towerData_of_polynomial_data {x : Fin n → K} {Φ : Finset K} (hX : ScaleAtLeast65536 X) (l : E 1 (E 1 (E 1 X)) ≤ Y)
    (H : ∀ F, F ≠ 0 → Height3.productCoeff F (E 1 (E 1 X)) → BoundedPresentation3 x {intPolyEval x F} Y) (hCardLe60 : Φ.card ≤ X) (hΦ : ∀ φ ∈ Φ, φ ≠ 0 ∧ Condition x φ X) : BoundedPresentation3 x Φ (E 1 Y) := by
  classical
  choose! s s0 s1 s2 using fun φ (h : φ ∈ Φ) => exists_bounded_conjugate_set (hΦ φ h).2
  obtain ⟨F, hFirstFamily, hFSpec, hF'⟩ := exists_common_denominator8 (T := x) (hX.E 1) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ)) ((Finset.card_union_le _ _).trans
    ((Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ X fun φ m => Finset.card_image_le.trans (s0 φ m)) _).trans (tower_bound_of_le hX)))
    fun d h => by
    obtain h | h := Finset.mem_union.1 h
    · exact (hΦ d h).2.up 1
    obtain ⟨φ, m, h⟩ := Finset.mem_biUnion.1 h
    obtain ⟨r, h', rfl⟩ := Finset.mem_image.1 h
    exact (s1 φ m r h').sub2 hX (hΦ φ m).2
  have hF := fun d h => (hF' d h).mem_of_mem_polyImage
  obtain ⟨Ψ, B, N, A₁, sub, hPos13, ⟨hAPos6, hOneLeZ2, hRemainderBound3, hSubtypeBound⟩, hΨ, hB, H⟩ := H F hFirstFamily hFSpec
  have hXLeY : X ≤ Y := (((le_E 1 X).trans (le_E 1 _)).trans (le_E 1 _)).trans l
  have hTransBound := hCardLe60.trans hXLeY
  have mF := sub (Finset.mem_singleton_self _)
  have hUnionNonzeroBound : ∀ ψ ∈ Ψ ∪ Φ, ψ ≠ 0 ∧ Condition x ψ (E 1 Y) := fun ψ h => ((Finset.mem_union.1 h).elim (hΨ ψ) fun h =>
    (hΦ ψ h).imp_right (·.mono hXLeY)).imp_right (·.up 1)
  have h2' : ∀ b ∈ B ∪ Finset.image (intPolyEval x F / ·) _, Condition x b (E 1 Y) := fun b h => Condition.up
    ((Finset.mem_union.1 h).elim (hB b) fun h => (Finset.forall_mem_image (p := fun b => Condition x b Y)).2 (fun d m => (hF' d m).mono l) b h) 1
  have h1 := fun ψ h => (hUnionNonzeroBound ψ h).imp_right Condition.mem_of_mem_polyImage
  have h2 := fun b h => (h2' b h).mem_of_mem_polyImage
  refine ⟨_, _, N, A₁, Finset.subset_union_right, hPos13, ⟨hAPos6, hOneLeZ2.trans (le_E 1 Y), hRemainderBound3.trans (le_E 1 Y),
    (Finset.card_union_le _ _).trans (tower_bound_of_le (hX.mono hXLeY))⟩, hUnionNonzeroBound, h2', fun a => (H a).imp fun t slotDegree => ⟨?_, fun i => (slotDegree.2 i).up 1⟩⟩
  replace slotDegree := slotDegree.1
  have sp : IteratedContraction x t (Ψ ∪ Φ) Ψ (B ∪ Finset.image (intPolyEval x F / ·) (Φ ∪ Φ.biUnion fun φ => (s φ).image (· - φ))) := fun L _ j ι h => by
    obtain ⟨f1, f2⟩ | ⟨ψ, m, ψ', m', b, hPsiMem18, e⟩ := slotDegree.exists_iterated_contraction L j ι h
    · by_cases f : ∀ φ ∈ Φ, ι (j φ) = j φ
      · exact .inl ⟨fun ψ h => (Finset.mem_union.1 h).elim (f1 ψ) (f ψ), f2⟩
      obtain ⟨φ, m, ne⟩ : ∃ φ ∈ Φ, ι (j φ) ≠ j φ := by simpa using f
      obtain ⟨r, hr, e⟩ := s2 φ m L j ι f2
      refine .inr ⟨φ, Finset.mem_union_right _ m, _, mF, _, Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨φ, m, Finset.mem_image_of_mem _ hr⟩))), ?_⟩
      rw [map_div₀, map_sub, e, mul_div_cancel₀ _ (sub_ne_zero.2 ne)]
    · exact .inr ⟨ψ, Finset.mem_union_left _ m, ψ', m', b, Finset.mem_union_left _ hPsiMem18, e⟩
  refine ⟨fun i => Finset.mem_union_left _ (slotDegree.mem i), slotDegree.int, fun L _ j ι h => (sp L j ι h).imp_right
    fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, m, ψ', Finset.mem_union_left _ m', h⟩, fun L _ _ j 𝒪 z A c φ m => ?_⟩
  have M := slotDegree.ord L j 𝒪 z A (c.mono hPos13 dvd_rfl (fun i => ⟨i, rfl⟩) Finset.subset_union_left)
  have az : ∀ O ∈ 𝒪, ∀ b ∈ integralHull x, j b ∈ O := fun O o b hb => mem_integral_hull_iff.1 hb (O.comap j) (slotDegree.int _ (fun k =>
    O.mem_of_valuation_le_one _ ((c.t1 O o k).trans (pow_le_one' (c.hOneLeZ2 O o) _)))
      (show j _ ∈ O by rw [map_inv₀, map_natCast]; exact c.hNPos4 O o))
  refine (Finset.mem_union.1 m).elim (M φ) fun m' => c.u4 φ m (fun O o hOneLeZ2 g hgCond fx => (sp L j g fx).elim (·.1 φ m)
    fun ⟨ψ, h, ψ', h', b, hb, e⟩ => absurd ?_ (mul_lt_one_of_le_one2 (valuation_le_one_of_mem4 (az O o b (h2 b hb))) (hgCond _ (az O o ψ (h1 ψ h).2))).ne) fun O o => ?_
  · rw [← map_mul, mul_comm, e, M ψ' h' O o, hOneLeZ2, one_pow]
  · refine (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o) (c.le _ (Finset.mem_union_left _ mF))).trans ((M _ mF O o).ge.trans ?_)
    rw [← mul_div_cancel₀ (intPolyEval x F) (hΦ φ m').1, map_mul, map_mul]
    exact mul_le_of_le_one_right' (valuation_le_one_of_mem4 (az O o _ (hF φ (Finset.mem_union_left _ m'))))

theorem towerData_zero_vars (hX : ScaleAtLeast65536 X) (x : Fin 0 → K) (F : MvPolynomial (Fin 0) ℤ) (hFirstFamily : F ≠ 0) (hF : Height3.productCoeff F X) : BoundedPresentation3 x {intPolyEval x F} (E 1 X) := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) F
  have c0 : c ≠ 0 := MvPolynomial.C_ne_zero.1 hFirstFamily
  have s : Condition x (intPolyEval x (.C c)) (E 1 X) := (integral_of_bounded_poly hX hF).up 1
  rw [eq_intCast, map_intCast] at s ⊢
  refine ⟨_, ∅, _, 1, subset_rfl, Int.natAbs_pos.2 c0, ⟨one_pos, le_trans (Height3.natAbs_le_of_const_polyBounded hF) (tower_bound_of_le hX), tower_bound_of_le hX,
    (Finset.card_singleton _).trans_le (tower_bound_of_le hX)⟩, fun ψ h => Finset.mem_singleton.1 h ▸ ⟨Int.cast_ne_zero.2 c0,
    s⟩, by simp, fun a => ⟨x, ⟨(·.elim0), fun _ h _ => h, fun L _ j ι h => .inl ⟨by simp, h⟩,
      fun L _ _ j 𝒪 z A k ψ h => k.hLeMul3 ψ h 0 fun O o => ?_⟩, (·.elim0)⟩⟩
  rw [Finset.mem_singleton.1 h, map_intCast, pow_zero]
  exact valuation_eq_one_of_dvd2 (k.hNPos4 O o) (Int.natAbs_pos.2 c0) (Int.dvd_natAbs.2 dvd_rfl)

theorem towerData_succ_step (hX : ScaleAtLeast65536 X) (hSuccLe4 : n + 1 ≤ X) (l : E 1 (E 5 X) ≤ Y) (ih : ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x →
    Φ.card ≤ E 1 (E 5 X) → (∀ φ ∈ Φ, φ ≠ 0 ∧ Condition x φ (E 1 (E 5 X))) → BoundedPresentation3 x Φ Y) {x : Fin (n + 1) → K} (hx : AlgebraicIndependent ℚ x)
    (F : MvPolynomial (Fin (n + 1)) ℤ) (hFirstFamily : F ≠ 0) (hF : Height3.productCoeff F X) : BoundedPresentation3 x {intPolyEval x F} (E 1 (E 1 (E 1 (E 1 Y)))) := by
  classical
  obtain ⟨x', P, y, N, S, μ, ν, k, hPos13, ⟨n1, hNSecond, hNThird⟩, hPCondition, a2, a3, hP', hA, hS, d0, d2, e⟩ := normalization_step_bounded hx hFirstFamily hX hSuccLe4 hF
  have d1 := Int.natCast_dvd_natCast.2 d0
  have hP := fun p h => (hP' p h).imp_right Condition.mem_of_mem_polyImage
  have relativeMass := le_E 5 X
  have h5 := hX.E 5
  generalize E 5 X = Z at *
  have ZY := (le_E 1 Z).trans l
  have hY := h5.mono ZY
  have l1 := le_E 1 Y
  have routing_lower_bound := le_E 1 (E 1 Y)
  have exists_singleton_norm_lower_bound := le_E 1 (E 1 (E 1 Y))
  have hTripleLeFive := le_E 1 (E 1 (E 1 (E 1 Y)))
  have az : ∀ b, Condition x' b Y → Condition x b (E 1 Y) := fun b h => h.translateWitt hY (by rw [Fintype.card_fin]; omega) fun i => (hPCondition i).mono ZY
  have hxAlgIndependent : AlgebraicIndependent ℚ x' := by
    obtain ⟨T, rfl, h⟩ := exists_cons_forall_iff y x'
    obtain ⟨b, c⟩ := (h (· ∈ integralClosureSubring T)).1 (var_mem_rational_hull T)
    exact (algebraicIndependent_of_integral_closure hx (hA (integralClosureSubring T) c b (by simpa using rat_mem_rational_hull T (N : ℚ)⁻¹))).comp _ (Fin.succ_injective n)
  obtain ⟨Ψ, B, N', A₁, sub, hInductionBound, ⟨hAPos6, hOneLeZ2, hRemainderBound3, hSubtypeBound⟩, hΨ, hB, H⟩ := ih x' ((Finset.image₂ (· - ·) P P).erase 0) hxAlgIndependent
    (Finset.card_erase_le.trans ((Finset.card_image₂_le _ _ _).trans (tower_bound_of_le h5)))
    fun d h => ⟨Finset.ne_of_mem_erase h, by
      obtain ⟨p, m, q, m', e⟩ := Finset.mem_image₂.1 (Finset.mem_of_mem_erase h)
      rw [← e, ← sub_sub_sub_cancel_right p q y]
      exact (hP' p m).2.sub2 h5 (hP' q m').2⟩
  have hEqOrDiffMem : ∀ p ∈ P, ∀ q ∈ P, p = q ∨ p - q ∈ Ψ := fun p m q m' => (eq_or_ne p q).imp_right fun ne =>
    sub (Finset.mem_erase.2 ⟨sub_ne_zero.2 ne, Finset.mem_image₂_of_mem m m'⟩)
  obtain ⟨Ω, hOmegaCard, cs⟩ : ∃ Ω : Finset K, Ω.card ≤ P.card + Ψ.card + 1 ∧ ∀ p : K → Prop, (∀ ψ ∈ Ω, p ψ) ↔ p (intPolyEval x F) ∧ (∀ ψ ∈ P, p ψ) ∧ ∀ ψ ∈ Ψ, p ψ :=
    ⟨insert (intPolyEval x F) (P ∪ Ψ), (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)), fun p => by rw [Finset.forall_mem_insert, Finset.forall_mem_union]⟩
  obtain ⟨s0, s1, s2⟩ := (cs (· ∈ Ω)).1 fun _ => id
  have hProductPos := mul_pos hPos13 hInductionBound
  have μ1 : μ ≤ E 1 (E 1 (E 1 Y)) := (Nat.le_of_dvd hPos13 d0).trans (by omega)
  have u0 := mul_pos (pow_pos hAPos6 (Height3.scaledRootBound Y)) hAPos6
  have u1 : A₁ ^ Height3.scaledRootBound Y * A₁ ≤ E 1 Y := tower_bound_of_le hY
  have hLeMul3 := u1.trans (routing_lower_bound.trans exists_singleton_norm_lower_bound)
  have hProdLe23 : N * N' ≤ E 1 Y := tower_bound_of_le hY
  have u4 : P.card + Ψ.card + 1 ≤ E 1 Y := tower_bound_of_le hY
  have h3 := ((hY.E 1).E 1).E 1
  refine ⟨Ω, B, _, (A₁ ^ Height3.scaledRootBound Y * A₁) ^ Height3.scaledRootBound (E 1 (E 1 (E 1 Y))) * μ, Finset.singleton_subset_iff.2 s0, hProductPos,
    ⟨mul_pos (pow_pos u0 _) (Nat.pos_of_dvd_of_pos d0 hPos13), by omega, tower_bound_of_le h3, by omega⟩, (cs _).2 ⟨⟨(has_small_quotient_adjoin hx).discriminant_ne_zero_of_adjoint hFirstFamily,
      (integral_of_bounded_poly hX hF).mono (by omega)⟩, fun p m => (hP' p m).imp_right fun h => by
        simpa using ((az _ (h.mono ZY)).ratio_scalar_descends (hY.E 1) (a2.mono (by omega)) 1 (-1) (tower_bound_of_le hY) (tower_bound_of_le hY)).mono hTripleLeFive,
      fun ψ m => (hΨ ψ m).imp_right fun h => (az ψ h).mono (by omega)⟩, fun b h => (az b (hB b h)).mono (by omega), fun a => ?_⟩
  obtain ⟨t, slotDegree, hMaxSpec⟩ := H a
  obtain ⟨p, mp, hpMax⟩ := P.exists_max_image a ⟨y, a3⟩
  obtain ⟨T, T1, hT⟩ := exists_cons_forall_iff p t
  have sz : ∀ i, Condition T (((A₁ ^ Height3.scaledRootBound Y * A₁) ^ Height3.scaledRootBound (E 1 (E 1 (E 1 Y))) * μ : ℕ) * x i) (E 1 (E 1 (E 1 (E 1 Y)))) := fun i => by
    replace hMaxSpec := fun i => (hMaxSpec i).reindex2 (T' := T) Fin.succ (congrFun T1)
    have q := bounded_algebraic_relation _ _ K T x' _ Y A₁ hY (by rw [Fintype.card_fin]; omega) hAPos6 hRemainderBound3 hMaxSpec ((hP' p mp).2.mono ZY)
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc]
    refine bounded_algebraic_relation _ _ K T _ _ _ _ h3 (by rw [Fintype.card_option, Fintype.card_fin]; omega) u0 hLeMul3 (Option.forall.2 ⟨?_, fun i => ?_⟩)
      ((hNThird i).mono (by omega))
    · convert ((hT (Condition T · (E 1 Y))).1 (integral_generator (hY.E 1))).1.ratio_scalar_descends (hY.E 1) q (A₁ ^ Height3.scaledRootBound Y * A₁ : ℕ) A₁ u1 (hRemainderBound3.trans l1) using 1
      simp only [Option.elim]; push_cast; ring
    · convert ((hMaxSpec i).up 1).ratio_scalar_descends (hY.E 1) q (A₁ ^ Height3.scaledRootBound Y : ℕ) 0 ((Nat.le_mul_of_pos_right _ hAPos6).trans u1) (Nat.zero_le _) using 1
      simp only [Option.elim]; push_cast; ring
  refine ⟨T, ⟨(hT (· ∈ Ω)).2 ⟨s1 p mp, fun i => s2 _ (slotDegree.mem i)⟩, fun O o h => ?_, fun L _ j ι h => ?_, fun L _ _ j 𝒪 z A c => ?_⟩, sz⟩
  · obtain ⟨o, o'⟩ := (hT (· ∈ O)).1 o
    have := slotDegree.int O o' (inv_cast_mem_of_dvd h hProductPos (dvd_mul_left _ _))
    exact hA O.toSubring this ((mem_iff_of_sub_mem (S := O.toSubring) (mem_integral_hull_iff.1 (hP p mp).2 O this)).1 o)
      (inv_cast_mem_of_dvd (A := O) h hProductPos (dvd_mul_right _ _))
  · obtain ⟨h, h'⟩ := (hT fun b => ι (j b) = j b).1 h
    refine (slotDegree.exists_iterated_contraction L j ι h').imp (fun ⟨f1, f2⟩ => ?_) fun ⟨ψ, m, ψ', m', h⟩ => ⟨ψ, s2 _ m, ψ', s2 _ m', h⟩
    have hIotaFixesP : ∀ q ∈ P, ι (j q) = j q := fun q m => (hEqOrDiffMem q m p mp).elim (fun e => by rw [e, h]) fun d =>
      (mem_iff_of_sub_mem (S := ((ι : L →+* L).comp j).eqLocus j) (f1 _ d)).2 h
    have hEqLocus := hA (((ι : L →+* L).comp j).eqLocus j) f2 (hIotaFixesP y a3) (show ι (j _) = j _ by simp)
    exact ⟨(cs fun ψ => ι (j ψ) = j ψ).2 ⟨aeval_mem _ hEqLocus F, hIotaFixesP, f1⟩, hEqLocus⟩
  have M := slotDegree.ord L j 𝒪 z A (c.mono hProductPos (dvd_mul_left _ _) (fun i => ⟨i.succ, (congrFun T1 i).symm⟩) s2)
  have hAllP : ∀ q ∈ P, WittMultiIndex j 𝒪 z (a q) q := fun q m => c.u1 q (s1 q m) fun O o => by
    have l := ((hT fun b => O.valuation (j b) ≤ O.valuation z ^ a b).1 (c.t1 O o)).1.trans
      (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o) (hpMax q m))
    obtain e | d := hEqOrDiffMem q m p mp
    · rwa [← e] at l
    have := O.valuation.map_add_le ((M _ d O o).trans_le (pow_le_pow_of_le_one zero_le (c.hOneLeZ2 O o)
      (c.hProdLe23 q (s1 q m) p (s1 p mp) (s2 _ d) (hpMax q m)))) l
    rwa [← map_add, sub_add_cancel] at this
  refine (cs fun ψ => WittMultiIndex j 𝒪 z (a ψ) ψ).2 ⟨c.hLeMul3 _ s0 (S.map a).sum fun O o => ?_, hAllP, M⟩
  have h := inv_cast_mem_of_dvd (c.hNPos4 O o) hProductPos (dvd_mul_right _ _)
  have := congrArg (fun b => O.valuation (j b)) e
  simp only [map_mul, map_pow, map_intCast, valuation_eq_one_of_dvd2 h hPos13 d1, valuation_eq_one_of_dvd2 h hPos13 d2, one_pow, one_mul] at this
  exact this.trans (multiset_prod2 S (fun q m => hAllP q (hS q m)) O o)

theorem towerData_exists (n : ℕ) : ∀ (X : ℕ), ScaleAtLeast65536 X → n ≤ X → ∀ (x : Fin n → K) (Φ : Finset K), AlgebraicIndependent ℚ x → Φ.card ≤ X →
    (∀ φ ∈ Φ, φ ≠ 0 ∧ Condition x φ X) → BoundedPresentation3 x Φ (E (13 * n + 4) X) := by
  induction n with
  | zero => exact fun X hX _ x _ _ c h => by simpa only [E_comp] using towerData_of_polynomial_data hX le_rfl (towerData_zero_vars ((hX.E 1).E 1) x) c h
  | succ n ih =>
    intro X hX l x Φ i c h
    have h2 := (hX.E 1).E 1
    have routing_lower_bound := l.trans ((le_E 1 X).trans (le_E 1 _))
    have := towerData_of_polynomial_data hX (by simp only [E_comp]; exact E_mono_index (by omega) X) (towerData_succ_step h2 routing_lower_bound (le_E _ _) (ih _ ((h2.E 5).E 1)
      ((Nat.le_of_succ_le routing_lower_bound).trans ((le_E 5 _).trans (le_E 1 _)))) i) c h
    simp only [E_comp] at this
    convert this using 2
    omega

theorem _root_.PureShimuraBounds2.EffectiveResidueSeparation.mono : PureShimuraBounds2.EffectiveResidueSeparation.boundedAuxiliaryFamilyExists := by
  intro n K _ _ _ x Φ X Y hX hSuccLe4 l hx hCardLe60 hΦ
  classical
  obtain ⟨Ψ, B, N, A₁, sub, hPos13, ⟨hAPos6, hOneLeZ2, hRemainderBound3, hSubtypeBound⟩, hΨ, hB, H⟩ := towerData_exists n X hX hSuccLe4 x Φ hx hCardLe60 hΦ
  have hIteratedX := ScaleAtLeast65536.E hX (13 * n + 4)
  have hXIterateBound := hSuccLe4.trans (le_E (13 * n + 4) X)
  replace l : E 1 (E 1 (E 1 (E (13 * n + 4) X))) ≤ Y := le_trans (by simp only [E_comp]; exact E_mono_index (by omega) X) l
  generalize E (13 * n + 4) X = Z at *
  have routing_lower_bound := (le_E 1 _).trans l
  have l1 := (le_E 1 _).trans routing_lower_bound
  have relativeMass := (le_E 1 _).trans l1
  obtain ⟨M, hMEq10⟩ : ∃ M, M = A₁ ^ Height3.scaledRootBound Z := ⟨_, rfl⟩
  have hNMPos : 0 < N * M := hMEq10 ▸ mul_pos hPos13 (pow_pos hAPos6 _)
  refine ⟨Ψ, _, (E 1 (E 1 Z)).factorial, sub, hNMPos, Nat.factorial_pos _, hMEq10 ▸ le_trans (tower_bound_of_le hIteratedX) l1, le_trans (tower_bound_of_le ((hIteratedX.E 1).E 1)) l,
    hSubtypeBound.trans relativeMass, fun ψ m => (hΨ ψ m).imp_right (·.mono relativeMass), fun a => (H a).imp fun t ⟨slotDegree, hMaxSpec⟩ => ?_⟩
  have hMemTransfer : ∀ b ∈ integralHull x, b ∈ integralClosureSubring t := fun b h => mem_rational_hull_iff.2 fun O o r => mem_integral_hull_iff.1 h O (slotDegree.int O o (by simpa using r (N : ℚ)⁻¹))
  have sz : ∀ b ∈ Ψ ∪ B, Condition t ((N * M : ℕ) * b) (E 1 (E 1 Z)) := fun b h => by
    rw [Nat.cast_mul, mul_assoc, hMEq10, Nat.cast_pow]
    exact ((nat_cast_bound2 hIteratedX hOneLeZ2).up 1).mul (hIteratedX.E 1) (bounded_algebraic_relation _ _ K t x b Z A₁ hIteratedX ((Fintype.card_fin n).trans_le hXIterateBound) hAPos6 hRemainderBound3 hMaxSpec
      ((Finset.mem_union.1 h).elim (fun h => (hΨ b h).2) (hB b)))
  have az := fun b h => (sz b h).mem_of_mem_polyImage
  have hLeftUnion := fun ψ m => az ψ (Finset.mem_union_left _ m)
  refine ⟨⟨algebraicIndependent_of_integral_closure hx fun i => hMemTransfer _ (var_mem_integral_hull x i), slotDegree.mem, hLeftUnion, fun L _ _ _ j => ?_⟩, fun ψ m => (sz ψ (Finset.mem_union_left _ m)).mono routing_lower_bound⟩
  have he : ∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → ∀ ψ ∈ Ψ, (ι ^ (E 1 (E 1 Z)).factorial) (j ψ) = j ψ := fun ι h ψ m => by
    obtain ⟨s, s0, -, hs⟩ := exists_bounded_conjugate_set (sz ψ (Finset.mem_union_left _ m))
    have := remaining_condition (s.image j) (fun i => Finset.mem_image.2 (hs L j (ι ^ i) fun k => pow_apply_eq_self (h k) i)) (Finset.card_image_le.trans s0)
    rw [map_mul j, map_natCast j, map_mul, map_natCast] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hNMPos.ne') this
  refine ⟨fun ι h => ⟨he ι h, (slotDegree.exists_iterated_contraction L j ι h).imp And.left fun ⟨ψ, m, ψ', m', b, hb, e⟩ => ⟨ψ, m, ψ', m', _,
    az b (Finset.mem_union_right _ hb), by rw [map_mul j, map_natCast, mul_left_comm, e]⟩⟩,
    fun σ _ T i₀ f W q V A E' hT hiBase hf hq q0 hCardBound hN ha O o ψ m => ?_⟩
  rw [pow_mul, ← map_pow]
  exact slotDegree.ord L j _ _ A ((hcLe2 key_lemma_holds valuation_eq_generator_pow hT (Nat.factorial_pos _) hiBase hLeftUnion he hf hq q0 hCardBound hN ha).mono hNMPos (dvd_mul_right _ _)
    (fun i => ⟨i, rfl⟩) subset_rfl) ψ m O o

end PureShimura2.H.IsNoetherNormal
