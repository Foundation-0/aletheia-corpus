/- Reading edition
Bounds the rank of a linear image by the dimension of a target plus summed rank bounds,
using coordinate kernels, and compares period dimensions of special Lie spans in product
data.
-/

import P.Shimura.L.LieBlockProjectionsAndLocusDimensions

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.B
open Matrix Module PureShimura2 PureShimura2.L MixedShimura3 MixedShimura3.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def diagonalCongruenceSubmodule (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem finrank_map_add_finrank_inf_ker4 (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem finrank_map_le_of_coord_kernels [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := finrank_map_add_finrank_inf_ker4 S f
  have e2 := finrank_map_add_finrank_inf_ker4 S p
  have hKerPiRank := finrank_map_add_finrank_inf_ker4 (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have hMapFinrankLe := (S.map p).finrank_le
  have hKerFinrankMono := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have hPiImageFinrankLe := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at hPiImageFinrankLe
  omega
end

variable {E F : Datum2} {q : (Fin j → Vec2 E.n ℚ) →ₗ[ℚ] Vec2 F.n ℚ} {t : (Fin j → Vec2 E.n ℝ) →ₗ[ℝ] Vec2 F.n ℝ} {y : Fin j → Vec2 E.n ℝ}
theorem ad_mulVec_single {R : Type} [CommRing R] (y : Fin j → Vec2 E.n R) (i : Fin j) (b : Vec2 E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem ad_mulVec_mem {U : RationalSubspace E.n} {y : Vec2 E.n ℝ} (h : E.TorsionMatrixCompatibility U y) : ∀ a ∈ E.partner y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : RationalSubspace E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [ad_add, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [ad_zero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [ad_smul, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.partner y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, mem_real_span_iff_rho_add_central.2 fun φ u v => functional_comp_ad_mulVec φ y u ▸ mem_real_span_iff_rho_add_central.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (base_scale_input x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure logBalancedWordCount : Prop where
  inj : Function.Injective t
  adCompat : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  monoElt : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  countable_algebraicClosure_rat : ∀ a, countable_algebraicClosure_rat (q a) = t fun i => countable_algebraicClosure_rat (a i)
variable (h : logBalancedWordCount q t)
include h
theorem logBalancedWordCount.eval2 {U : RationalSubspace F.n} (o : F.TorsionMatrixCompatibility U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.TorsionMatrixCompatibility k (y i) ∧ ∀ w, w ∈ project2 k ↔ t (Pi.single i w) ∈ project2 U := by
  have e : ∀ w, w ∈ project2 (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => Vec2 E.n ℚ) i)) ↔ t (Pi.single i w) ∈ project2 U := fun w => by
    rw [mem_real_span_iff_rho_add_central, mem_real_span_iff_rho_add_central]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : Vec2 E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.adCompat, ad_mulVec_single, Pi.single_eq_same] at this
  · rw [← ad_mulVec_single, ← h.monoElt]
    exact ad_mulVec_mem_of_generators o.2.2 _ ((e _).1 (cast_mem_realSpan u))
theorem logBalancedWordCount.up {U : RationalSubspace E.n} (o : ∀ i, E.TorsionMatrixCompatibility U (y i)) (d : ∀ i k, y i - y k ∈ project2 U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.hFinMod (U ⊓ E.partner (y i)) (y i) := by
  have a := fun i => admissible_minimal_subspace (o i).1
  have hPartnerLeMap : F.partner (t y) ≤ (diagonalCongruenceSubmodule (fun i => E.partner (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.adCompat b c).symm⟩
    have := sub_mem (ad_mulVec_mem (o k) _ (u k).1 _ ((v i).2 k)) (ad_mulVec_mem (o i) _ (v i).1 _ ((u i).2 k))
    rwa [ad_mul_vec_antisymm (c i), ad_sub, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    mem_real_span_iff_rho_add_central.2 fun φ => ⟨_, fun i => ⟨mem_real_span_iff_rho_add_central.1 (a i).2.2 φ, fun k => by
      convert mem_real_span_iff_rho_add_central.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have hReducedPartnerLeMap : project2 (F.partner (t y)) ≤ (diagonalCongruenceSubmodule (fun i => project2 (E.partner (y i))) (project2 U)).map t := realSpan_le_iff.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := hPartnerLeMap u
    refine ⟨_, fun i => ⟨cast_mem_realSpan (v i).1, fun k => ?_⟩, (h.countable_algebraicClosure_rat b).symm⟩
    convert cast_mem_realSpan ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := finrank_map_le_of_coord_kernels ((project2 (F.partner (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => project2 (U ⊓ E.partner (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := hReducedPartnerLeMap u.1
      obtain rfl := h.inj e
      have s := ad_sq_on_pp_eq_neg m u.2
      rw [h.monoElt, h.monoElt, ← map_neg] at s
      refine ⟨realSpan_inf.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (hReducedPartnerLeMap.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrank_inf_pp_eq_two_mul (compatible_of_admissible (admissible_minimal_subspace m)), Finset.sum_congr rfl fun i _ => finrank_inf_pp_eq_two_mul (compatible_inf (o i) (compatible_of_admissible (a i))), ← Finset.mul_sum] at this
  rw [Datum2.sd]
  omega
omit h
open MixedDatum in
theorem period_dim_le_with_special_span {g r : ℕ} {B : MixedDatum g} (a : OptimalSubvarietyInputs) (d : FormCharacterization) (y : LieAndAnalyticInputs) {l : B.L r} {x : B.P r} {𝔲} (s : MixedShimura2.Special2.depth4 𝔲) (h : TorsionMatrixCompatibility l x) :
    B.E.hFinMod (ignoreExtra l ⊓ B.E.partner (B.flipFirstBlock x)) (B.flipFirstBlock x) ≤ B.E.hFinMod (ignoreExtra (l ⊓ specialHull 𝔲 x)) (B.flipFirstBlock x) := by
  have m : TorsionMatrixCompatibility (specialHull 𝔲 x) x := ⟨(hull_admissible a s h.1.1).left_combined_of_linear_input a.l, compatible_of_admissible (admissible_minimal_subspace h.2.1)⟩
  obtain ⟨n, e⟩ := inf_compatible_and_locus_inter a h m
  obtain ⟨g1, g2, -⟩ := mixed_projection_maps_locus_onto a d n
  refine ((y.energyBounds _ _ _ (compatible_inf (mixed_projection_maps_locus_onto a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := exists_paired_vector B.e v
  have w := ((B.levelPowerOperator_prod.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := exists_simultaneous_projected_lift a d h.1.1 w
  have c := (left_projection_preserves_bracket B.levelPowerOperator_prod).partner (y := B.flipFirstBlock x) (flip_inl (x := x) ▸ mem_X h.1.1)
  rw [flip_inl, ← hull_comap_eq_partner a d s h.1.1] at c
  obtain ⟨u1, hMemAux⟩ := realSpan_inf.le u.2
  have hRealCoordMem := mem_real_coordinate_comap_iff.1 (realSpan_inf.le u1).2
  have hRealCoordMemAux := mem_real_coordinate_comap_iff.1 (realSpan_le_realSpan_iff.2 c hMemAux)
  rw [Pi.sub_comp, flip_inl, paired_vector_comp_left] at hRealCoordMem hRealCoordMemAux
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, hRealCoordMem⟩, u.1, (realSpan_inf.le u1).1⟩, k _ m.1 ⟨w, hRealCoordMemAux⟩, u.1, hMemAux⟩)
end ShimuraComponentBounds.B
