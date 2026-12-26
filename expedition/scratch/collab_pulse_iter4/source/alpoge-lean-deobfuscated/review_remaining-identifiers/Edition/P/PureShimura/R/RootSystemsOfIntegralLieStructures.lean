/- Reading edition
Develops the adjoint action and Killing form for Lie algebras given by integer structure
constants, proving root vector, sl2-triple and Cartan matrix symmetrizability facts, then
a criterion for root vectors lying in a Lie subspace.
-/

import Mathlib
import P.PureShimura.S.SimpleStabilizerAndPullback

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} (L : LieLattice2 n)

theorem ad_apply_eq_sum5 (x : Fin n → ℂ) (a b : Fin n) : ad L ℂ x a b = ∑ i, x i * (L.c i a b : ℂ) := by
  simp [ad, Matrix.sum_apply]

theorem ad_add11 (x y : Fin n → ℂ) : ad L ℂ (x + y) = ad L ℂ x + ad L ℂ y := by
  ext a b
  simp only [ad_apply_eq_sum5, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem ad_smul7 (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  ext a b
  simp only [ad_apply_eq_sum5, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem ad_mulVec_apply2 (x y : Fin n → ℂ) (a : Fin n) :
    (ad L ℂ x *ᵥ y) a = ∑ i, ∑ b, x i * y b * (L.c i a b : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, ad_apply_eq_sum5, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem ad_mulVec_antisymm8 (x y : Fin n → ℂ) : ad L ℂ x *ᵥ y = -(ad L ℂ y *ᵥ x) := by
  funext a
  rw [Pi.neg_apply, ad_mulVec_apply2, ad_mulVec_apply2]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [L.alt b i a]
  push_cast
  ring

theorem ad_bracket_eq_commutator3 (x y : Fin n → ℂ) :
    ad L ℂ (ad L ℂ x *ᵥ y) = ad L ℂ x * ad L ℂ y - ad L ℂ y * ad L ℂ x := by
  set C : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i => (L.c i).map (Int.cast : ℤ → ℂ) with hC
  have hAdSum : ∀ z : Fin n → ℂ, ad L ℂ z = ∑ i, z i • C i := fun z => rfl
  have automorphy_mul_jacobian_det : ∀ i j, C i * C j - C j * C i = ∑ k, (L.c i k j : ℂ) • C k := by
    intro i j
    ext a b
    have := congrFun (congrFun (L.jac i j) a) b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
    simp only [C, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply]
    exact_mod_cast this
  have e1 : ad L ℂ (ad L ℂ x *ᵥ y) = ∑ i, ∑ j, (x i * y j) • (C i * C j - C j * C i) := by
    rw [hAdSum (ad L ℂ x *ᵥ y)]
    simp only [ad_mulVec_apply2, automorphy_mul_jacobian_det, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 : ad L ℂ x * ad L ℂ y = ∑ i, ∑ j, (x i * y j) • (C i * C j) := by
    rw [hAdSum x, hAdSum y, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  have hAdMulSum : ad L ℂ y * ad L ℂ x = ∑ i, ∑ j, (x i * y j) • (C j * C i) := by
    rw [hAdSum x, hAdSum y, Finset.sum_mul_sum, Finset.sum_comm]
    simp only [smul_mul_smul_comm, mul_comm (y _)]
  rw [e1, e2, hAdMulSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem ad_mulVec_leibniz2 (s x y : Fin n → ℂ) :
    ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = ad L ℂ (ad L ℂ s *ᵥ x) *ᵥ y + ad L ℂ x *ᵥ (ad L ℂ s *ᵥ y) := by
  rw [ad_bracket_eq_commutator3, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

def adEnd2 (x : Fin n → ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv' (ad L ℂ x)

theorem adEnd_apply (x v : Fin n → ℂ) : adEnd2 L x v = ad L ℂ x *ᵥ v := Matrix.toLinAlgEquiv'_apply _ _

theorem adEnd_lie_apply (x v : Fin n → ℂ) : ⁅adEnd2 L x, v⁆ = ad L ℂ x *ᵥ v := adEnd_apply L x v

theorem adEnd_lie (x y : Fin n → ℂ) : ⁅adEnd2 L x, adEnd2 L y⁆ = adEnd2 L (ad L ℂ x *ᵥ y) := by
  rw [Ring.lie_def, adEnd2, adEnd2, adEnd2, ad_bracket_eq_commutator3, map_sub, map_mul, map_mul]

theorem adEnd_smul (c : ℂ) (x : Fin n → ℂ) : adEnd2 L (c • x) = c • adEnd2 L x := by
  rw [adEnd2, adEnd2, ad_smul7, map_smul]

end

theorem sl2_lower_ne_zero_of_pos_weight {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (hWitness : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (hWeight20 : ⁅h, v⁆ = (μ : ℂ) • v) :
    ⁅f, v⁆ ≠ 0 := by
  intro H
  have P : t.symm.HasPrimitiveVectorWith v (-(μ : ℂ)) := ⟨hWitness, by rw [neg_lie, hWeight20, neg_smul], H⟩
  obtain ⟨k, hk⟩ := P.exists_nat
  have h1 : ((k + μ : ℕ) : ℂ) = 0 := by push_cast; linear_combination -hk
  have h2 : k + μ = 0 := by exact_mod_cast h1
  omega

theorem sl2_raise_lower_ne_zero {G M : Type} [LieRing G] [LieAlgebra ℂ G] [AddCommGroup M] [Module ℂ M]
    [LieRingModule G M] [LieModule ℂ G M] [FiniteDimensional ℂ M] {h e f : G} {v : M}
    (t : IsSl2Triple h e f) (hWitness : v ≠ 0) (μ : ℕ) (hμ : 0 < μ) (hWeight20 : ⁅h, v⁆ = (μ : ℂ) • v)
    (hRaiseLower : ∀ r : ℕ, ((LieModule.toEnd ℂ G M f) ^ r) (((LieModule.toEnd ℂ G M e) ^ r) v) ∈ ℂ ∙ v) :
    ⁅e, ⁅f, v⁆⁆ ≠ 0 := by
  set E := LieModule.toEnd ℂ G M e with hE
  set F := LieModule.toEnd ℂ G M f with hF
  have hw : ∀ k : ℕ, ⁅h, (E ^ k) v⁆ = ((μ : ℂ) + 2 * k) • (E ^ k) v := t.lie_h_pow_toEnd_e hWeight20
  have hz : ∃ k, (E ^ k) v = 0 := by
    by_contra! contra
    let weightShift (k : ℕ) : ℂ := (μ : ℂ) + 2 * (k : ℂ)
    have h_inj : Function.Injective weightShift := fun a b hab => by
      simpa [weightShift, add_right_inj, mul_eq_mul_left_iff, Nat.cast_inj] using hab
    have aux (ν : Set.range weightShift) :
        (LieModule.toEnd ℂ G M h).HasEigenvector ν ((E ^ ν.property.choose) v) := by
      set k := ν.property.choose
      refine ⟨?_, contra k⟩
      rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, ← ν.property.choose_spec]
      exact hw k
    have _i := ((LieModule.toEnd ℂ G M h).eigenvectors_linearIndependent (Set.range weightShift) _ aux).finite
    exact (Set.infinite_range_of_injective h_inj) (Set.toFinite _)
  obtain ⟨r, hRNot, hSucc4⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun k => (E ^ k) v = 0) (by simpa using hWitness) hz
  have hex : ⁅e, (E ^ r) v⁆ = 0 := by
    rw [← LieModule.toEnd_apply_apply ℂ, ← hE, ← Module.End.mul_apply, ← pow_succ']
    exact hSucc4
  have P : t.HasPrimitiveVectorWith ((E ^ r) v) ((μ : ℂ) + 2 * r) := ⟨hRNot, hw r, hex⟩
  obtain ⟨N, hN⟩ := P.exists_nat
  have hMuAddEq : μ + 2 * r = N := by exact_mod_cast hN
  have hfr : (F ^ r) ((E ^ r) v) ≠ 0 := P.pow_toEnd_f_ne_zero_of_eq_nat hN (by omega)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hRaiseLower r)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hfr hc.symm
  have key := P.lie_e_pow_succ_toEnd_f r
  have hFs : (F ^ (r + 1)) ((E ^ r) v) = c • ⁅f, v⁆ := by
    rw [pow_succ', Module.End.mul_apply, ← hc, map_smul, hF, LieModule.toEnd_apply_apply]
  rw [hFs, lie_smul, ← hc, smul_smul] at key
  intro H
  rw [H, smul_zero] at key
  have hk : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) * c ≠ 0 := by
    have : ((r : ℂ) + 1) * ((μ : ℂ) + 2 * r - r) = (((r + 1) * (μ + r) : ℕ) : ℂ) := by push_cast; ring
    rw [this]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by positivity)) hc0
  exact hk (smul_eq_zero.mp key.symm |>.resolve_right hWitness)

section
variable {n : ℕ} {L : LieLattice2 n} {T : Submodule ℂ (Vec2 n ℂ)} (R : PadicLevelBounds.RootDecomposition L T)

theorem root_bracket_mem_torus (i : Fin R.m) : ad L ℂ (R.z i) *ᵥ R.z (R.conjIndex2 i) ∈ T := (R.co i).1
theorem root_eval_bracket_eq_cartan (i j : Fin R.m) : R.α j (ad L ℂ (R.z i) *ᵥ R.z (R.conjIndex2 i)) = (R.A i j : ℂ) := ((R.co i).2.2 j).1
theorem cartan_diag_eq_two (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1
theorem root_vector_eigen (i : Fin R.m) : ∀ s ∈ T, ad L ℂ s *ᵥ R.z i = R.α i s • R.z i := fun s hs => ((R.norm_charpoly_root_le s hs).2 i).1
theorem opposite_root_eq_neg (i : Fin R.m) : ∀ s ∈ T, R.α (R.conjIndex2 i) s = - R.α i s := fun s hs => ((R.norm_charpoly_root_le s hs).2 i).2
theorem opposite_involutive (i : Fin R.m) : R.conjIndex2 (R.conjIndex2 i) = i :=
  R.inj _ _ fun s hs => by rw [opposite_root_eq_neg R _ s hs, opposite_root_eq_neg R _ s hs, neg_neg]

theorem exists_root_of_weight_vector (l : Vec2 n ℂ → ℂ) (y : Vec2 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = l s • y)
    (s₀ : Vec2 n ℂ) (hs₀ : s₀ ∈ T) (hl : l s₀ ≠ 0) (hy0 : y ≠ 0) :
    ∃ k, (∀ s ∈ T, R.α k s = l s) ∧ y ∈ Submodule.span ℂ {R.z k} := by
  classical
  obtain ⟨ht, hπ⟩ := R.dec y
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hπ i)
  set t := y - ∑ i, R.π i *ᵥ y with htDef2
  have hYDecomp : y = t + ∑ i, c i • R.z i := by simp only [hc, htDef2, sub_add_cancel]
  have hProjZ : ∀ b i, R.π b *ᵥ R.z i = if i = b then R.z b else 0 := by
    intro b i
    split_ifs with h
    · subst h; exact (R.consequence_of_common_and_shared i).2.1
    · exact (R.consequence_of_common_and_shared i).2.2.1 b (Ne.symm h)
  have hExpansion18 : ∀ b (t' : Vec2 n ℂ) (d : Fin R.m → ℂ), t' ∈ T →
      R.π b *ᵥ (t' + ∑ i, d i • R.z i) = d b • R.z b := by
    intro b t' d ht'
    rw [Matrix.mulVec_add, (R.consequence_of_common_and_shared b).2.2.2 t' ht', zero_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hProjZ, smul_ite, smul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hAdSum2 : ∀ s ∈ T, ad L ℂ s *ᵥ y = ∑ i, (c i * R.α i s) • R.z i := by
    intro s hs
    rw [hYDecomp, Matrix.mulVec_add, (R.norm_charpoly_root_le s hs).1 t ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, root_vector_eigen R i s hs, smul_smul]
  have hcb : ∀ b, c b ≠ 0 → ∀ s ∈ T, R.α b s = l s := by
    intro b hb s hs
    have h1 : R.π b *ᵥ (ad L ℂ s *ᵥ y) = R.π b *ᵥ (l s • y) := by rw [hy s hs]
    rw [hAdSum2 s hs, ← zero_add (∑ i, (c i * R.α i s) • R.z i), hExpansion18 b 0 _ T.zero_mem, hYDecomp,
      Matrix.mulVec_smul, hExpansion18 b t c ht, smul_smul] at h1
    have h2 : (c b * R.α b s - l s * c b) • R.z b = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · have : c b * (R.α b s - l s) = 0 := by linear_combination h3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    · exact absurd h3 (R.consequence_of_common_and_shared b).1
  have hTZero : t = 0 := by
    have h1 := hy s₀ hs₀
    rw [hAdSum2 s₀ hs₀] at h1
    have h2 : ∑ i, (c i * R.α i s₀) • R.z i = l s₀ • ∑ i, c i • R.z i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      by_cases hi : c i = 0
      · simp [hi]
      · rw [hcb i hi s₀ hs₀, mul_comm]
    have h4 : l s₀ • y = l s₀ • t + l s₀ • ∑ i, c i • R.z i := by rw [← smul_add, ← hYDecomp]
    rw [h2, h4] at h1
    have h3 : l s₀ • t = 0 := add_eq_right.mp h1.symm
    exact (smul_eq_zero.mp h3).resolve_left hl
  have hy' : y = ∑ i, c i • R.z i := by rw [hYDecomp, hTZero, zero_add]
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h0
    exact hy0 (by rw [hy']; simp [h0])
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hcb k hk, ?_⟩
  have : y = c k • R.z k := by
    rw [hy', Finset.sum_eq_single k]
    · intro b _ hCbNeZero
      by_cases hb : c b = 0
      · simp [hb]
      · exact absurd (R.inj b k fun s hs => by rw [hcb b hb s hs, hcb k hk s hs]) hCbNeZero
    · simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem mem_span_of_root_weight (i : Fin R.m) (y : Vec2 n ℂ) (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = R.α i s • y) :
    y ∈ Submodule.span ℂ {R.z i} := by
  by_cases hy0 : y = 0
  · rw [hy0]; exact Submodule.zero_mem _
  have hl : R.α i (ad L ℂ (R.z i) *ᵥ R.z (R.conjIndex2 i)) ≠ 0 := by
    rw [root_eval_bracket_eq_cartan, cartan_diag_eq_two]; norm_num
  obtain ⟨k, hk, hyk⟩ := exists_root_of_weight_vector R (R.α i) y hy _ (root_bracket_mem_torus R i) hl hy0
  rwa [R.inj k i hk] at hyk

theorem bracket_weight_add (x y : Vec2 n ℂ) (a b : Vec2 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = a s • x)
    (hy : ∀ s ∈ T, ad L ℂ s *ᵥ y = b s • y) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ x *ᵥ y) = (a s + b s) • (ad L ℂ x *ᵥ y) := by
  intro s hs
  rw [ad_mulVec_leibniz2, hx s hs, hy s hs, ad_smul7, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

end

section
variable {n : ℕ} (L : LieLattice2 n)

def killingForm3 (x y : Vec2 n ℂ) : ℂ := Matrix.trace (ad L ℂ x * ad L ℂ y)

theorem killingForm_invariant (x y w : Vec2 n ℂ) : killingForm3 L (ad L ℂ x *ᵥ y) w = killingForm3 L x (ad L ℂ y *ᵥ w) := by
  unfold killingForm3
  rw [ad_bracket_eq_commutator3, ad_bracket_eq_commutator3, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have : Matrix.trace (ad L ℂ y * ad L ℂ x * ad L ℂ w) = Matrix.trace (ad L ℂ x * (ad L ℂ w * ad L ℂ y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [this, Matrix.mul_assoc]

theorem killingForm_symm (x y : Vec2 n ℂ) : killingForm3 L x y = killingForm3 L y x := Matrix.trace_mul_comm _ _

theorem killingForm_smul_right (x y : Vec2 n ℂ) (c : ℂ) : killingForm3 L x (c • y) = c * killingForm3 L x y := by
  unfold killingForm3
  rw [ad_smul7, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end

section
variable {n : ℕ} {L : LieLattice2 n} {T : Submodule ℂ (Vec2 n ℂ)} (R : PadicLevelBounds.RootDecomposition L T)

theorem killingForm_coroot (j : Fin R.m) (s : Vec2 n ℂ) (hs : s ∈ T) :
    killingForm3 L (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j)) s = R.α j s * killingForm3 L (R.z j) (R.z (R.conjIndex2 j)) := by
  rw [killingForm_invariant, ad_mulVec_antisymm8 L (R.z (R.conjIndex2 j)) s, root_vector_eigen R _ s hs, opposite_root_eq_neg R j s hs, neg_smul, neg_neg,
    killingForm_smul_right]

theorem killingForm_coroot_self (j : Fin R.m) :
    killingForm3 L (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j)) (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
  set h := ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j) with hh
  have hT : h ∈ T := root_bracket_mem_torus R j
  have hAdOnSpan : ∀ a (w : Vec2 n ℂ), w ∈ Submodule.span ℂ {R.z a} → ad L ℂ h *ᵥ w = (R.A j a : ℂ) • w := by
    intro a w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [Matrix.mulVec_smul, root_vector_eigen R a h hT, hh, root_eval_bracket_eq_cartan, smul_comm]
  have hH : ∀ y, ad L ℂ h *ᵥ y = ∑ a, (R.A j a : ℂ) • (R.π a *ᵥ y) := by
    intro y
    obtain ⟨ht, hπ⟩ := R.dec y
    have e : y = (y - ∑ a, R.π a *ᵥ y) + ∑ a, R.π a *ᵥ y := (sub_add_cancel _ _).symm
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add, (R.norm_charpoly_root_le h hT).1 _ ht, zero_add, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => hAdOnSpan a _ (hπ a)
  have hAdSq : ad L ℂ h * ad L ℂ h = ∑ a, ((R.A j a : ℂ)) ^ 2 • R.π a := by
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec, hH y, Matrix.mulVec_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_smul, hAdOnSpan a _ ((R.dec y).2 a), smul_smul, Matrix.smul_mulVec, sq]
  have hTraceOne : ∀ a, Matrix.trace (R.π a) = 1 := by
    intro a
    have hP : LinearMap.IsProj (Submodule.span ℂ {R.z a}) (Matrix.toLin' (R.π a)) :=
      ⟨fun y => by rw [Matrix.toLin'_apply]; exact (R.dec y).2 a, fun w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [Matrix.toLin'_apply, Matrix.mulVec_smul, (R.consequence_of_common_and_shared a).2.1]⟩
    have := hP.trace
    rw [finrank_span_singleton (R.consequence_of_common_and_shared a).1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at this
    exact_mod_cast this
  unfold killingForm3
  rw [hAdSq, Matrix.trace_sum]
  simp only [Matrix.trace_smul, hTraceOne, smul_eq_mul, mul_one]

theorem cartan_row_sq_sum_pos (j : Fin R.m) : 0 < ∑ a, (R.A j a) ^ 2 := by
  have h1 : (R.A j j) ^ 2 ≤ ∑ a, (R.A j a) ^ 2 :=
    Finset.single_le_sum (f := fun a => (R.A j a) ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ j)
  rw [cartan_diag_eq_two] at h1
  linarith

theorem cartan_symmetrizable (i j : Fin R.m) : R.A j i * ∑ a, (R.A i a) ^ 2 = R.A i j * ∑ a, (R.A j a) ^ 2 := by
  have hKillingI : 2 * killingForm3 L (R.z i) (R.z (R.conjIndex2 i)) = ∑ a, ((R.A i a : ℂ)) ^ 2 := by
    rw [← killingForm_coroot_self R i, killingForm_coroot R i _ (root_bracket_mem_torus R i), root_eval_bracket_eq_cartan, cartan_diag_eq_two]; push_cast; ring
  have hKillingJ : 2 * killingForm3 L (R.z j) (R.z (R.conjIndex2 j)) = ∑ a, ((R.A j a : ℂ)) ^ 2 := by
    rw [← killingForm_coroot_self R j, killingForm_coroot R j _ (root_bracket_mem_torus R j), root_eval_bracket_eq_cartan, cartan_diag_eq_two]; push_cast; ring
  have hRelI := killingForm_coroot R i _ (root_bracket_mem_torus R j)
  have hRelJ := killingForm_coroot R j _ (root_bracket_mem_torus R i)
  rw [root_eval_bracket_eq_cartan] at hRelI hRelJ
  have hBracket := killingForm_symm L (ad L ℂ (R.z i) *ᵥ R.z (R.conjIndex2 i)) (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j))
  rw [hRelI, hRelJ] at hBracket
  have : ((R.A j i * ∑ a, (R.A i a) ^ 2 : ℤ) : ℂ) = ((R.A i j * ∑ a, (R.A j a) ^ 2 : ℤ) : ℂ) := by
    push_cast
    rw [← hKillingI, ← hKillingJ]
    linear_combination 2 * hBracket
  exact_mod_cast this

theorem cartan_pos_symm (i j : Fin R.m) (h : 0 < R.A i j) : 0 < R.A j i := by
  have e := cartan_symmetrizable R i j
  have s1 := cartan_row_sq_sum_pos R i
  have s2 := cartan_row_sq_sum_pos R j
  by_contra hc
  push Not at hc
  nlinarith

theorem ad_pow_weight_shift (x v : Vec2 n ℂ) (a b : Vec2 n ℂ → ℂ) (hx : ∀ s ∈ T, ad L ℂ s *ᵥ x = b s • x)
    (hWitness : ∀ s ∈ T, ad L ℂ s *ᵥ v = a s • v) (k : ℕ) :
    ∀ s ∈ T, ad L ℂ s *ᵥ (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (adEnd2 L x)) ^ k) v)
      = (a s + k * b s) • (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (adEnd2 L x)) ^ k) v) := by
  induction k with
  | zero => intro s hs; simpa using hWitness s hs
  | succ k ih =>
    intro s hs
    rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, adEnd_lie_apply,
      bracket_weight_add x _ b (fun s => a s + k * b s) hx ih s hs]
    congr 1
    push_cast
    ring

end

section
variable {n : ℕ} {L : LieLattice2 n} {T : Submodule ℂ (Vec2 n ℂ)} (R : PadicLevelBounds.RootDecomposition L T)

theorem coroot_isSl2Triple (j : Fin R.m) :
    IsSl2Triple (adEnd2 L (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j))) (adEnd2 L (R.z j)) (adEnd2 L (R.z (R.conjIndex2 j))) where
  h_ne_zero := by
    intro h0
    have := congrArg (fun φ : Module.End ℂ (Fin n → ℂ) => φ (R.z j)) h0
    simp only [adEnd_apply, LinearMap.zero_apply] at this
    rw [root_vector_eigen R j _ (root_bracket_mem_torus R j), root_eval_bracket_eq_cartan, cartan_diag_eq_two] at this
    exact (R.consequence_of_common_and_shared j).1 ((smul_eq_zero.mp this).resolve_left (by norm_num))
  lie_e_f := adEnd_lie L _ _
  lie_h_e_nsmul := by
    rw [adEnd_lie, root_vector_eigen R j _ (root_bracket_mem_torus R j), root_eval_bracket_eq_cartan, cartan_diag_eq_two, adEnd_smul]
    push_cast
    rw [two_smul ℂ, two_nsmul]
  lie_h_f_nsmul := by
    rw [adEnd_lie, root_vector_eigen R (R.conjIndex2 j) _ (root_bracket_mem_torus R j), opposite_root_eq_neg R j _ (root_bracket_mem_torus R j), root_eval_bracket_eq_cartan, cartan_diag_eq_two, adEnd_smul]
    push_cast
    rw [neg_smul, two_smul ℂ, two_nsmul]

theorem exists_difference_root (V : Submodule ℂ (Vec2 n ℂ)) (hV : Lie.Sub L V) (i j : Fin R.m) (hij : i ≠ j)
    (hA : 0 < R.A j i) :
    ∃ k, (∀ s ∈ T, R.α k s = R.α i s - R.α j s) ∧ (R.z k ∈ V → R.z j ∈ V → R.z i ∈ V) := by
  have t := coroot_isSl2Triple R j
  set μ := (R.A j i).toNat with hμ
  have hMuEq : ((μ : ℂ)) = (R.A j i : ℂ) := by
    rw [hμ]; exact_mod_cast Int.toNat_of_nonneg hA.le
  have hμ0 : 0 < μ := by omega
  have hZNeZero : R.z i ≠ 0 := (R.consequence_of_common_and_shared i).1
  have hWeight20 : ⁅adEnd2 L (ad L ℂ (R.z j) *ᵥ R.z (R.conjIndex2 j)), R.z i⁆ = (μ : ℂ) • R.z i := by
    rw [adEnd_lie_apply, root_vector_eigen R i _ (root_bracket_mem_torus R j), root_eval_bracket_eq_cartan, hMuEq]
  have hf := sl2_lower_ne_zero_of_pos_weight t hZNeZero μ hμ0 hWeight20
  rw [adEnd_lie_apply] at hf
  have hwz : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i) =
      (R.α i s - R.α j s) • (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i) := by
    intro s hs
    rw [bracket_weight_add (R.z (R.conjIndex2 j)) (R.z i) (R.α (R.conjIndex2 j)) (R.α i) (root_vector_eigen R _) (root_vector_eigen R _) s hs,
      opposite_root_eq_neg R j s hs]
    congr 1
    ring
  have hs₀ : ∃ s ∈ T, R.α i s - R.α j s ≠ 0 := by
    by_contra! hc
    exact hij (R.inj i j fun s hs => sub_eq_zero.mp (hc s hs))
  obtain ⟨s₀, hsMem6, hs₀⟩ := hs₀
  obtain ⟨k, hk, hwk⟩ := exists_root_of_weight_vector R (fun s => R.α i s - R.α j s) _ hwz s₀ hsMem6 hs₀ hf
  refine ⟨k, hk, fun hRatioMem3 hBTermBound => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwk
  have hRaiseLower : ∀ r : ℕ, ((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (adEnd2 L (R.z (R.conjIndex2 j)))) ^ r)
      (((LieModule.toEnd ℂ (Module.End ℂ (Fin n → ℂ)) (Fin n → ℂ) (adEnd2 L (R.z j))) ^ r) (R.z i)) ∈
        ℂ ∙ R.z i := by
    intro r
    apply mem_span_of_root_weight R i
    intro s hs
    have h1 := ad_pow_weight_shift (T := T) (R.z j) (R.z i) (R.α i) (R.α j) (root_vector_eigen R j) (root_vector_eigen R i) r
    have h2 := ad_pow_weight_shift (T := T) (R.z (R.conjIndex2 j)) _ (fun s => R.α i s + r * R.α j s) (R.α (R.conjIndex2 j))
      (root_vector_eigen R _) h1 r s hs
    rw [h2, opposite_root_eq_neg R j s hs]
    congr 1
    ring
  have hef := sl2_raise_lower_ne_zero t hZNeZero μ hμ0 hWeight20 hRaiseLower
  rw [adEnd_lie_apply, adEnd_lie_apply] at hef
  have hu : ∀ s ∈ T, ad L ℂ s *ᵥ (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i)) =
      R.α i s • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i)) := by
    intro s hs
    rw [bracket_weight_add (R.z j) _ (R.α j) (fun s => R.α i s - R.α j s) (root_vector_eigen R j) hwz s hs]
    congr 1
    ring
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (mem_span_of_root_weight R i _ hu)
  have hDNeZero : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hd
    exact hef hd.symm
  have huV : ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i) ∈ V := by
    rw [← hc, Matrix.mulVec_smul]
    exact V.smul_mem c (hV _ hBTermBound _ hRatioMem3)
  have e : R.z i = d⁻¹ • (ad L ℂ (R.z j) *ᵥ (ad L ℂ (R.z (R.conjIndex2 j)) *ᵥ R.z i)) := by
    rw [← hd, smul_smul, inv_mul_cancel₀ hDNeZero, one_smul]
  rw [e]
  exact V.smul_mem _ huV

end

theorem mem_of_cartan_span : ∀ n (L : LieLattice2 n) T (R : PadicLevelBounds.RootDecomposition L T) (V : Submodule ℂ (Vec2 n ℂ)), (periodPoints2 L).Nonempty →
    Lie.Sub L V → (∀ j, R.z j ∈ V → R.z (R.conjIndex2 j) ∈ V) → ∀ i,
      (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V := by
  intro n L T R V _ hV hng i hi
  classical
  have hOppositeColumn : ∀ l j, R.A l (R.conjIndex2 j) = - R.A l j := fun l j => by
    have := opposite_root_eq_neg R j _ (root_bracket_mem_torus R l)
    rw [root_eval_bracket_eq_cartan, root_eval_bracket_eq_cartan] at this
    exact_mod_cast this
  have key : ∀ N : ℕ, ∀ i (c : Fin R.m → ℤ), (∀ j, c j ≠ 0 → R.z j ∈ V) → (∑ j, (c j).natAbs) ≤ N →
      (fun k => R.A k i) = ∑ j, c j • (fun k => R.A k j) → R.z i ∈ V := by
    intro N
    induction N with
    | zero =>
      intro i c hc hN hu
      have h0 : ∀ j, c j = 0 := fun j => by
        have := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hN) j (Finset.mem_univ j)
        exact Int.natAbs_eq_zero.mp this
      have := congrFun hu i
      simp [h0, cartan_diag_eq_two] at this
    | succ N ih =>
      intro i c hc hN hu
      by_contra hzi
      have h2 : ∑ j, c j * R.A i j = 2 := by
        have := congrFun hu i
        rw [Finset.sum_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, cartan_diag_eq_two] at this
        exact this.symm
      obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℤ))
        (g := fun j => c j * R.A i j) (by simp [h2])
      have hcj : c j ≠ 0 := by
        rintro h
        simp [h] at hj
      have hBTermBound := hc j hcj
      have gen : ∀ (j' : Fin R.m) (ε : ℤ), R.z j' ∈ V → 0 < R.A j' i →
          (fun k => R.A k j') = ε • (fun k => R.A k j) → (ε = 1 ∧ 0 < c j ∨ ε = -1 ∧ c j < 0) → R.z i ∈ V := by
        intro j' ε hzPrimeMem2 hA hu' hε
        have hij : i ≠ j' := fun h => hzi (h ▸ hzPrimeMem2)
        obtain ⟨k, hk, himp⟩ := exists_difference_root R V hV i j' hij hA
        have hRootSub : (fun l => R.A l k) = (fun l => R.A l i) - (fun l => R.A l j') := funext fun l => by
          have := hk _ (root_bracket_mem_torus R l)
          rw [root_eval_bracket_eq_cartan, root_eval_bracket_eq_cartan, root_eval_bracket_eq_cartan] at this
          simp only [Pi.sub_apply]
          exact_mod_cast this
        set c' : Fin R.m → ℤ := fun l => c l - if l = j then ε else 0 with hc'
        have hsum : ∑ l, c' l • (fun k => R.A k l) = ∑ l, c l • (fun k => R.A k l) - ε • (fun k => R.A k j) := by
          simp only [hc', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
        have hZMemV : ∀ l, c' l ≠ 0 → R.z l ∈ V := by
          intro l hl
          by_cases hlj : l = j
          · rw [hlj]; exact hBTermBound
          · apply hc l
            simpa [hc', hlj] using hl
        have hlt : ∑ l, (c' l).natAbs < ∑ l, (c l).natAbs := by
          apply Finset.sum_lt_sum
          · intro l _
            by_cases hlj : l = j
            · subst hlj
              rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
              · simp only [hc', ite_true]; exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
              · simp only [hc', ite_true]
                rw [← Int.natAbs_neg, ← Int.natAbs_neg (c l)]
                exact (Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)).le
            · simp [hc', hlj]
          · refine ⟨j, Finset.mem_univ j, ?_⟩
            rcases hε with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
            · simp only [hc', ite_true]; exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
            · simp only [hc', ite_true]
              rw [← Int.natAbs_neg, ← Int.natAbs_neg (c j)]
              exact Int.natAbs_lt_natAbs_of_nonneg_of_lt (by omega) (by omega)
        have hRatioMem3 : R.z k ∈ V := ih k c' hZMemV (by omega) (by rw [hRootSub, hsum, ← hu, hu'])
        exact himp hRatioMem3 hzPrimeMem2
      rcases lt_or_gt_of_ne hcj with hneg | hpos
      · have hAEntry : R.A i j < 0 := by nlinarith
        have hA' : 0 < R.A i (R.conjIndex2 j) := by rw [hOppositeColumn]; omega
        refine hzi (gen (R.conjIndex2 j) (-1) (hng j hBTermBound) (cartan_pos_symm R i _ hA') ?_ (Or.inr ⟨rfl, hneg⟩))
        funext l
        simp [hOppositeColumn]
      · have hAEntry : 0 < R.A i j := by nlinarith
        exact hzi (gen j 1 hBTermBound (cartan_pos_symm R i j hAEntry) (by simp) (Or.inl ⟨rfl, hpos⟩))
  rw [Finsupp.mem_span_image_iff_linearCombination] at hi
  obtain ⟨l, hl, hli⟩ := hi
  refine key _ i (fun j => l j) (fun j hj => ?_) le_rfl ?_
  · have : j ∈ (l.support : Set (Fin R.m)) := Finsupp.mem_support_iff.mpr hj
    exact hl this
  · rw [← hli, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
    intro j
    exact zero_smul _ _

theorem root_span_criterion : SubgroupClosureAndRationality := mem_of_cartan_span

end PureShimura2.GeometricPointStabilizers
