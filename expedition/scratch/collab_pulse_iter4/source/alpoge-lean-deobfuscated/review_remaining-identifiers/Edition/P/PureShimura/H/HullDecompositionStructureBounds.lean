/- Reading edition
Develops adjoint and Killing-form identities over ℚ, ℝ and ℂ, then combines center–derived
splitting, admissible decompositions and absence of abelian ideals to prove the structural
bound package.
-/

import Mathlib
import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2
open Matrix
open _root_.PureShimura2.Lie (monoElt)

section
variable {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R]

theorem ad_add3 (x x' : Vec2 n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_smul6 (a : R) (x : Vec2 n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem ad_apply5 (x : Vec2 n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem structure_const_commutator2 (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem ad_mul_ad_expand (x x' : Vec2 n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem ad_bracket (x x' : Vec2 n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [ad_mul_ad_expand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have hWitness : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_apply5, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [ad_mul_ad_expand, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, structure_const_commutator2, Finset.smul_sum, smul_smul]
  have hd : ∀ v : Vec2 n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [hWitness, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem killing_eq_trace_ad (x x' : Vec2 n R) : x ⬝ᵥ killingMatrix2 L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [ad_mul_ad_expand]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [killingMatrix2, Matrix.of_apply]
  ring

theorem killing_symm3 (x x' : Vec2 n R) : x ⬝ᵥ killingMatrix2 L R *ᵥ x' = x' ⬝ᵥ killingMatrix2 L R *ᵥ x := by
  rw [killing_eq_trace_ad, killing_eq_trace_ad, Matrix.trace_mul_comm]

theorem killing_invariant2 (x b c : Vec2 n R) : x ⬝ᵥ killingMatrix2 L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ killingMatrix2 L R *ᵥ c := by
  rw [killing_eq_trace_ad, killing_eq_trace_ad, ad_bracket, ad_bracket]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem killing_add_right {n : ℕ} (L' : LieLattice2 n) (v x x' : Vec2 n ℚ) : v ⬝ᵥ killingMatrix2 L' ℚ *ᵥ (x + x') = v ⬝ᵥ killingMatrix2 L' ℚ *ᵥ x + v ⬝ᵥ killingMatrix2 L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem cast_int_lin_comb_three {n : ℕ} (p q r : ℤ) (b1 b2 matrixC : Vec2 n ℤ) :
    matrixCentralizer (p • b1 + q • b2 + r • matrixC) = (p : ℚ) • matrixCentralizer b1 + (q : ℚ) • matrixCentralizer b2 + (r : ℚ) • matrixCentralizer matrixC := by
  ext i
  simp [matrixCentralizer]

theorem orthogonal_sup_level (D : Datum2) (Z E U : RationalSubspace D.n) (N N' N'' : ℕ)
    (hKillingOrthE : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0) (hKillingOrthU : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0)
    (one_le_Co : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0)
    (hDataZ : D.PrimePowerOrbitLocalSpec Z N) (hE : D.PrimePowerOrbitLocalSpec E N') (hU : D.PrimePowerOrbitLocalSpec U N'') : D.PrimePowerOrbitLocalSpec (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := hDataZ
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨hUE, hCombined3⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [killing_symm3]; exact hKillingOrthE b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [killing_symm3]; exact hKillingOrthU b hb a ha
  have hOrthUE : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [killing_symm3]; exact one_le_Co b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) hUE, fun a => ?_⟩
  obtain ⟨b1, m1, hm2⟩ := f1 a
  obtain ⟨b2, hMem, hThird⟩ := f2 a
  obtain ⟨matrixC, hNTwo, hNThree⟩ := hCombined3 a
  refine ⟨((N' * N'' : ℕ) : ℤ) • b1 + ((N * N'' : ℕ) : ℤ) • b2 + ((N * N' : ℕ) : ℤ) • matrixC, ?_, ?_⟩
  · rw [cast_int_lin_comb_three]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right hMem))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right hNTwo))
  · intro x hx
    obtain ⟨y, hy, zPart, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, ePart, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [cast_int_lin_comb_three, killing_add_right, killing_add_right]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • matrixCentralizer a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b1 + (((N * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b2 +
        (((N * N' : ℕ) : ℤ) : ℚ) • matrixCentralizer matrixC)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ xz = 0 := by
      have h1 := hm2 xz hxz
      have h2 := s1 _ hMem _ hxz
      have h3 := s2 _ hNTwo _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • matrixCentralizer a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b1 + (((N * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b2 +
        (((N * N' : ℕ) : ℤ) : ℚ) • matrixCentralizer matrixC)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ ePart = 0 := by
      have h1 := hThird ePart hxe
      have h2 := hKillingOrthE _ m1 _ hxe
      have h3 := hOrthUE _ hNTwo _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • matrixCentralizer a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b1 + (((N * N'' : ℕ) : ℤ) : ℚ) • matrixCentralizer b2 +
        (((N * N' : ℕ) : ℤ) : ℚ) • matrixCentralizer matrixC)) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ zPart = 0 := by
      have h1 := hNThree zPart hxu
      have h2 := hKillingOrthU _ m1 _ hxu
      have h3 := one_le_Co _ hMem _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def ratToRealLinear3 (n : ℕ) : Vec2 n ℚ →ₗ[ℚ] Vec2 n ℝ where
  toFun := countable_algebraicClosure_rat
  map_add' x x' := by ext i; simp [countable_algebraicClosure_rat]
  map_smul' a x := by ext i; simp [countable_algebraicClosure_rat, Rat.smul_def]

theorem ratToRealLinear_apply (x : Vec2 n ℚ) : ratToRealLinear3 n x = countable_algebraicClosure_rat x := rfl

theorem ratCast_eq_algebraMap_comp (x : Vec2 n ℚ) : countable_algebraicClosure_rat x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [countable_algebraicClosure_rat]

theorem realify_span (s : Set (Vec2 n ℚ)) : project2 (Submodule.span ℚ s) = Submodule.span ℝ (countable_algebraicClosure_rat '' s) := by
  unfold project2
  have h1 : (countable_algebraicClosure_rat '' (Submodule.span ℚ s : Set (Vec2 n ℚ))) = ((Submodule.span ℚ (ratToRealLinear3 n '' s) : Submodule ℚ (Vec2 n ℝ)) : Set (Vec2 n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrank_realify (W : RationalSubspace n) : Module.finrank ℝ (project2 W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → Vec2 n ℚ := fun i => (b i : Vec2 n ℚ)
  have hWitness : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr hWitness
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : project2 W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [realify_span, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem realify_mono {A B : RationalSubspace n} (h : A ≤ B) : project2 A ≤ project2 B :=
  Submodule.span_mono (Set.image_mono h)

theorem realify_sup (A B : RationalSubspace n) : project2 (A ⊔ B) = project2 A ⊔ project2 B := by
  refine le_antisymm ?_ (sup_le (realify_mono le_sup_left) (realify_mono le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← ratToRealLinear_apply, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem realify_inf (A B : RationalSubspace n) : project2 (A ⊓ B) = project2 A ⊓ project2 B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (realify_mono inf_le_left) (realify_mono inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (project2 A) (project2 B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← realify_sup, finrank_realify, finrank_realify, finrank_realify] at h1
  rw [finrank_realify]
  omega

theorem realify_top : project2 (⊤ : RationalSubspace n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_realify, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem hull_is_sub_and_mem (D : Datum2) (y : Vec2 D.n ℝ) : D.Sub (D.partner y) ∧ y ∈ project2 (D.partner y) := by
  let S : Set (RationalSubspace D.n) := {U | D.Sub U ∧ y ∈ project2 U}
  have top : (⊤ : RationalSubspace D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [realify_top]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, hMin⟩ := (wellFounded_lt (α := RationalSubspace D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [realify_inf]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := hMin _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra hNonzero
      exact this (lt_of_le_of_ne inf_le_left hNonzero)
    rw [← e]
    exact inf_le_right
  have hm : D.partner y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R]

theorem ad_mulVec_antisymm3 (x x' : Vec2 n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_apply5, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem ad_complex_cast_mulVec {n : ℕ} (L : LieLattice2 n) (x x' : Vec2 n ℚ) :
    ad L ℂ (permutationTags (countable_algebraicClosure_rat x)) *ᵥ permutationTags (countable_algebraicClosure_rat x') = permutationTags (countable_algebraicClosure_rat (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [permutationTags, countable_algebraicClosure_rat, Matrix.mulVec, dotProduct, ad_apply5]
  push_cast
  rfl

theorem eq_zero_of_complex_cast_eq_zero {n : ℕ} {x : Vec2 n ℚ} (h : permutationTags (countable_algebraicClosure_rat x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [permutationTags, countable_algebraicClosure_rat] using this

theorem mem_centralizer_iff5 {D : Datum2} {U : RationalSubspace D.n} {z : Vec2 D.n ℚ} : z ∈ D.lieCenter U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold Datum2.lieCenter
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem killing_centralizer_derived_eq_zero (D : Datum2) (U : RationalSubspace D.n) (e b : Vec2 D.n ℚ) (he : e ∈ D.lieCenter U) (hb : b ∈ D.shiftDerivation U) :
    e ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := by
  unfold Datum2.shiftDerivation at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [killing_invariant2, ad_mulVec_antisymm3, mem_centralizer_iff5.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu hWitness => rw [killing_add_right, hu, hWitness, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem inf_centralizer_eq_bot (D : Datum2) (U : RationalSubspace D.n) (hU : IsSemisimpleSubalgebra D.L (degreeBlock U)) : U ⊓ D.lieCenter U = ⊥ := by
  have hz : ∀ a ∈ degreeBlock U, ∀ b ∈ degreeBlock (U ⊓ D.lieCenter U), monoElt D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold degreeBlock at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold degreeBlock at ha
      induction ha using Submodule.span_induction with
      | mem v hWitness =>
        obtain ⟨v, hWitness, rfl⟩ := hWitness
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [ad_complex_cast_mulVec, mem_centralizer_iff5.mp hw.2 v hWitness]
        ext i
        simp [permutationTags, countable_algebraicClosure_rat]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu hWitness =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [ad_add3, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu hWitness).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [ad_smul6, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu hWitness =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu hWitness).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : degreeBlock (U ⊓ D.lieCenter U) ≤ degreeBlock U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (degreeBlock (U ⊓ D.lieCenter U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : permutationTags (countable_algebraicClosure_rat w) ∈ degreeBlock (U ⊓ D.lieCenter U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (eq_zero_of_complex_cast_eq_zero ((Submodule.mem_bot ℂ).mp this))

theorem derived_le_sup_derived (D : Datum2) (y : Vec2 D.n ℝ) (𝔢 U : RationalSubspace D.n) (hm' : D.partner y = traceOrthogonalCenter y ⊔ (𝔢 ⊔ U)) (hSub5 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.shiftDerivation (D.partner y) ≤ 𝔢 ⊔ D.shiftDerivation U := by
  have hW : 𝔢 ⊔ U ≤ D.partner y := by rw [hm']; exact le_sup_right
  have hCentral5 : ∀ z ∈ traceOrthogonalCenter y, ∀ w ∈ D.partner y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    mem_centralizer_iff5.mp (Submodule.mem_inf.mp (show z ∈ D.partner y ⊓ D.lieCenter (D.partner y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.shiftDerivation U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', hLeftMem2, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' hLeftMem2 u hu).2
    rw [ad_add3, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (hSub5 e he e' hLeftMem2) (by unfold Datum2.shiftDerivation; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.shiftDerivation (D.partner y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [ad_mulVec_antisymm3, hCentral5 z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := hCentral5 z' hz' w (hW hw)
  rw [ad_add3, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem kernel_test_bound_of_admissible (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (hr : D.partner y = traceOrthogonalCenter y ⊔ D.shiftDerivation (D.partner y)) (𝔢 U : RationalSubspace D.n)
    (hd : isAdmissible y U 𝔢) (hU : IsSemisimpleSubalgebra D.L (degreeBlock U)) (N N' N'' : ℕ) (h1 : D.PrimePowerOrbitLocalSpec (traceOrthogonalCenter y) N) (h2 : D.PrimePowerOrbitLocalSpec 𝔢 N')
    (h3 : D.PrimePowerOrbitLocalSpec U N'') : D.KernelTestBounds y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := hull_is_sub_and_mem D y
  obtain ⟨hex, htU, hsum, hInCenter, -⟩ := hd
  obtain ⟨⟨⟨-, hSub5, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hImageSub4, -⟩, -⟩ := htU
  have hm' : D.partner y = traceOrthogonalCenter y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have hCentral5 : ∀ z ∈ traceOrthogonalCenter y, z ∈ D.lieCenter (D.partner y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.partner y ⊓ D.lieCenter (D.partner y) from hz)).2
  have he : 𝔢 ≤ D.shiftDerivation (D.partner y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.shiftDerivation (D.partner y) := by rw [← hsum]; exact le_sup_right
  have hKillingOrthE : ∀ a ∈ traceOrthogonalCenter y, ∀ b ∈ 𝔢, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    killing_centralizer_derived_eq_zero D (D.partner y) a b (hCentral5 a ha) (he hb)
  have hKillingOrthU : ∀ a ∈ traceOrthogonalCenter y, ∀ b ∈ U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    killing_centralizer_derived_eq_zero D (D.partner y) a b (hCentral5 a ha) (hu hb)
  have hbot := inf_centralizer_eq_bot D U hU
  have hdU : D.shiftDerivation U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hImageSub4 x hx x' hx')
  have one_le_Co : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [ad_mulVec_antisymm3, mem_centralizer_iff5.mp (hInCenter ha) b hb, neg_zero], mem_centralizer_iff5.mp (hInCenter ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.shiftDerivation U := derived_le_sup_derived D y 𝔢 U hm' hSub5 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.lieCenter U := Submodule.mem_inf.mpr ⟨hpU, hInCenter hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact killing_centralizer_derived_eq_zero D U a q (hInCenter ha) hq
  refine ⟨D.partner y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.partner y = traceOrthogonalCenter y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact orthogonal_sup_level D _ _ _ N N' N'' hKillingOrthE hKillingOrthU one_le_Co h1 h2 h3

def HullSplitsCenterDerived : Prop := ∀ D : Datum2, ∀ y ∈ D.X, D.partner y = traceOrthogonalCenter y ⊔ D.shiftDerivation (D.partner y)
def CenterSpannedByIntegralEigen : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y ∈ D.X,
  degreeBlock (traceOrthogonalCenter y) ≤ Submodule.span ℂ {z ∈ degreeBlock (traceOrthogonalCenter y) | residualTerm2 c (ad D.L ℂ z)}
def AdmissibleDecompositionExists : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∃ 𝔢 U, isAdmissible (D := D) y U 𝔢
def AdmissiblePartsSemisimple : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ 𝔢 U, isAdmissible (D := D) y U 𝔢 → IsSemisimpleSubalgebra D.L (degreeBlock 𝔢) ∧ IsSemisimpleSubalgebra D.L (degreeBlock U)

theorem structure_bounds_of_parts : HullSplitsCenterDerived → CenterSpannedByIntegralEigen → AdmissibleDecompositionExists → AdmissiblePartsSemisimple → poincareSeriesConvergence := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      kernel_test_bound_of_admissible D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : LieLattice2 n)

theorem killing_real_cast2 (u v : Vec2 n ℚ) : countable_algebraicClosure_rat u ⬝ᵥ killingMatrix2 L ℝ *ᵥ countable_algebraicClosure_rat v = ((u ⬝ᵥ killingMatrix2 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [countable_algebraicClosure_rat, killingMatrix2, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem ad_real_cast_mulVec (x x' : Vec2 n ℚ) : ad L ℝ (countable_algebraicClosure_rat x) *ᵥ countable_algebraicClosure_rat x' = countable_algebraicClosure_rat (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [countable_algebraicClosure_rat, Matrix.mulVec, dotProduct, ad_apply5]
  push_cast
  rfl

theorem bracket_realify_mem (V W : RationalSubspace n) (T : Submodule ℝ (Vec2 n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, countable_algebraicClosure_rat (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ project2 V, ∀ b ∈ project2 W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold project2 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold project2 at ha
    induction ha using Submodule.span_induction with
    | mem v hWitness =>
      obtain ⟨v, hWitness, rfl⟩ := hWitness
      rw [ad_real_cast_mulVec]
      exact h v hWitness w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu hWitness => rw [ad_add3, Matrix.add_mulVec]; exact T.add_mem hu hWitness
    | smul c u _ hu => rw [ad_smul6, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu hWitness => rw [Matrix.mulVec_add]; exact T.add_mem hu hWitness
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem ad_real_leibniz (y a b : Vec2 n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [ad_bracket, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem eq_zero_of_killing_orthogonal_stable (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (V : RationalSubspace D.n)
    (hV : ∀ x ∈ project2 V, ad D.L ℝ y *ᵥ x ∈ project2 V) (u : Vec2 D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have hOrth : ∀ w ∈ project2 V, countable_algebraicClosure_rat u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold project2 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hWitness, rfl⟩ := hw
      rw [killing_real_cast2, h0 v hWitness, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : countable_algebraicClosure_rat u ∈ project2 V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ countable_algebraicClosure_rat u ∈ project2 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (project2 V).add_mem hcu ((project2 V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra hNonzero
  have hx : countable_algebraicClosure_rat u ≠ 0 := by
    intro h
    apply hNonzero
    ext i
    have := congrFun h i
    simpa [countable_algebraicClosure_rat] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, hOrth _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem ad_stable_hull (D : Datum2) (y : Vec2 D.n ℝ) : ∀ x ∈ project2 (D.partner y), ad D.L ℝ y *ᵥ x ∈ project2 (D.partner y) := by
  obtain ⟨hsub, hrs⟩ := hull_is_sub_and_mem D y
  have hAdClosed : ∀ x ∈ D.partner y, ∀ x' ∈ D.partner y, countable_algebraicClosure_rat (ad D.L ℚ x *ᵥ x') ∈ project2 (D.partner y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => bracket_realify_mem D.L _ _ (project2 (D.partner y)) hAdClosed y hrs x hx

theorem ad_stable_derived_hull (D : Datum2) (y : Vec2 D.n ℝ) : ∀ x ∈ project2 (D.shiftDerivation (D.partner y)), ad D.L ℝ y *ᵥ x ∈ project2 (D.shiftDerivation (D.partner y)) := by
  set M := D.partner y with hMDef
  have hStable2 := ad_stable_hull D y
  have hShiftDef4 : D.shiftDerivation M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, countable_algebraicClosure_rat (ad D.L ℚ x *ᵥ x') ∈ project2 (D.shiftDerivation M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [hShiftDef4]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [hShiftDef4, realify_span] at hx
  rw [hShiftDef4, realify_span]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← ad_real_cast_mulVec, ad_real_leibniz]
    have hca : countable_algebraicClosure_rat a ∈ project2 M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : countable_algebraicClosure_rat b ∈ project2 M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := realify_span (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← hShiftDef4] at e
    rw [← e]
    exact (project2 (D.shiftDerivation M)).add_mem (bracket_realify_mem D.L M M _ hgd _ hca _ (hStable2 _ hcb))
      (bracket_realify_mem D.L M M _ hgd _ (hStable2 _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hWitness => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hWitness
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem mem_centralizer_of_mem_center (D : Datum2) (y : Vec2 D.n ℝ) : ∀ z ∈ traceOrthogonalCenter y, z ∈ D.lieCenter (D.partner y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.partner y ⊓ D.lieCenter (D.partner y) from hz)).2

theorem center_inf_derived_eq_bot (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) : traceOrthogonalCenter y ⊓ D.shiftDerivation (D.partner y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (eq_zero_of_killing_orthogonal_stable D y hy _ (ad_stable_derived_hull D y) u hu2
    fun v hWitness => killing_centralizer_derived_eq_zero D (D.partner y) u v (mem_centralizer_of_mem_center D y u hu1) hWitness)

theorem hull_splits_center_derived : HullSplitsCenterDerived := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := hull_is_sub_and_mem D y
  have hStable2 := ad_stable_hull D y
  have hPartnerSpec := center_inf_derived_eq_bot D y hy
  set M := D.partner y with hMDef
  have hShiftDef4 : D.shiftDerivation M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hShiftLe : D.shiftDerivation M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have hCenterLeM : traceOrthogonalCenter y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.partner y ⊓ D.lieCenter (D.partner y) from hz)).1
  let B := Matrix.toBilin' (killingMatrix2 D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.shiftDerivation M) ≤ traceOrthogonalCenter y := by
    intro u hu
    obtain ⟨huM, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.shiftDerivation M, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = 0 := by
      intro v hWitness
      have : Matrix.toBilin' (killingMatrix2 D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v hWitness
      rw [Matrix.toBilin'_apply'] at this
      rw [killing_symm3]
      exact this
    refine Submodule.mem_inf.mpr ⟨huM, mem_centralizer_iff5.mpr fun a ha => ?_⟩
    refine eq_zero_of_killing_orthogonal_stable D y hy M hStable2 _ (hsub a ha u huM) fun b hb => ?_
    rw [ad_mulVec_antisymm3, neg_dotProduct, ← killing_invariant2, ho _ (by rw [hShiftDef4]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.shiftDerivation M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ traceOrthogonalCenter y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (traceOrthogonalCenter y) (D.shiftDerivation M)
  rw [hPartnerSpec, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have hCombined3 : D.n ≤ Module.finrank ℚ (D.shiftDerivation M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.shiftDerivation M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have hFinrankSupLeN : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have hFinrankInfLeCenter : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(traceOrthogonalCenter y) := Submodule.finrank_mono hK'
  have hle : traceOrthogonalCenter y ⊔ D.shiftDerivation M ≤ M := sup_le hCenterLeM hShiftLe
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem bracket_complexify_mem {n : ℕ} (L : LieLattice2 n) (V W : RationalSubspace n) (T : Submodule ℂ (Vec2 n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, permutationTags (countable_algebraicClosure_rat (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ degreeBlock V, ∀ b ∈ degreeBlock W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold degreeBlock at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold degreeBlock at ha
    induction ha using Submodule.span_induction with
    | mem v hWitness =>
      obtain ⟨v, hWitness, rfl⟩ := hWitness
      rw [ad_complex_cast_mulVec]
      exact h v hWitness w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu hWitness => rw [ad_add3, Matrix.add_mulVec]; exact T.add_mem hu hWitness
    | smul c u _ hu => rw [ad_smul6, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu hWitness => rw [Matrix.mulVec_add]; exact T.add_mem hu hWitness
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem complexify_isLieSub (D : Datum2) (V : RationalSubspace D.n) (hV : D.Sub V) : PureShimura2.Lie.Sub D.L (degreeBlock V) := fun a ha b hb =>
  bracket_complexify_mem D.L V V (degreeBlock V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def AdmissiblePartsNoAbelianIdeals : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ 𝔢 U, isAdmissible (D := D) y U 𝔢 →
  (∀ I ≤ degreeBlock 𝔢, (∀ a ∈ degreeBlock 𝔢, ∀ b ∈ I, monoElt D.L ℂ a b ∈ I) → (∀ a ∈ I, Intertwining2 D.L a I) → I = ⊥) ∧
  (∀ I ≤ degreeBlock U, (∀ a ∈ degreeBlock U, ∀ b ∈ I, monoElt D.L ℂ a b ∈ I) → (∀ a ∈ I, Intertwining2 D.L a I) → I = ⊥)

theorem parts_semisimple_of_no_abelian_ideals (h : AdmissiblePartsNoAbelianIdeals) : AdmissiblePartsSemisimple := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, hSub5, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hImageSub4, -⟩, -⟩ := htU
  exact ⟨⟨complexify_isLieSub D 𝔢 hSub5, h2.1⟩, ⟨complexify_isLieSub D U hImageSub4, h2.2⟩⟩

theorem structure_bounds_of_no_abelian_ideals (hz : CenterSpannedByIntegralEigen) (he : AdmissibleDecompositionExists) (hk : AdmissiblePartsNoAbelianIdeals) : poincareSeriesConvergence :=
  structure_bounds_of_parts hull_splits_center_derived hz he (parts_semisimple_of_no_abelian_ideals hk)

theorem ad_stable_of_torsion_compat (D : Datum2) (V : RationalSubspace D.n) (y : Vec2 D.n ℝ) (h : D.TorsionMatrixCompatibility V y) : ∀ x ∈ project2 V, ad D.L ℝ y *ᵥ x ∈ project2 V := by
  intro x hx
  unfold project2 at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, hWitness, rfl⟩ := hw
    exact h.2.2 v hWitness
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hWitness => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hWitness
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem admissible_parts_properties (D : Datum2) (y : Vec2 D.n ℝ) (hy : y ∈ D.X) (𝔢 U : RationalSubspace D.n) (hd : isAdmissible y U 𝔢) :
    U ⊓ D.lieCenter U = ⊥ ∧ 𝔢 ⊓ D.lieCenter 𝔢 = ⊥ ∧ U ≤ D.shiftDerivation U ∧ 𝔢 ≤ D.shiftDerivation 𝔢 := by
  have hr := hull_splits_center_derived D y hy
  have hPartnerSpec := center_inf_derived_eq_bot D y hy
  obtain ⟨hsub, -⟩ := hull_is_sub_and_mem D y
  obtain ⟨hex, htU, hsum, hInCenter, -⟩ := hd
  obtain ⟨⟨⟨-, hSub5, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hImageSub4, -⟩, -⟩ := htU
  have hm' : D.partner y = traceOrthogonalCenter y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have hShiftLe : D.shiftDerivation (D.partner y) ≤ D.partner y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.shiftDerivation (D.partner y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.shiftDerivation (D.partner y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [ad_mulVec_antisymm3, mem_centralizer_iff5.mp (hInCenter ha) b hb, neg_zero], mem_centralizer_iff5.mp (hInCenter ha) b hb⟩
  have key : ∀ c ∈ D.shiftDerivation (D.partner y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ traceOrthogonalCenter y := by
      refine Submodule.mem_inf.mpr ⟨hShiftLe hcd, mem_centralizer_iff5.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, hLeftMem2, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [ad_mulVec_antisymm3, mem_centralizer_iff5.mp (mem_centralizer_of_mem_center D y z hz) c (hShiftLe hcd), neg_zero]
      rw [ad_add3, ad_add3, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e hLeftMem2, h2 u hu', add_zero, add_zero]
    have : c ∈ traceOrthogonalCenter y ⊓ D.shiftDerivation (D.partner y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [hPartnerSpec] at this
    exact (Submodule.mem_bot ℚ).mp this
  have hInterCenterBot : U ⊓ D.lieCenter U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, hCommute33⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => mem_centralizer_iff5.mp hCommute33 b hb))
  have hCompat7 : 𝔢 ⊓ D.lieCenter 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, hCommute33⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => mem_centralizer_iff5.mp hCommute33 a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.shiftDerivation U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hImageSub4 x hx x' hx')
  have hSpanLeE : D.shiftDerivation 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hSub5 x hx x' hx')
  refine ⟨hInterCenterBot, hCompat7, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.shiftDerivation U := derived_le_sup_derived D y 𝔢 U hm' hSub5 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.lieCenter U := Submodule.mem_inf.mpr ⟨hpU, hInCenter hp⟩
    rw [hInterCenterBot] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have hPartnerEqSup : D.partner y = traceOrthogonalCenter y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have hCommute33 : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.shiftDerivation 𝔢 := derived_le_sup_derived D y U 𝔢 hPartnerEqSup hImageSub4 hCommute33 (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpMemE : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (hSpanLeE hq)
    have : p ∈ 𝔢 ⊓ D.lieCenter 𝔢 := Submodule.mem_inf.mpr ⟨hpMemE, mem_centralizer_iff5.mpr fun a ha => (hc a ha p hp).1⟩
    rw [hCompat7] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def StableSubNoAbelianIdeals : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ V : RationalSubspace D.n, D.Sub V → (∀ x ∈ project2 V, ad D.L ℝ y *ᵥ x ∈ project2 V) →
  V ≤ D.shiftDerivation V → V ⊓ D.lieCenter V = ⊥ → ∀ I ≤ degreeBlock V, (∀ a ∈ degreeBlock V, ∀ b ∈ I, monoElt D.L ℂ a b ∈ I) → (∀ a ∈ I, Intertwining2 D.L a I) → I = ⊥

theorem no_abelian_ideals_of_stable_sub2 (h : StableSubNoAbelianIdeals) : AdmissiblePartsNoAbelianIdeals := by
  intro D y hy 𝔢 U hd
  obtain ⟨hInterCenterBot, hCompat7, hUConstruction, pE⟩ := admissible_parts_properties D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨hESpec, -⟩, -⟩ := hex
  obtain ⟨hUSpec, -⟩ := htU
  exact ⟨h D y hy 𝔢 hESpec.2.1 (ad_stable_of_torsion_compat D 𝔢 y hESpec) pE hCompat7, h D y hy U hUSpec.2.1 (ad_stable_of_torsion_compat D U y hUSpec) hUConstruction hInterCenterBot⟩

theorem structure_bounds_of_stable_sub (hz : CenterSpannedByIntegralEigen) (he : AdmissibleDecompositionExists) (hs : StableSubNoAbelianIdeals) : poincareSeriesConvergence := structure_bounds_of_no_abelian_ideals hz he (no_abelian_ideals_of_stable_sub2 hs)

end PureShimura2.BinaryPolynomial2
