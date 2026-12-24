/- Reading edition
Develops the bracket and Galois twisting operations on complex vectors, generated
subalgebras of sl2 generator families, and their split gadget axioms, deriving weight
symmetries under conjugation and automorphisms.
-/

import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
variable {n m r : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

abbrev IsIntegralAutomorph := ℂ ≃+* ℂ
def powAct : IsIntegralAutomorph := starRingAut
theorem sq_sub_mem_ideal (a : ℂ) : powAct a = star a := rfl
variable (L) in
def B : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ := LinearMap.mk₂ ℂ (fun x y => ad L ℂ x *ᵥ y) (fun x y z => by rw [ad_add, add_mulVec])
  (fun c x y => by rw [ad_smul, smul_mulVec]) (fun _ _ _ => mulVec_add _ _ _) fun _ _ _ => mulVec_smul _ _ _
def S (σ : IsIntegralAutomorph) : Vec2 n ℂ →ₛₗ[σ.toRingHom] Vec2 n ℂ :=
  ⟨⟨fun x => σ ∘ x, fun _ _ => funext fun _ => map_add σ _ _⟩, fun _ _ => funext fun _ => map_mul σ _ _⟩
def Support2 (E : IntermediateField ℚ ℂ) (x : Vec2 n ℂ) : Prop := ∀ k, x k ∈ E
def Place2 (E : IntermediateField ℚ ℂ) (σ ρ : IsIntegralAutomorph) : Prop := ∀ a ∈ E, star a = a → σ a = ρ a
section
variable (σ ρ : IsIntegralAutomorph) (x y z : Vec2 n ℂ)
theorem bracket_apply : B L x y = ad L ℂ x *ᵥ y := rfl
theorem bracket_antisymm : B L x y = -B L y x := ad_mul_vec_antisymm x y
theorem bracket_self : B L x x = 0 := ad_mulVec_self x
theorem map_log_jacobian_det : B L x (B L y z) = B L (B L x y) z + B L y (B L x z) := base_scale_input x y z
theorem galoisMap_smul (c : ℂ) : S σ (c • x) = σ c • S σ x := funext fun _ => map_mul σ _ _
theorem galoisMap_bracket : S σ (B L x y) = B L (S σ x) (S σ y) := funext fun i =>
  show σ ((ad L ℂ x *ᵥ y) i) = (ad L ℂ (σ ∘ x) *ᵥ σ ∘ y) i by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem galoisMap_mulVec (M : Matrix (Fin m) (Fin n) ℂ) : S σ (M *ᵥ x) = M.map σ *ᵥ S σ x := funext fun i =>
  show σ ((M *ᵥ x) i) = (M.map σ *ᵥ σ ∘ x) i by simp [mulVec, dotProduct]
theorem galoisMap_galoisMap : S σ (S ρ x) = S (ρ.trans σ) x := rfl
theorem galoisMap_symm_galoisMap : S σ.symm (S σ x) = x := funext fun _ => σ.symm_apply_apply _
theorem galoisMap_galoisMap_symm : S σ (S σ.symm x) = x := funext fun _ => σ.apply_symm_apply _
theorem conjMap_conjMap : S powAct (S powAct x) = x := funext fun _ => star_star _
theorem conjMap_ofReal (y : Vec2 n ℝ) : S powAct (permutationTags y) = permutationTags y := funext fun _ => conj_ofReal _
theorem ofReal_ad_mulVec (u v : Vec2 n ℝ) : permutationTags (ad L ℝ u *ᵥ v) = B L (permutationTags u) (permutationTags v) := by rw [bracket_apply, ad_complexify, complexify_mulVec2]
theorem ofReal_injective2 : Function.Injective (permutationTags (n := n)) := fun _ _ e => funext fun i => ofReal_injective (congrFun e i)
variable {σ ρ x y z}
theorem galoisMap_ne_zero (h : x ≠ 0) : S σ x ≠ 0 := fun e => h (by rw [← galoisMap_symm_galoisMap σ x, e, map_zero])
theorem real_ceiling_bound (h : S powAct x = x) : ∃ y, permutationTags y = x := ⟨fun i => (x i).re, funext fun i => conj_eq_iff_re.1 (congrFun h i)⟩
theorem Support2.congr (h : Support2 E x) (a : ∀ a ∈ E, ρ a = σ a) : S ρ x = S σ x := funext fun k => a _ (h k)
theorem Support2.conj (h : Support2 E x) (a : ∀ a ∈ E, ρ a = star (σ a)) : S ρ x = S powAct (S σ x) := funext fun k => a _ (h k)
theorem Support2.swapLabel (h : Support2 E x) (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) : S powAct (S σ x) = S σ (S powAct x) := funext fun k => (cm.2.2 σ _ (h k)).2.symm
theorem Support2.add (h : Support2 E x) (h' : Support2 E y) : Support2 E (x + y) := fun k => add_mem (h k) (h' k)
theorem Support2.smul {c : ℂ} (a : c ∈ E) (h : Support2 E x) : Support2 E (c • x) := fun k => mul_mem a (h k)
theorem Support2.monoElt (h : Support2 E x) (h' : Support2 E y) : Support2 E (B L x y) := fun i =>
  show ∑ k, ad L ℂ x i k * y k ∈ E from sum_mem fun k _ => mul_mem (by
    rw [ad, Matrix.sum_apply]
    exact sum_mem fun l _ => mul_mem (h l) (intCast_mem E _)) (h' k)
theorem conj_eigenvector_neg_weight {J : Vec2 n ℝ} {μ : ℤ} (h : B L (permutationTags J) x = (I * μ) • x) : B L (permutationTags J) (S powAct x) = (I * (-μ : ℤ)) • S powAct x := by
  rw [← conjMap_ofReal J, ← galoisMap_bracket, h, galoisMap_smul, sq_sub_mem_ideal]; simp
theorem int_eq_of_imaginary_smul {μ ν : ℤ} (h : (I * μ) • x = (I * ν) • x) (d : x ≠ 0) : μ = ν :=
  Int.cast_injective (mul_left_cancel₀ I_ne_zero (smul_left_injective ℂ d h))
theorem star_mem_of_cm (cm : IsSpecialPoint E) {a : ℂ} (h : a ∈ E) : star a ∈ E := (cm.2.2 powAct a h).1
theorem Place2.symm (h : Place2 E σ ρ) : Place2 E ρ σ := fun u v w => (h u v w).symm
theorem Place2.eq_zero_of_zsmul_eq_zero (cm : IsSpecialPoint E) (h : Place2 E σ ρ) : (∀ a ∈ E, ρ a = σ a) ∨ ∀ a ∈ E, ρ a = star (σ a) := by
  obtain ⟨b, hbMem, hbStarNe⟩ := cm.2.1
  obtain ⟨d, d1, d2, d3⟩ : ∃ d ∈ E, d ≠ 0 ∧ star d = -d := ⟨b - star b, sub_mem hbMem (star_mem_of_cm cm hbMem),
    fun e => hbStarNe (conj_eq_iff_im.1 (sub_eq_zero.1 e).symm), by simp⟩
  have k := h (d * d) (mul_mem d1 d1) (by simp [d3])
  have u : ∀ a ∈ E, σ a + star (σ a) = ρ a + ρ (star a) ∧ σ d * (σ a - star (σ a)) = ρ d * (ρ a - ρ (star a)) := fun a m => by
    rw [← (cm.2.2 σ a m).2, ← map_add, ← map_add, ← map_sub, ← map_sub, ← map_mul, ← map_mul]
    exact ⟨h _ (add_mem m (star_mem_of_cm cm m)) (by simp [add_comm]), h _ (mul_mem d1 (sub_mem m (star_mem_of_cm cm m))) (by
      rw [star_mul', d3, star_sub, star_star]; ring)⟩
  have z : (2 : ℂ) * ρ d ≠ 0 := mul_ne_zero two_ne_zero ((map_ne_zero ρ).2 d2)
  rw [map_mul, map_mul] at k
  refine (mul_self_eq_mul_self_iff.1 k).imp (fun e a m => mul_left_cancel₀ z ?_) fun e a m => mul_left_cancel₀ z ?_
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
  · linear_combination -(ρ d * (u a m).1) - (u a m).2 + (σ a - star (σ a)) * e
end

theorem sum_product_of_injective_placement (cm : IsSpecialPoint E) : ∃ θ ∈ E, IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : IsIntegralAutomorph, σ θ = ρ θ → Place2 E σ ρ) ∧
    ∃ T : Finset IsIntegralAutomorph, (∀ ρ : IsIntegralAutomorph, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ := by
  have := cm.1
  let K : IntermediateField ℚ ℂ := E ⊓ (powAct.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField
    fun q => map_ratCast powAct q
  have : FiniteDimensional ℚ K := .of_injective (IntermediateField.inclusion (inf_le_left : K ≤ E)).toLinearMap
    (IntermediateField.inclusion_injective inf_le_left)
  obtain ⟨t, ht⟩ := Field.exists_primitive_element ℚ K
  have al : IsAlgebraic ℤ (t : ℂ) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).algebraMap (A := ℂ))
  obtain ⟨N, hNPos, hN⟩ := al.exists_integral_multiple
  have t2 : star (t : ℂ) = t := t.2.2
  refine ⟨N • t, zsmul_mem t.2.1 N, hN, by rw [star_zsmul, t2], fun σ ρ e a a1 a2 => ?_, ?_⟩
  · rw [map_zsmul, map_zsmul] at e
    have : K ≤ (σ.toRingHom.eqLocusField ρ.toRingHom).toIntermediateField fun q =>
        (map_ratCast σ q).trans (map_ratCast ρ q).symm := by
      rw [← IntermediateField.lift_top ℚ K, ← ht, IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
      exact smul_right_injective ℂ hNPos e
    exact this ⟨a1, a2⟩
  · obtain ⟨p, p1, p2⟩ := hN
    generalize N • (t : ℂ) = θ at *
    have f : (Set.range fun σ : IsIntegralAutomorph => σ θ).Finite := (p.rootSet_finite ℂ).subset (by
      rintro _ ⟨σ, rfl⟩
      exact (Polynomial.mem_rootSet_of_ne p1.ne_zero).2 ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom θ p).trans
        ((congrArg _ p2).trans (map_zero _))))
    obtain ⟨s, hs⟩ := (Set.surjOn_image (fun σ : IsIntegralAutomorph => σ θ) Set.univ).exists_bijOn_subset
    have g := (f.subset (Set.image_subset_range _ s)).of_finite_image hs.2.injOn
    exact ⟨g.toFinset, fun ρ => (hs.2.surjOn ⟨ρ, trivial, rfl⟩).imp fun σ a => ⟨g.mem_toFinset.2 a.1, a.2⟩,
      fun σ a ρ b => hs.2.injOn (g.mem_toFinset.1 a) (g.mem_toFinset.1 b)⟩

section
variable {V W : Submodule ℂ (Vec2 n ℂ)} {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} {x y : Vec2 n ℂ} {σ ρ : IsIntegralAutomorph}
variable (L V W) in
def translateWitt : Submodule ℂ (Vec2 n ℂ) := ⨅ v ∈ V, W.comap ((B L).flip v)
theorem mem_transporter_iff : x ∈ translateWitt L V W ↔ ∀ v ∈ V, B L x v ∈ W := by simp [translateWitt, Submodule.mem_iInf]
theorem translate_transcendental (h : W ≤ V) : Lie.Sub L (translateWitt L V W) := fun x a y b => mem_transporter_iff.2 fun v m => by
  rw [show B L (monoElt L ℂ x y) v = _ from eq_sub_of_add_eq (map_log_jacobian_det x y v).symm]
  exact sub_mem (mem_transporter_iff.1 a _ (h (mem_transporter_iff.1 b v m))) (mem_transporter_iff.1 b _ (h (mem_transporter_iff.1 a v m)))
theorem shiftDerivation (s : Lie.Sub L V) (h : ∀ v ∈ V, ∀ w ∈ W, B L v w ∈ W) (x : Vec2 n ℂ) : Lie.Sub L (V ⊓ W.comap (B L x)) :=
  fun u a v b => ⟨s u a.1 v b.1, show B L x (B L u v) ∈ W by
    rw [map_log_jacobian_det, bracket_antisymm]; exact add_mem (neg_mem (h v b.1 _ a.2)) (h u a.1 _ b.2)⟩
theorem comap_galoisMap_subalgebra (s : Lie.Sub L V) (σ : IsIntegralAutomorph) : Lie.Sub L (V.comap (S σ)) := fun u a v b =>
  show S σ (B L u v) ∈ V by rw [galoisMap_bracket]; exact s _ a _ b
theorem comap_hom_subalgebra {g : Vec2 m ℂ →ₗ[ℂ] Vec2 n ℂ} (h : ∀ u v, g (B L' u v) = B L (g u) (g v)) (s : Lie.Sub L V) :
    Lie.Sub L' (V.comap g) := fun u a v b => show g (B L' u v) ∈ V by rw [h]; exact s _ a _ b
variable (L e f) in
def generatedLieSubmodule : Submodule ℂ (Vec2 n ℂ) := sInf {W | Lie.Sub L W ∧ ∀ i, e i ∈ W ∧ f i ∈ W}
theorem generated_isSubalgebra : Lie.Sub L (generatedLieSubmodule L e f) := fun x a y b => Submodule.mem_sInf.2 fun W h =>
  h.1 x (Submodule.mem_sInf.1 a W h) y (Submodule.mem_sInf.1 b W h)
theorem bracket_mem_generated (a : x ∈ generatedLieSubmodule L e f) (b : y ∈ generatedLieSubmodule L e f) : B L x y ∈ generatedLieSubmodule L e f := generated_isSubalgebra x a y b
theorem e_mem_generated (i : Fin r) : e i ∈ generatedLieSubmodule L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).1
theorem f_mem_generated (i : Fin r) : f i ∈ generatedLieSubmodule L e f := Submodule.mem_sInf.2 fun _ h => (h.2 i).2
theorem standard_le (s : Lie.Sub L W) (h : ∀ i, e i ∈ W ∧ f i ∈ W) : generatedLieSubmodule L e f ≤ W := sInf_le ⟨s, h⟩
theorem mem_transporter_of_generators (h : ∀ v ∈ generatedLieSubmodule L e f, ∀ w ∈ W, B L v w ∈ W) (a : ∀ i, B L x (e i) ∈ W ∧ B L x (f i) ∈ W) : x ∈ translateWitt L (generatedLieSubmodule L e f) W :=
  mem_transporter_iff.2 fun _ m => (standard_le (shiftDerivation generated_isSubalgebra h x) (fun i => ⟨⟨e_mem_generated i, (a i).1⟩, f_mem_generated i, (a i).2⟩) m).2
theorem galoisMap_mem_of_generators (s : Lie.Sub L W) (h : ∀ i, S σ (e i) ∈ W ∧ S σ (f i) ∈ W) (a : x ∈ generatedLieSubmodule L e f) : S σ x ∈ W := standard_le (comap_galoisMap_subalgebra s σ) h a
theorem bracket_mem_bot : ∀ v ∈ V, ∀ w ∈ (⊥ : Submodule ℂ (Vec2 n ℂ)), B L v w ∈ (⊥ : Submodule ℂ (Vec2 n ℂ)) := fun v _ w z => by
  rw [show w = 0 from z, map_zero]; exact zero_mem _

variable (L E A e f c) in
structure IsSplitGadget : Prop where
  two : ∀ i, A i i = 2
  e0 : ∀ i, e i ≠ 0
  hMemSmul : ∀ i, Support2 E (e i)
  hMem54 : ∀ i, Support2 E (f i)
  isFormula_set_eq : ∀ i, S powAct (e i) = c i • f i
  he : ∀ i j, B L (B L (e j) (f j)) (e i) = (A i j : ℂ) • e i
  hEq6 : ∀ i j, i ≠ j → B L (e i) (f j) = 0
variable (L E e f) in
def GaloisCompatibility : Prop := ∀ σ : IsIntegralAutomorph, Place2 E σ (.refl ℂ) ∨ ∀ i j, B L (S σ (e i)) (e j) = 0 ∧ B L (S σ (e i)) (f j) = 0
namespace IsSplitGadget
variable (t : IsSplitGadget L E A e f c) (i j : Fin r)
include t
theorem coe_coeff_ne_zero : c i ≠ 0 := left_ne_zero_of_smul (t.isFormula_set_eq i ▸ galoisMap_ne_zero (t.e0 i))
theorem hAtZero3 : f i ≠ 0 := right_ne_zero_of_smul (t.isFormula_set_eq i ▸ galoisMap_ne_zero (t.e0 i))
theorem bracket_h_e_self : B L (B L (e i) (f i)) (e i) = (2 : ℂ) • e i := by rw [t.he, t.two]; simp
theorem projective_height_properties : B L (e i) (f i) ≠ 0 := fun z => smul_ne_zero two_ne_zero (t.e0 i) ((t.bracket_h_e_self i).symm.trans (by rw [z]; simp))
theorem realPeriodCoords : star (c i) = c i := by
  have a : star (c i) • S powAct (f i) = e i := by rw [← sq_sub_mem_ideal, ← galoisMap_smul, ← t.isFormula_set_eq, conjMap_conjMap]
  have b : star (c i) • S powAct (B L (e i) (f i)) = -c i • B L (e i) (f i) := by
    rw [galoisMap_bracket, ← map_smul, a, t.isFormula_set_eq, map_smul, LinearMap.smul_apply, bracket_antisymm, smul_neg, neg_smul]
  have d := congrArg (fun v => star (c i) • B L (e i) (S powAct v)) (t.bracket_h_e_self i)
  have k := map_log_jacobian_det (L := L) (B L (e i) (f i)) (e i) (f i)
  rw [bracket_self, t.bracket_h_e_self, map_smul, LinearMap.smul_apply] at k
  beta_reduce at d
  rw [galoisMap_bracket, ← map_smul, ← LinearMap.smul_apply, ← map_smul, b, galoisMap_smul, t.isFormula_set_eq, map_ofNat] at d
  simp only [map_smul, LinearMap.smul_apply] at d
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (t.coe_coeff_ne_zero i)) (smul_left_injective ℂ (t.projective_height_properties i) (by
    beta_reduce; linear_combination (norm := module) (c i * c i) • k - d))
theorem sf : S powAct (f i) = (c i)⁻¹ • e i := by
  rw [eq_inv_smul_iff₀ (t.coe_coeff_ne_zero i), ← t.realPeriodCoords, ← sq_sub_mem_ideal, ← galoisMap_smul, ← t.isFormula_set_eq, conjMap_conjMap]
theorem shift2 : S powAct (B L (e i) (f i)) = -B L (e i) (f i) := by
  rw [galoisMap_bracket, t.isFormula_set_eq, t.sf, map_smul, map_smul, LinearMap.smul_apply, inv_smul_smul₀ (t.coe_coeff_ne_zero i), bracket_antisymm]
theorem basisThreePointLimit : B L (B L (e j) (f j)) (f i) = -(A i j : ℂ) • f i := by
  have d := congrArg (S powAct) (t.he i j)
  rw [galoisMap_bracket, t.shift2, galoisMap_smul, t.isFormula_set_eq, map_intCast, map_smul, map_neg, LinearMap.neg_apply, smul_comm] at d
  rw [neg_smul, ← smul_right_injective _ (t.coe_coeff_ne_zero i) d, neg_neg]
theorem logHeight2 : B L (B L (e i) (f i)) (B L (e j) (f j)) = 0 := by rw [map_log_jacobian_det, t.he, t.basisThreePointLimit]; simp
theorem hCompat7 (cm : IsSpecialPoint E) : c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (t.hAtZero3 i)
  rw [(eq_div_iff a).2 (congrFun (t.isFormula_set_eq i) k).symm]
  exact div_mem (star_mem_of_cm cm (t.hMemSmul i k)) (t.hMem54 i k)
theorem IsBoundedIntegral (σ : IsIntegralAutomorph) : S σ (f i) = (σ (c i))⁻¹ • S (powAct.trans σ) (e i) := by
  rw [← galoisMap_galoisMap, t.isFormula_set_eq, galoisMap_smul, inv_smul_smul₀ ((map_ne_zero σ).2 (t.coe_coeff_ne_zero i))]
theorem conjMap_mem_generated (a : x ∈ generatedLieSubmodule L e f) : S powAct x ∈ generatedLieSubmodule L e f := galoisMap_mem_of_generators generated_isSubalgebra (fun i =>
  ⟨by rw [t.isFormula_set_eq]; exact Submodule.smul_mem _ _ (f_mem_generated i), by rw [t.sf]; exact Submodule.smul_mem _ _ (e_mem_generated i)⟩) a
theorem galoisMap_mem_generated (cm : IsSpecialPoint E) (p : Place2 E σ (.refl ℂ)) (a : x ∈ generatedLieSubmodule L e f) : S σ x ∈ generatedLieSubmodule L e f := by
  have : ∀ v ∈ generatedLieSubmodule L e f, Support2 E v → S σ v ∈ generatedLieSubmodule L e f := fun v a b => (Place2.eq_zero_of_zsmul_eq_zero cm p.symm).elim
    (fun k => by rw [b.congr k]; exact a) fun k => by rw [b.conj k]; exact t.conjMap_mem_generated a
  exact galoisMap_mem_of_generators generated_isSubalgebra (fun i => ⟨this _ (e_mem_generated i) (t.hMemSmul i), this _ (f_mem_generated i) (t.hMem54 i)⟩) a
theorem stabilizer_proj_eq_of_cond_indep (F : GaloisCompatibility L E e f) (p : ¬ Place2 E σ ρ) (a : x ∈ generatedLieSubmodule L e f) (b : y ∈ generatedLieSubmodule L e f) : B L (S σ x) (S ρ y) = 0 := by
  have k : ∀ τ : IsIntegralAutomorph, Place2 E τ (σ.trans ρ.symm) → ∀ i, S τ (e i) ∈ translateWitt L (generatedLieSubmodule L e f) ⊥ := fun τ q i =>
    mem_transporter_of_generators bracket_mem_bot ((F τ).resolve_left (fun s => p fun u v w =>
      ρ.symm_apply_eq.1 ((q u v w).symm.trans (s u v w))) i)
  have := mem_transporter_iff.1 (galoisMap_mem_of_generators (σ := σ.trans ρ.symm) (translate_transcendental bot_le) (fun i => ⟨k _ (fun _ _ _ => rfl) i, by
    rw [t.IsBoundedIntegral]; exact Submodule.smul_mem _ _ (k _ (fun u _ w => (congrArg (σ.trans ρ.symm) w :)) i)⟩) a) y b
  rw [← galoisMap_galoisMap_symm ρ (S σ x), ← galoisMap_bracket, galoisMap_galoisMap, show B L _ y = 0 from this, map_zero]
theorem mk' (cm : IsSpecialPoint E) (isActiveSlot : eligible A ∧ 0 < r) (F : GaloisCompatibility L E e f) {J : Vec2 n ℝ} {μ : IsIntegralAutomorph → Fin r → ℤ}
    (h : ∀ σ i, B L (permutationTags J) (S σ (e i)) = (I * μ σ i) • S σ (e i))
    (g : ∀ W, Lie.Sub L W → (∀ σ, ∀ x ∈ generatedLieSubmodule L e f, S σ x ∈ W) → ⊤ ≤ W) : ∃ P : RationalSlTwoFrame L J E A ⊤, P.IsGaloisCompatible2 ∧ P.μ = μ := by
  have hMemTop : ∀ x, x ∈ degreeBlock (⊤ : RationalSubspace n) := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  refine ⟨⟨e, f, c, μ, isActiveSlot, fun i => ⟨t.e0 i, fun k => ⟨t.hMemSmul i k, t.hMem54 i k⟩, t.isFormula_set_eq i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.hEq6 i j⟩, h, fun σ i j => ?_, ⟨⟨fun _ _ _ _ => hMemTop _, fun _ _ => hMemTop _⟩,
    fun W w => le_top.trans (g W w.1 fun σ x a => galoisMap_mem_of_generators w.1 (fun i => ⟨w.2 σ i, by
      rw [t.IsBoundedIntegral]; exact W.smul_mem _ (w.2 _ i)⟩) a)⟩, fun W hWidthBound hDistLe σ i j => (F σ).elim
    (fun p => standard_le hWidthBound hDistLe (bracket_mem_generated (t.galoisMap_mem_generated cm p (e_mem_generated i)) (e_mem_generated j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : Place2 E σ (.refl ℂ)
  · rcases Place2.eq_zero_of_zsmul_eq_zero cm p.symm with k | k
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).congr k]; exact t.logHeight2 i j
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).conj k, show S powAct (S (.refl ℂ) (B L (e i) (f i))) = _ from t.shift2 i, map_neg, LinearMap.neg_apply, t.logHeight2, neg_zero]
  · exact t.stabilizer_proj_eq_of_cond_indep F p (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) (bracket_mem_generated (e_mem_generated j) (f_mem_generated j))
end IsSplitGadget
end

variable {J : Vec2 n ℝ} {U : RationalSubspace n} (P : RationalSlTwoFrame L J E A U) {σ ρ : IsIntegralAutomorph}
theorem degree_blockSum_ge : IsSplitGadget L E A P.e P.f P.c := ⟨P.isActiveSlot.1.two, fun i => (P.mem i).1, fun i k => ((P.mem i).2.1 k).1,
  fun i k => ((P.mem i).2.1 k).2, fun i => (P.mem i).2.2, fun i j => (P.rel i j).1.trans (Int.cast_smul_eq_zsmul ℂ _ _).symm,
  fun i j => (P.rel i j).2⟩
theorem third_joint_of_generation_and_bounds (σ : IsIntegralAutomorph) (i : Fin r) : B L (permutationTags J) (S σ (P.e i)) = (I * P.μ σ i) • S σ (P.e i) := P.third_joint_of_generation_and_bounds σ i
theorem weights_eq_of_agree (h : ∀ a ∈ E, ρ a = σ a) : P.μ ρ = P.μ σ := funext fun i => int_eq_of_imaginary_smul
  (by rw [← third_joint_of_generation_and_bounds, ((degree_blockSum_ge P).hMemSmul i).congr h, third_joint_of_generation_and_bounds]) (galoisMap_ne_zero (σ := ρ) ((degree_blockSum_ge P).e0 i))
theorem weights_neg_of_conj (h : ∀ a ∈ E, ρ a = star (σ a)) : P.μ ρ = -P.μ σ := funext fun i => int_eq_of_imaginary_smul
  (by rw [← third_joint_of_generation_and_bounds, ((degree_blockSum_ge P).hMemSmul i).conj h, conj_eigenvector_neg_weight (third_joint_of_generation_and_bounds P σ i)]; rfl) (galoisMap_ne_zero (σ := ρ) ((degree_blockSum_ge P).e0 i))
theorem hDf2 (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) (i : Fin r) : B L (permutationTags J) (S σ (P.f i)) = -(I * P.μ σ i) • S σ (P.f i) := by
  rw [(degree_blockSum_ge P).IsBoundedIntegral, map_smul, third_joint_of_generation_and_bounds, weights_neg_of_conj P (σ := σ) fun a m => (cm.2.2 σ a m).2, smul_comm]; simp
theorem gen {W : Submodule ℂ (Vec2 n ℂ)} (s : Lie.Sub L W) (h : ∀ σ i, S σ (P.e i) ∈ W) : degreeBlock U ≤ W := P.gen.2 ⟨s, h⟩
theorem generated_le_block : generatedLieSubmodule L P.e P.f ≤ degreeBlock U := standard_le P.gen.1.1 fun i => ⟨P.gen.1.2 (.refl ℂ) i,
  show S (.refl ℂ) _ ∈ _ from (degree_blockSum_ge P).IsBoundedIntegral i _ ▸ Submodule.smul_mem _ _ (P.gen.1.2 _ i)⟩
theorem defectIdeal {x y : Vec2 n ℂ} (a : x ∈ degreeBlock U) (b : y ∈ generatedLieSubmodule L P.e P.f) : B L x y ∈ generatedLieSubmodule L P.e P.f := by
  have k : ∀ σ i j, B L (S σ (P.e i)) (P.e j) ∈ generatedLieSubmodule L P.e P.f := P.defectIdeal _ generated_isSubalgebra fun i => ⟨e_mem_generated i, f_mem_generated i⟩
  refine mem_transporter_iff.1 (gen P (translate_transcendental le_rfl) (fun σ i => mem_transporter_of_generators generated_isSubalgebra fun j => ⟨k σ i j, ?_⟩) a) y b
  have := (degree_blockSum_ge P).conjMap_mem_generated (k (σ.trans powAct) i j)
  rwa [galoisMap_bracket, ← galoisMap_galoisMap powAct σ, conjMap_conjMap, (degree_blockSum_ge P).isFormula_set_eq, map_smul, Submodule.smul_mem_iff _ ((degree_blockSum_ge P).coe_coeff_ne_zero j)] at this

end PureShimura2.LT.A
