import ZilberPink.Shimura.Defs

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Complex Finset
variable {n : ℕ} {L : LieLat n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem ext2 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem br0 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def adL : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem ad_eq_adLinearMap (x : Fin n → R) : ad L R x = adL L R x := rfl

theorem ad_bracket_eq_commutator (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  br0 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem ad_alt (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem killingMatrix_eq_trace_ad_mul_ad (x y : Fin n → R) : x ⬝ᵥ killingFormMatrix L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, killingFormMatrix L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [killingFormMatrix, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem killingMatrix_transpose : (killingFormMatrix L R)ᵀ = killingFormMatrix L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem killingMatrix_ad_invariant (x : Fin n → R) : (ad L R x)ᵀ * killingFormMatrix L R + killingFormMatrix L R * ad L R x = 0 := ext2 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad,
    ad_bracket_eq_commutator, ad_bracket_eq_commutator, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev gm (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem gm_mul (γ δ : GL (Fin n) ℤ) : gm R (γ * δ) = gm R γ * gm R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem gm_one : gm R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem gm_inv (γ : GL (Fin n) ℤ) : gm R γ * gm R γ⁻¹ = 1 ∧ gm R γ⁻¹ * gm R γ = 1 :=
  ⟨by rw [← gm_mul, mul_inv_cancel, gm_one], by rw [← gm_mul, inv_mul_cancel, gm_one]⟩

theorem aut_ad {γ : GL (Fin n) ℤ} (h : IsAut L J₀ γ) (x : Fin n → R) :
    gm R γ * ad L R x = ad L R (gm R γ *ᵥ x) * gm R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, gm R γ * adL L R (Pi.single i 1) = adL L R (gm R γ *ᵥ Pi.single i 1) * gm R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * gm R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [ad_eq_adLinearMap, ad_eq_adLinearMap, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem aut_ad' {γ : GL (Fin n) ℤ} (h : IsAut L J₀ γ) (x : Fin n → R) :
    ad L R (gm R γ *ᵥ x) = gm R γ * ad L R x * gm R γ⁻¹ := by rw [aut_ad h, mul_assoc, (gm_inv γ).1, mul_one]

theorem killingMatrix_aut_invariant {γ : GL (Fin n) ℤ} (h : IsAut L J₀ γ) : (gm R γ)ᵀ * killingFormMatrix L R * gm R γ = killingFormMatrix L R := ext2 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad, aut_ad' h u, mul_assoc,
    aut_ad' h v, ← mul_assoc (gm R γ⁻¹), ← mul_assoc (gm R γ⁻¹), (gm_inv γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (gm_inv γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem killingMatrix_det_ne_zero (h : J₀ ∈ pts L) : (killingFormMatrix L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (killingFormMatrix L S).det = ((killingFormMatrix L ℤ).det : ℤ) := fun S _ => (Int.cast_det (killingFormMatrix L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem ad_zero (h : J₀ ∈ pts L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (killingMatrix_det_ne_zero h) (funext fun i => by
    have := killingMatrix_eq_trace_ad_mul_ad (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

theorem ad_inj (h : J₀ ∈ pts L) : Function.Injective (ad L R) := (injective_iff_map_eq_zero (adL L R)).2 fun _ => ad_zero h
theorem der_inner (h : J₀ ∈ pts L) {δ : Matrix (Fin n) (Fin n) R} (d : ∀ x, ad L R (δ *ᵥ x) = δ * ad L R x - ad L R x * δ) :
    ∃ y, δ = ad L R y := by
  have u := (killingMatrix_det_ne_zero (R := R) h).isUnit
  let φ : (Fin n → R) →ₗ[R] R := traceLinearMap _ R R ∘ₗ LinearMap.mulRight R δ ∘ₗ adL L R
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ killingFormMatrix L R *ᵥ y = (ad L R x * δ).trace := ⟨(killingFormMatrix L R)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (ext2 fun a b => ?_)⟩
  have := e (ad L R b *ᵥ a)
  rw [killingMatrix_eq_trace_ad_mul_ad, ad_bracket_eq_commutator] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad, d, ad_bracket_eq_commutator]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L R a) _ (ad L R b)] at this ⊢
  exact this.symm

section
variable {R : Type} [CommRing R]
theorem ad_add (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := (adL L R).map_add x y
theorem ad_sub (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := (adL L R).map_sub x y
theorem ad_neg (x : Fin n → R) : ad L R (-x) = -ad L R x := (adL L R).map_neg x
theorem ad_smul (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := (adL L R).map_smul c x
theorem ad_0 : ad L R 0 = 0 := (adL L R).map_zero
theorem ad_sum {ι : Type} (s : Finset ι) (x : ι → Fin n → R) : ad L R (∑ i ∈ s, x i) = ∑ i ∈ s, ad L R (x i) := map_sum (adL L R) x s
theorem jac (x y z : Fin n → R) :
    ad L R x *ᵥ ad L R y *ᵥ z = ad L R (ad L R x *ᵥ y) *ᵥ z + ad L R y *ᵥ ad L R x *ᵥ z := by
  rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
theorem killingMatrix_dotProduct_comm (x y : Fin n → R) : x ⬝ᵥ killingFormMatrix L R *ᵥ y = y ⬝ᵥ killingFormMatrix L R *ᵥ x := by rw [killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad, trace_mul_comm]
theorem transpose_ad_mul_killingMatrix (x : Fin n → R) : (ad L R x)ᵀ * killingFormMatrix L R = -(killingFormMatrix L R * ad L R x) := eq_neg_of_add_eq_zero_left (killingMatrix_ad_invariant x)
theorem killingForm_invariant (x u v : Fin n → R) : (ad L R x *ᵥ u) ⬝ᵥ killingFormMatrix L R *ᵥ v = -(u ⬝ᵥ killingFormMatrix L R *ᵥ ad L R x *ᵥ v) := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_ad_mul_killingMatrix, neg_mulVec, dotProduct_neg, mulVec_mulVec]
variable (L) in
def PreservesBracket₂ (g : Matrix (Fin n) (Fin n) R) : Prop := ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
variable {g g' : Matrix (Fin n) (Fin n) R}
theorem PreservesBracket₂.br (h : PreservesBracket₂ L g) (x y : Fin n → R) : g *ᵥ ad L R x *ᵥ y = ad L R (g *ᵥ x) *ᵥ g *ᵥ y := by
  rw [mulVec_mulVec, h, mulVec_mulVec]
theorem PreservesBracket₂.mul (h : PreservesBracket₂ L g) (h' : PreservesBracket₂ L g') : PreservesBracket₂ L (g * g') := fun x => by
  rw [mul_assoc, h', ← mul_assoc, h, mulVec_mulVec, mul_assoc]
theorem PreservesBracket₂.ad_eq (h : PreservesBracket₂ L g) (e : g * g' = 1) (x : Fin n → R) : ad L R (g *ᵥ x) = g * ad L R x * g' := by
  rw [h, mul_assoc, e, mul_one]
theorem PreservesBracket₂.inv (h : PreservesBracket₂ L g) (e : g * g' = 1) : PreservesBracket₂ L g' := fun x => by
  have := h.ad_eq e (g' *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem PreservesBracket₂.preserves_killingForm (h : PreservesBracket₂ L g) (e : g * g' = 1) : gᵀ * killingFormMatrix L R * g = killingFormMatrix L R := ext2 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killingMatrix_eq_trace_ad_mul_ad, killingMatrix_eq_trace_ad_mul_ad, h.ad_eq e v, ← mul_assoc,
    ← mul_assoc, ← h, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
end
theorem ad_self (x : Fin n → R) : ad L R x *ᵥ x = 0 := by
  have := ad_alt (L := L) x x
  rw [eq_neg_iff_add_eq_zero, ← two_smul R] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero
theorem gr1 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y = ad L R y * ad L R x * ad L R y ^ 2 := by
  have a := congrArg (fun M => ad L R (M *ᵥ x)) h
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ad_neg, ad_bracket_eq_commutator] at a
  refine smul_right_injective _ (three_ne_zero : (3 : R) ≠ 0) ?_
  simp only [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, one_smul]
  linear_combination (norm := noncomm_ring) h * ad L R x - ad L R x * h - a
theorem gr2 {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y) (x : Fin n → R) :
    ad L R y ^ 2 * ad L R x * ad L R y ^ 2 = -(ad L R y * ad L R x * ad L R y) := by
  linear_combination (norm := noncomm_ring) h * ad L R x * ad L R y - ad L R y * gr1 h x
variable (L) in
def tht (y : Fin n → R) : Matrix (Fin n) (Fin n) R := 1 + (2 : R) • ad L R y ^ 2
section
variable {y : Fin n → R} (h : ad L R y ^ 3 = -ad L R y)
theorem involution_mulVec_self : tht L y *ᵥ y = y := by
  rw [tht, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_self, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem PreservesBracket₂.tht {g g' : Matrix (Fin n) (Fin n) R} (a : PreservesBracket₂ L g) (e : g * g' = 1) : tht L (g *ᵥ y) = g * tht L y * g' := by
  have := mul_eq_one_comm.1 e
  simp only [ShimuraZilberPink.L.tht, a.ad_eq e, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (g * ad L R y * this * ad L R y * g') - e
include h
theorem involution_mul_involution_eq_one : tht L y * tht L y = 1 := by
  simp only [tht, two_smul]
  linear_combination (norm := noncomm_ring) 4 * (ad L R y * h)
theorem involution_mul_ad_eq_neg : tht L y * ad L R y = -ad L R y := by
  simp only [tht, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem ad_mul_involution_eq_neg : ad L R y * tht L y = -ad L R y := by
  simp only [tht, two_smul]
  linear_combination (norm := noncomm_ring) 2 * h
theorem Hm_involution : PreservesBracket₂ L (tht L y) := fun x => by
  have : ad L R (tht L y *ᵥ x) = tht L y * ad L R x * tht L y := by
    simp only [tht, add_mulVec, one_mulVec, two_smul, pow_two, ← mulVec_mulVec, ad_add, ad_bracket_eq_commutator]
    linear_combination (norm := noncomm_ring) -4 * gr2 h x
  rw [this, mul_assoc, involution_mul_involution_eq_one h, mul_one]
end
theorem ad_cc (x : Fin n → ℝ) : ad L ℂ (cc x) = (ad L ℝ x).map ofReal := by
  ext p q; simp [ad, cc, Matrix.sum_apply]
theorem cc_mul {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : cc (A *ᵥ x) = A.map ofReal *ᵥ cc x := by
  ext i; simp [cc, mulVec, dotProduct]
theorem killingMatrix_complex_eq_map_ofReal : killingFormMatrix L ℂ = (killingFormMatrix L ℝ).map ofReal := by ext i j; simp [killingFormMatrix]
theorem cube_c {y : Fin n → ℝ} (h : y ∈ pts L) : ad L ℂ (cc y) ^ 3 = -ad L ℂ (cc y) := by
  have := congrArg ofRealHom.mapMatrix h.1
  rw [map_pow, map_neg] at this
  rw [ad_cc]; exact this
theorem PreservesBracket₂.pts {g g' : Matrix (Fin n) (Fin n) ℝ} (a : PreservesBracket₂ L g) (e : g * g' = 1) {y : Fin n → ℝ} (h : y ∈ pts L) : g *ᵥ y ∈ pts L := by
  have e' := mul_eq_one_comm.1 e
  refine ⟨?_, ?_⟩
  · rw [a.ad_eq e]
    linear_combination (norm := noncomm_ring) g * h.1 * g' + g * ad L ℝ y * e' * ad L ℝ y * g' * g * ad L ℝ y * g' +
      g * ad L ℝ y * ad L ℝ y * e' * ad L ℝ y * g'
  · have := h.2.conjTranspose_mul_mul_same (B := g') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e'))
    change (g'ᵀ * -(ShimuraZilberPink.killingFormMatrix L ℝ * ShimuraZilberPink.L.tht L y) * g').PosDef at this
    change (-(ShimuraZilberPink.killingFormMatrix L ℝ * ShimuraZilberPink.L.tht L (g *ᵥ y))).PosDef
    convert this using 1
    rw [a.tht e]
    linear_combination (norm := noncomm_ring) (a.inv e).preserves_killingForm e' * g * ShimuraZilberPink.L.tht L y * g' - g'ᵀ * ShimuraZilberPink.killingFormMatrix L ℝ * e' * ShimuraZilberPink.L.tht L y * g'

end ShimuraZilberPink.L
