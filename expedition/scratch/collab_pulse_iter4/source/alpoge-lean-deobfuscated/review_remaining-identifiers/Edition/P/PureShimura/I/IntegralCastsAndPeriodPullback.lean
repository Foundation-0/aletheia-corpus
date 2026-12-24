/- Reading edition
Collects cast lemmas moving integer, rational and real vectors and matrices into complex
coordinates. They commute with brackets and Galois actions, and membership among period
points pulls back along injective real embeddings.
-/

import P.PureShimura.G.GaloisTwistedSplitGadgets
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
variable {n m k : ℕ} {L : LieLattice2 n} {L' : LieLattice2 m}

def domainActionMatrix (x : Vec2 n ℤ) : Vec2 n ℂ := fun i => x i
def ratVecToComplex (x : Vec2 n ℚ) : Vec2 n ℂ := fun i => x i
def intToComplex (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : IsIntegralAutomorph) (M : Matrix (Fin m) (Fin n) ℤ)
theorem int_cast_ad_mulVec (x y : Vec2 n ℤ) : domainActionMatrix (ad L ℤ x *ᵥ y) = B L (domainActionMatrix x) (domainActionMatrix y) := funext fun i => by
  simp only [domainActionMatrix, bracket_apply, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem rat_cast_ad_mulVec (x y : Vec2 n ℚ) : ratVecToComplex (ad L ℚ x *ᵥ y) = B L (ratVecToComplex x) (ratVecToComplex y) := funext fun i => by
  simp [ratVecToComplex, bracket_apply, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem action_mul6 (x : Vec2 n ℤ) : domainActionMatrix (M *ᵥ x) = intToComplex M *ᵥ domainActionMatrix x := funext fun i => by simp [domainActionMatrix, intToComplex, mulVec, dotProduct]
theorem rat_cast_int_matrix_mulVec (x : Vec2 n ℚ) : ratVecToComplex (M.map Int.cast *ᵥ x) = intToComplex M *ᵥ ratVecToComplex x := funext fun i => by simp [ratVecToComplex, intToComplex, mulVec, dotProduct]
theorem real_cast_int_matrix_mulVec (x : Vec2 n ℝ) : permutationTags (graphPoint M *ᵥ x) = intToComplex M *ᵥ permutationTags x := funext fun i => by simp [permutationTags, graphPoint, intToComplex, mulVec, dotProduct]
theorem galois_fixes_int_cast (x : Vec2 n ℤ) : S σ (domainActionMatrix x) = domainActionMatrix x := funext fun _ => map_intCast σ _
theorem galois_fixes_rat_cast (x : Vec2 n ℚ) : S σ (ratVecToComplex x) = ratVecToComplex x := funext fun _ => map_ratCast σ _
theorem galois_comm_int_matrix_mulVec (x : Vec2 n ℂ) : S σ (intToComplex M *ᵥ x) = intToComplex M *ᵥ S σ x :=
  (galoisMap_mulVec σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem domainActionMatrix_single (i : Fin n) : domainActionMatrix (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [domainActionMatrix, Pi.single_apply]
theorem rat_cast_single_one (i : Fin n) : ratVecToComplex (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [ratVecToComplex, Pi.single_apply, h]
theorem ratCast_matrix_injective : Function.Injective (ratVecToComplex (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem Support2.intToComplex {E : IntermediateField ℚ ℂ} {x : Vec2 n ℂ} (h : Support2 E x) : Support2 E (intToComplex M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem col_mem {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (Vec2 m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : Vec2 n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem localShiftPoint {Λ : Submodule ℤ (Vec2 m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : LieLattice2 n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ domainActionMatrix x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ domainActionMatrix x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ domainActionMatrix x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, domainActionMatrix, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ domainActionMatrix x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ domainActionMatrix x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → SquareMatrix n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * intToComplex (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have hAdjointEq : ∀ x : Vec2 n ℂ, Θ * ∑ i, x i • intToComplex (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [ad_sum, ad_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : SquareMatrix n ℤ, Θ * intToComplex M = Θ * intToComplex N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ domainActionMatrix (w i j) = Θ *ᵥ domainActionMatrix (-w j i) by
      rw [show domainActionMatrix (-w j i) = -domainActionMatrix (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, bracket_antisymm])) k
  · rw [show intToComplex (∑ k, c i k j • c k) = ∑ k, domainActionMatrix (w i j) k • intToComplex (c k) from Matrix.ext fun p q => by
      simp only [intToComplex, domainActionMatrix, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show intToComplex (c i * c j - c j * c i) = intToComplex (c i) * intToComplex (c j) - intToComplex (c j) * intToComplex (c i) from
      Matrix.ext fun p q => by simp [intToComplex, mul_apply], hAdjointEq, hw, bracket_apply, ad_bracket_eq_commutator, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [bracket_apply, bracket_apply, mulVec_mulVec y, mulVec_mulVec y, ← hAdjointEq]; rfl
theorem ofEntries {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : Vec2 k ℂ →ₗ[ℂ] Vec2 m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ domainActionMatrix x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ intToComplex M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (intToComplex _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem rational_of_galois_fixed (a2 : Siegel2.F.GaloisTransitivity) {c : ℂ} (h : ∀ σ : IsIntegralAutomorph, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, hL⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (hL 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : Vec2 n ℚ) : ∃ (d : ℤ) (x : Vec2 n ℤ), d ≠ 0 ∧ matrixCentralizer x = (d : ℚ) • q ∧ domainActionMatrix x = (d : ℂ) • ratVecToComplex q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem dual_apply_sum_mul_eval (a2 : Siegel2.F.GaloisTransitivity) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ domainActionMatrix x) (v : Vec2 n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, galoisMap_smul, mulVec_sub, mulVec_smul, galoisMap_galoisMap, h, smul_zero, sub_zero]
  choose q hq using fun i => rational_of_galois_fixed a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show ratVecToComplex q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ domainActionMatrix x = Θ *ᵥ domainActionMatrix 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show domainActionMatrix 0 = (0 : Vec2 n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [domainActionMatrix, d, e0] using (congrFun hx k).symm

theorem trace_mul_neg {Q A B : SquareMatrix n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := exists_simultaneous_diagonalization4 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : Vec2 n ℝ} {J' : Vec2 m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ periodPoints2 L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (lieCenter : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ periodPoints2 L := by
  have e' : ∀ s (M : SquareMatrix n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have hIntertwine : ∀ s, R s * twistMatrix L J = twistMatrix L' J' * R s := fun s => by
    rw [twistMatrix, twistMatrix, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (hodgeMetric_posDef2 h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * PureShimura2.L.extendModuli L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (hodgeMetric_posDef2 h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, killing_matrix_transpose, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, ad_transpose_killing, mul_neg, ← mul_assoc, ad_transpose_killing, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, neg_pos]
    refine trace_mul_neg q ?_ (mt (lieCenter x) x0)
    change _ = -(_ * ad L ℝ (twistMatrix L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := isAut_involution h.1 (twistMatrix L' J' *ᵥ R s *ᵥ x)
    rw [encoding_of_combined_input h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * PureShimura2.L.extendModuli L' J' = -(PureShimura2.L.extendModuli L' J' * ad L' ℝ (twistMatrix L' J' *ᵥ R s *ᵥ x)) := by
      rw [PureShimura2.L.extendModuli, mul_neg, neg_mul, ← mul_assoc, ad_transpose_killing, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, hIntertwine, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem mem_periods_of_map {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ periodPoints2 L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (permutationTags J) y = B L' (permutationTags J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (lieCenter : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ periodPoints2 L := by
  have e : ∀ s x, permutationTags ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ permutationTags x := fun s x =>
    (complexify_mulVec2 _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => ofReal_injective2 (by simp only [← mulVec_mulVec, e, ofReal_ad_mulVec, hm]))
    (fun s => ext_iff_mulVec.2 fun v => ofReal_injective2 (by simp only [← mulVec_mulVec, e, ofReal_ad_mulVec, hj]))
    (fun x a => ofReal_injective2 (inj _ fun s b => (e s x).symm.trans (congrArg permutationTags (a s b)))) fun x a => ofReal_injective2 (lieCenter _ fun y => by
      rw [bracket_apply, ad_complexify, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (Vec2 n ℂ)} (h : J ∈ periodPoints2 L) (a : ∀ w ∈ W, S powAct w ∈ W) (b : ∀ w ∈ W, B L (permutationTags J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem auxNode : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ killingMatrix2 L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((pos_coeff h.2).dotProduct_mulVec_pos (galoisMap_ne_zero (σ := powAct) d)).ne'
  have e : (-(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(killingMatrix2 L ℂ * (1 + (2 : ℂ) • ad L ℂ (permutationTags J) ^ 2)) := by
    rw [killing_complexify, ad_complexify, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S powAct w) = w from conjMap_conjMap w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← bracket_apply, ← bracket_apply, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem exists_scaled_trace_projection (s : Lie.Sub L W) {z : Vec2 n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, hSubMem⟩ := exists_killing_orthogonal_projection W (auxNode h a b) z
  refine ⟨u, u1, fun w d => auxNode h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [bracket_antisymm, neg_dotProduct, bracket_apply, killing_ad_mulVec_left, neg_neg]
  exact hSubMem _ (s w d x e)

end PureShimura2.LT.A
