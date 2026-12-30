import AbelianVarieties.EffectiveTheta.ModularAction.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.GaussianMajorant

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

noncomputable def invertCover (i : ν) (W : Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (1 : Matrix ν ν ℂ).updateCol i fun j => (if j = i then 1 else -W j i) / W i i

omit [Fintype ν] in
theorem update_eq_add_single {R : Type} [AddCommGroup R] (x : ν → R) (i : ν) (s : R) :
    Function.update x i s = x + Pi.single i (s - x i) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem sym_update (i : ν) (a b : V ν) :
    sym (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      (Function.update b.1 i (-b.2 i), Function.update b.2 i (b.1 i)) = sym a b := by
  simp only [sym, update_eq_add_single, add_dotProduct, dotProduct_add, single_dotProduct, dotProduct_single,
    Pi.add_apply, Pi.single_eq_same]
  ring

def invertChange (i : ν) : Change ν where
  map :=
    { toFun a := (Function.update a.1 i (-a.2 i), Function.update a.2 i (a.1 i))
      invFun a := (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))
      map_add' := fun a b => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, add_comm]
      map_smul' := fun c a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      left_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h]
      right_inv := fun a => by
        refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h] }
  half := 0
  map_lat l := ⟨(Function.update l.1 i (-l.2 i), Function.update l.2 i (l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, lat]⟩
  symm_lat l := ⟨(Function.update l.1 i (l.2 i), Function.update l.2 i (-l.1 i)), by
    refine Prod.ext ?_ ?_ <;> funext j <;> by_cases h : j = i <;> simp [h, lat]⟩
  sym_map := sym_update i

omit [Fintype ν] [DecidableEq ν] in
theorem im_diag_pos (h : InSiegelHalfSpace₂ W) (i : ν) : 0 < (W i i).im := by
  simpa using h.2.diag_pos (i := i)

omit [Fintype ν] [DecidableEq ν] in
theorem diag_ne_zero (h : InSiegelHalfSpace₂ W) (i : ν) : W i i ≠ 0 := fun h0 => by
  simpa [h0] using im_diag_pos h i

theorem det_invertCover (i : ν) (W : Matrix ν ν ℂ) : (invertCover i W).det = 1 / W i i := by
  rw [invertCover, ← cramer_apply, cramer_one]
  simp

theorem invertCover_mulVec (i : ν) (W : Matrix ν ν ℂ) (z : ν → ℂ) (j : ν) :
    (invertCover i W *ᵥ z) j = if j = i then z i / W i i else z j - W j i * z i / W i i := by
  have : (invertCover i W *ᵥ z) j =
      Function.update ((1 : Matrix ν ν ℂ) j) i ((if j = i then 1 else -W j i) / W i i) ⬝ᵥ z := rfl
  rw [this, update_eq_add_single, add_dotProduct, single_dotProduct]
  have h1 : (1 : Matrix ν ν ℂ) j ⬝ᵥ z = z j := congrFun (one_mulVec z) j
  rw [h1]
  by_cases h : j = i
  · subst h; simp; ring
  · simp [h]; ring

theorem partialInversion_mulVec (W : Matrix ν ν ℂ) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    partialInversion i W *ᵥ Function.update x i s =
      Function.update (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) i (((W *ᵥ x) i - s) / W i i) := by
  rw [update_eq_add_single x, mulVec_add, hx, sub_zero]
  funext j
  by_cases hj : j = i
  · subst hj
    have : (partialInversion j W *ᵥ x) j = (W *ᵥ x) j / W j j := by
      simp only [mulVec, dotProduct, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · simp [hk, hx]
      · simp [partialInversion, hk]; ring
    rw [Pi.add_apply, this]
    simp [partialInversion]; ring
  · have : (partialInversion i W *ᵥ x) j = (W *ᵥ x) j - W j i * (W *ᵥ x) i / W i i := by
      simp only [mulVec, dotProduct, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · simp [hk, hx]
      · simp [partialInversion, hk, hj]; ring
    rw [Pi.add_apply, this]
    simp [partialInversion, hj]; ring

theorem per_partialInversion (h : InSiegelHalfSpace₂ W) (i : ν) (a : V ν) :
    per (partialInversion i W) ((invertChange i).map a) = invertCover i W *ᵥ per W a := by
  have hτ := diag_ne_zero h i
  have hx : Function.update (cx a.1) i 0 i = 0 := Function.update_self ..
  have e1 : cx ((invertChange i).map a).1 = Function.update (Function.update (cx a.1) i 0) i (-(a.2 i : ℂ)) := by
    funext j; by_cases hj : j = i <;> simp [hj, cx, invertChange]
  have e2 : cx ((invertChange i).map a).2 = Function.update (cx a.2) i (a.1 i : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, cx, invertChange]
  have e3 (j : ν) : (W *ᵥ Function.update (cx a.1) i 0) j = (W *ᵥ cx a.1) j - W j i * a.1 i := by
    rw [update_eq_add_single, mulVec_add]
    simp [cx]; ring
  funext j
  rw [invertCover_mulVec, per, e1, e2, partialInversion_mulVec W hx]
  by_cases hj : j = i
  · subst hj
    simp only [per, Pi.add_apply, Function.update_self, e3, ite_true, cx]
    field_simp; ring
  · simp only [per, Pi.add_apply, Function.update_of_ne hj, e3, hj, ite_false, cx]
    field_simp; ring

omit [Fintype ν] in
theorem isSymm_partialInversion (h : W.IsSymm) (i : ν) : (partialInversion i W).IsSymm := by
  refine IsSymm.ext fun j k => ?_
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [partialInversion, hj, hk, h.apply i, h.apply j k, mul_comm]

theorem dotProduct_partialInversion (h : InSiegelHalfSpace₂ W) {i : ν} {x : ν → ℂ} (hx : x i = 0) (s : ℂ) :
    Function.update x i s ⬝ᵥ partialInversion i W *ᵥ Function.update x i s =
      x ⬝ᵥ W *ᵥ x - ((W *ᵥ x) i - s) ^ 2 / W i i := by
  have e : x ⬝ᵥ (fun j => (W *ᵥ x) j - W j i * ((W *ᵥ x) i - s) / W i i) =
      x ⬝ᵥ W *ᵥ x - (W *ᵥ x) i * ((W *ᵥ x) i - s) / W i i := by
    conv_rhs => rw [mul_div_assoc, show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, Finset.sum_mul,
      ← show (W *ᵥ x) i = ∑ j, W i j * x j from rfl, dotProduct, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [h.1.apply i j]; ring
  rw [partialInversion_mulVec W hx, update_eq_add_single x, add_dotProduct, single_dotProduct, Function.update_self,
    update_eq_add_single, dotProduct_add, dotProduct_single, e, hx]
  ring

theorem siegel_partialInversion (h : InSiegelHalfSpace₂ W) (i : ν) : InSiegelHalfSpace₂ (partialInversion i W) := by
  have hs := isSymm_partialInversion h.1 i
  have hτ := diag_ne_zero h i
  have hp := im_diag_pos h i
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx0 => ?_⟩
  · exact IsHermitian.ext fun j k => by simp [hs.apply j k]
  have form (Ω : Matrix ν ν ℂ) (y : ν → ℝ) : star y ⬝ᵥ Ω.map im *ᵥ y = (cx y ⬝ᵥ Ω *ᵥ cx y).im := by
    rw [im_cx_dotProduct, im_mulVec_cx, star_trivial]
  set x' := Function.update x i 0 with hx'
  have hx : cx x' i = 0 := by simp [cx, hx']
  have e1 : cx x = Function.update (cx x') i (x i) := by
    funext j; by_cases hj : j = i <;> simp [hj, cx, hx']
  obtain ⟨s, hs'⟩ : ∃ s : ℂ, (W *ᵥ cx x') i = x i - s * W i i :=
    ⟨(x i - (W *ᵥ cx x') i) / W i i, by field_simp; ring⟩
  have e2 : cx (x' + Pi.single i s.re) = cx x' + Pi.single i (s.re : ℂ) := by
    funext j; by_cases hj : j = i <;> simp [hj, cx]
  have e3 : cx x' ⬝ᵥ W *ᵥ Pi.single i (s.re : ℂ) = s.re * (W *ᵥ cx x') i := by
    rw [dotProduct_mulVec_comm_of_isSymm₂ h.1, single_dotProduct]
  have e4 : (W *ᵥ Pi.single i (s.re : ℂ)) i = W i i * s.re := by simp
  have key : star x ⬝ᵥ (partialInversion i W).map im *ᵥ x =
      star (x' + Pi.single i s.re) ⬝ᵥ W.map im *ᵥ (x' + Pi.single i s.re) + s.im ^ 2 * (W i i).im := by
    rw [form, form, e1, dotProduct_partialInversion h hx, e2, mulVec_add, add_dotProduct, dotProduct_add, e3,
      single_dotProduct, Pi.add_apply, e4, hs',
      show ((x i : ℂ) - s * W i i - x i) ^ 2 / W i i = s * s * W i i by field_simp; ring]
    simp
    ring
  rw [key]
  by_cases hy : x' + Pi.single i s.re = 0
  · have hre : s.re = 0 := by simpa [hx'] using congrFun hy i
    have h0 : x' = 0 := by simpa [hre] using hy
    have him : s.im ≠ 0 := fun him => hx0 <| funext fun j => by
      have hs0 : s = 0 := Complex.ext hre him
      by_cases hj : j = i
      · have : cx (0 : ν → ℝ) = 0 := by funext k; simp [cx]
        rw [h0, this, hs0] at hs'
        simpa [hj, eq_comm] using hs'
      · simpa [hx', hj] using congrFun h0 j
    rw [hy]
    simp only [star_zero, zero_dotProduct, zero_add]
    positivity
  · have := h.2.dotProduct_mulVec_pos hy
    positivity

omit [Fintype ν] in
theorem partialInversion_twice {i : ν} (hτ : W i i ≠ 0) : partialInversion i (partialInversion i W) =
    of fun j k => (if j = i then -1 else 1) * (if k = i then -1 else 1) * W j k := by
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [partialInversion, hj, hk] <;> field_simp
  ring

theorem exists_partialInversion_eq (h : InSiegelHalfSpace₂ W) (i : ν) : ∃ Z, InSiegelHalfSpace₂ Z ∧ partialInversion i Z = W := by
  have h2 := siegel_partialInversion (siegel_partialInversion h i) i
  refine ⟨_, siegel_partialInversion h2 i, ?_⟩
  rw [partialInversion_twice (diag_ne_zero h2 i), partialInversion_twice (diag_ne_zero h i)]
  ext j k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]

end ThetaBound
