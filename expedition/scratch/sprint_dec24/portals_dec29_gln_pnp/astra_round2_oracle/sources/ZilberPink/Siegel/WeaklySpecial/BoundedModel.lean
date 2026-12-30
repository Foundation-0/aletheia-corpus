import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements

set_option autoImplicit false
namespace SiegelZilberPink

open Matrix Complex
open scoped ComplexOrder

section Generic

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
private theorem posDef_map_ofReal_iff {A : Matrix n n ℝ} :
    (A.map ofReal).PosDef ↔ A.PosDef := by
  have hsemi : Function.Semiconj (ofReal : ℝ → ℂ) star star := fun r => by simp
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · have h1 := h.isHermitian
      unfold IsHermitian at h1 ⊢
      rw [← conjTranspose_map _ hsemi] at h1
      exact Matrix.map_injective ofReal_injective h1
    · intro x hx
      have hx' : (fun i => (x i : ℂ)) ≠ 0 := fun h0 => hx (funext fun i => by
        simpa using congrFun h0 i)
      have := h.dotProduct_mulVec_pos hx'
      have e : star (fun i => (x i : ℂ)) ⬝ᵥ (A.map ofReal *ᵥ fun i => (x i : ℂ)) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
        simp [dotProduct, mulVec]
      rw [e] at this
      simpa using this
  · intro h
    have hA : 0 ≤ A := by
      rw [Matrix.nonneg_iff_posSemidef]; exact h.posSemidef
    have hSS : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA
    have hSa : (CFC.sqrt A)ᴴ = CFC.sqrt A := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
    have hmap : A.map ofReal = ((CFC.sqrt A).map ofReal)ᴴ * (CFC.sqrt A).map ofReal := by
      rw [← conjTranspose_map _ hsemi, hSa]
      conv_lhs => rw [← hSS]
      exact Matrix.map_mul (f := Complex.ofRealHom)
    have hpsd : (A.map ofReal).PosSemidef := by
      rw [hmap]; exact posSemidef_conjTranspose_mul_self _
    rw [hpsd.posDef_iff_det_ne_zero]
    have : (A.map ofReal).det = ((A.det : ℝ) : ℂ) := by
      exact (RingHom.map_det Complex.ofRealHom A).symm
    rw [this, ofReal_ne_zero]
    exact h.det_pos.ne'

omit [DecidableEq n] in
private theorem isOpen_setOf_posDef {X : Type*} [TopologicalSpace X] {f : X → Matrix n n ℂ}
    (hf : Continuous f) (hH : ∀ x, (f x).IsHermitian) : IsOpen {x | (f x).PosDef} := by
  have hc : Continuous fun p : X × (n → ℂ) => (star p.2 ⬝ᵥ (f p.1 *ᵥ p.2)).re := by
    fun_prop
  rw [isOpen_iff_eventually]
  intro x₀ hx₀
  have hK : IsCompact (Metric.sphere (0 : n → ℂ) 1) := isCompact_sphere 0 1
  have hev : ∀ᶠ x in nhds x₀, ∀ v ∈ Metric.sphere (0 : n → ℂ) 1,
      0 < (star v ⬝ᵥ (f x *ᵥ v)).re := by
    refine hK.eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have hpos : 0 < (star v ⬝ᵥ (f x₀ *ᵥ v)).re :=
      (Complex.pos_iff.mp (hx₀.dotProduct_mulVec_pos hv0)).1
    exact continuousAt_const.eventually_lt hc.continuousAt hpos
  refine hev.mono fun x hx => posDef_iff_dotProduct_mulVec.mpr ⟨hH x, fun v hv => ?_⟩
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hr.ne']
  have h1 := hx _ hw
  rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.real_smul, Complex.re_ofReal_mul] at h1
  have hre : 0 < (star v ⬝ᵥ (f x *ᵥ v)).re := pos_of_mul_pos_right h1 (by positivity)
  refine Complex.pos_iff.mpr ⟨hre, ?_⟩
  have him := (hH x).im_star_dotProduct_mulVec_self v
  simpa using him.symm

omit [DecidableEq n] in
private theorem star_dotProduct_conjTranspose_mulVec (z : Matrix n n ℂ) (v w : n → ℂ) :
    star v ⬝ᵥ (zᴴ *ᵥ w) = star (z *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, star_mulVec]

private theorem isUnit_of_posDef_of_ker {z P : Matrix n n ℂ} (hP : P.PosDef)
    (h : ∀ v, z *ᵥ v = 0 → star v ⬝ᵥ (P *ᵥ v) = 0) : IsUnit z := by
  refine mulVec_injective_iff_isUnit.mp fun v w hvw => ?_
  by_contra hne
  have hz : z *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  have hpos := hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [h _ hz] at hpos
  exact lt_irrefl _ hpos

omit [Fintype n] [DecidableEq n] in
private theorem map_ofReal_isHermitian {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A.map ofReal).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, hA.apply i j]

private theorem map_ofReal_inv_mul {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    (A⁻¹).map ofReal * A.map ofReal = 1 ∧ A.map ofReal * (A⁻¹).map ofReal = 1 := by
  constructor
  · have e : (A⁻¹ * A).map ofReal = (A⁻¹).map ofReal * A.map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, nonsing_inv_mul A hA]
    simp
  · have e : (A * A⁻¹).map ofReal = A.map ofReal * (A⁻¹).map ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, mul_nonsing_inv A hA]
    simp

end Generic

variable {g : ℕ}

private theorem sub_bar (τ : Pt g) : τ - bar τ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [bar, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_conj]
  push_cast
  ring

private theorem conjTranspose_eq_bar {τ : Pt g} (hτ : τ.IsSymm) : τᴴ = bar τ := by
  ext i j
  simp [bar, conjTranspose_apply, hτ.apply i j]

private theorem bar_isSymm {τ : Pt g} (hτ : τ.IsSymm) : (bar τ).IsSymm := by
  ext i j
  simp [bar, hτ.apply i j]

private theorem conjTranspose_bar {τ : Pt g} (hτ : τ.IsSymm) : (bar τ)ᴴ = τ := by
  ext i j
  simp [bar, conjTranspose_apply, hτ.apply i j]

private theorem map_im_isSymm {τ : Pt g} (hτ : τ.IsSymm) : (τ.map im).IsSymm := by
  ext i j
  simp [hτ.apply i j]

private theorem inv_sub_bar {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) :
    (τ₀ - bar τ₀)⁻¹ = (-(I / 2)) • ((τ₀.map im)⁻¹).map ofReal := by
  have hdet : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  rw [sub_bar]
  refine inv_eq_left_inv ?_
  rw [smul_mul_smul_comm, (map_ofReal_inv_mul hdet).1]
  have hI : -(I / 2) * (2 * I) = 1 := by
    rw [show -(I / 2) * (2 * I) = -(I * I) by ring, I_mul_I, neg_neg]
  rw [hI, one_smul]

private theorem disc_form_eq {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) (s : Pt g) :
    (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s =
      (I / 2) • (((τ₀ - bar τ₀)⁻¹ + s) - ((τ₀ - bar τ₀)⁻¹ + s)ᴴ) -
        ((τ₀ - bar τ₀)⁻¹ + s)ᴴ * (τ₀.map im).map ofReal * ((τ₀ - bar τ₀)⁻¹ + s) := by
  have hdet : IsUnit (τ₀.map im).det := (isUnit_iff_isUnit_det _).mp h₀.2.isUnit
  have hinv := map_ofReal_inv_mul hdet
  have hherm : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    map_ofReal_isHermitian (map_im_isSymm h₀.1).inv
  have hleft : ∀ M : Pt g, ((τ₀.map im)⁻¹).map ofReal * ((τ₀.map im).map ofReal * M) = M := by
    intro M
    rw [← Matrix.mul_assoc, hinv.1, Matrix.one_mul]
  rw [inv_sub_bar h₀]
  simp only [conjTranspose_add, conjTranspose_smul, hherm, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hinv.2, Matrix.mul_one, hleft]
  simp only [star_neg, star_div₀, star_def, conj_I, map_ofNat]
  match_scalars <;> first
    | ring1
    | (ring_nf; simp [I_sq]; ring1)

private theorem im_add_im {τ₀ τ : Pt g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm) :
    (τ.map im).map ofReal + (τ₀.map im).map ofReal =
      (I / 2) • ((τ - bar τ₀)ᴴ - (τ - bar τ₀)) := by
  rw [conjTranspose_sub, conjTranspose_eq_bar hτ, conjTranspose_bar h₀]
  have e : bar τ - τ₀ - (τ - bar τ₀) = -((τ - bar τ) + (τ₀ - bar τ₀)) := by abel
  rw [e, sub_bar, sub_bar, ← smul_add, smul_neg, smul_smul]
  have hI : I / 2 * (2 * I) = -1 := by
    rw [show I / 2 * (2 * I) = I * I by ring, I_mul_I]
  rw [hI, neg_one_smul, neg_neg]

private theorem inv_form_eq {τ₀ τ : Pt g} (h₀ : τ₀.IsSymm) (hτ : τ.IsSymm)
    (hu : IsUnit (τ - bar τ₀).det) :
    (I / 2) • ((τ - bar τ₀)⁻¹ - ((τ - bar τ₀)⁻¹)ᴴ) -
        ((τ - bar τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - bar τ₀)⁻¹ =
      ((τ - bar τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - bar τ₀)⁻¹ := by
  have huz : (τ - bar τ₀) * (τ - bar τ₀)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hzu : ((τ - bar τ₀)⁻¹)ᴴ * (τ - bar τ₀)ᴴ = 1 := by
    rw [← conjTranspose_mul, huz, conjTranspose_one]
  have hsum : ((τ - bar τ₀)⁻¹)ᴴ * (τ.map im).map ofReal * (τ - bar τ₀)⁻¹ +
      ((τ - bar τ₀)⁻¹)ᴴ * (τ₀.map im).map ofReal * (τ - bar τ₀)⁻¹ =
      (I / 2) • ((τ - bar τ₀)⁻¹ - ((τ - bar τ₀)⁻¹)ᴴ) := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, im_add_im h₀ hτ, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hzu, Matrix.one_mul, Matrix.mul_assoc, huz, Matrix.mul_one]
  rw [← hsum]
  abel

private theorem im_posDef {τ : Pt g} (hτ : τ ∈ siegel g) : ((τ.map im).map ofReal).PosDef :=
  posDef_map_ofReal_iff.mpr hτ.2

private theorem isUnit_sub_bar {τ₀ τ : Pt g} (h₀ : τ₀ ∈ siegel g) (hτ : τ ∈ siegel g) :
    IsUnit (τ - bar τ₀).det := by
  rw [← isUnit_iff_isUnit_det]
  refine isUnit_of_posDef_of_ker ((im_posDef hτ).add (im_posDef h₀)) fun v hv => ?_
  rw [im_add_im h₀.1 hτ.1, smul_mulVec, sub_mulVec, hv, sub_zero, dotProduct_smul,
    star_dotProduct_conjTranspose_mulVec, hv, star_zero, zero_dotProduct, smul_zero]

private theorem isUnit_of_mem_disc {τ₀ s : Pt g} (h₀ : τ₀ ∈ siegel g) (hs : s ∈ disc τ₀) :
    IsUnit ((τ₀ - bar τ₀)⁻¹ + s).det := by
  rw [← isUnit_iff_isUnit_det]
  have hP := hs.2
  rw [disc_form_eq h₀] at hP
  refine isUnit_of_posDef_of_ker hP fun v hv => ?_
  rw [sub_mulVec, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hv,
    mulVec_zero, mulVec_zero, dotProduct_sub, dotProduct_smul, dotProduct_sub,
    star_dotProduct_conjTranspose_mulVec, hv]
  simp

private theorem co_mem_disc {τ₀ τ : Pt g} (h₀ : τ₀ ∈ siegel g) (hτ : τ ∈ siegel g) :
    co τ₀ τ ∈ disc τ₀ ∧ siegelChartInverse τ₀ (co τ₀ τ) = τ := by
  have hu := isUnit_sub_bar h₀ hτ
  have hsymm : (co τ₀ τ).IsSymm :=
    (hτ.1.sub (bar_isSymm h₀.1)).inv.sub (h₀.1.sub (bar_isSymm h₀.1)).inv
  have hz : (τ₀ - bar τ₀)⁻¹ + co τ₀ τ = (τ - bar τ₀)⁻¹ := by
    simp [co]
  refine ⟨⟨hsymm, ?_⟩, ?_⟩
  · rw [disc_form_eq h₀, hz, inv_form_eq h₀.1 hτ.1 hu]
    have hzu : IsUnit (τ - bar τ₀)⁻¹ :=
      isUnit_nonsing_inv_iff.mpr ((isUnit_iff_isUnit_det _).mpr hu)
    exact (IsUnit.posDef_star_left_conjugate_iff hzu).mpr (im_posDef hτ)
  · rw [siegelChartInverse, hz, nonsing_inv_nonsing_inv _ hu]
    abel

private theorem siegelChartInverse_mem_siegel {τ₀ s : Pt g} (h₀ : τ₀ ∈ siegel g) (hs : s ∈ disc τ₀) :
    siegelChartInverse τ₀ s ∈ siegel g ∧ co τ₀ (siegelChartInverse τ₀ s) = s := by
  have hz := isUnit_of_mem_disc h₀ hs
  have hsub : siegelChartInverse τ₀ s - bar τ₀ = ((τ₀ - bar τ₀)⁻¹ + s)⁻¹ := by
    rw [siegelChartInverse]
    abel
  have hzsymm : ((τ₀ - bar τ₀)⁻¹ + s).IsSymm := (h₀.1.sub (bar_isSymm h₀.1)).inv.add hs.1
  have hτsymm : (siegelChartInverse τ₀ s).IsSymm := (bar_isSymm h₀.1).add hzsymm.inv
  have hu : IsUnit (siegelChartInverse τ₀ s - bar τ₀).det := by
    rw [hsub]
    exact isUnit_nonsing_inv_det _ hz
  have key := inv_form_eq h₀.1 hτsymm hu
  rw [hsub, nonsing_inv_nonsing_inv _ hz] at key
  have hM := hs.2
  rw [disc_form_eq h₀, key] at hM
  refine ⟨⟨hτsymm, posDef_map_ofReal_iff.mp
    ((IsUnit.posDef_star_left_conjugate_iff ((isUnit_iff_isUnit_det _).mpr hz)).mp hM)⟩, ?_⟩
  rw [co, hsub, nonsing_inv_nonsing_inv _ hz]
  abel

private theorem convex_disc {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) : Convex ℝ (disc τ₀) := by
  rw [convex_iff_forall_pos]
  intro s hs t ht a b ha hb hab
  refine ⟨(hs.1.smul a).add (ht.1.smul b), ?_⟩
  obtain rfl : b = 1 - a := by linarith
  have hid : (1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
        (a • s + (1 - a) • t)ᴴ * (τ₀.map im).map ofReal * (a • s + (1 - a) • t) =
      (a : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s) +
        ((1 - a : ℝ) : ℂ) • ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - tᴴ * (τ₀.map im).map ofReal * t) +
        ((a * (1 - a) : ℝ) : ℂ) • ((s - t)ᴴ * (τ₀.map im).map ofReal * (s - t)) := by
    rw [← Complex.coe_smul a s, ← Complex.coe_smul (1 - a) t]
    simp only [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, star_def, conj_ofReal,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul]
    push_cast
    match_scalars <;> ring
  rw [hid]
  have hY : ((τ₀.map im).map ofReal).PosSemidef := (im_posDef h₀).posSemidef
  refine ((hs.2.smul (a := (a : ℂ)) ?_).add (ht.2.smul (a := ((1 - a : ℝ) : ℂ)) ?_)).add_posSemidef
    ((hY.conjTranspose_mul_mul_same (s - t)).smul (a := ((a * (1 - a) : ℝ) : ℂ)) ?_)
  · exact_mod_cast ha
  · exact_mod_cast hb
  · exact_mod_cast (mul_pos ha hb).le

private theorem isOpen_disc {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) :
    ∃ O, IsOpen O ∧ disc τ₀ = O ∩ {s | s.IsSymm} := by
  have hherm : (((τ₀.map im)⁻¹).map ofReal)ᴴ = ((τ₀.map im)⁻¹).map ofReal :=
    map_ofReal_isHermitian (map_im_isSymm h₀.1).inv
  refine ⟨{s | ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal -
      sᴴ * (τ₀.map im).map ofReal * s).PosDef}, isOpen_setOf_posDef ?_ fun s => ?_, ?_⟩
  · exact continuous_const.sub
      ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
  · refine IsHermitian.sub ?_ (isHermitian_conjTranspose_mul_mul s (im_posDef h₀).isHermitian)
    rw [IsHermitian, conjTranspose_smul, hherm]
    norm_num
  · ext s
    simp only [disc, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_comm

private theorem continuousOn_co {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) :
    ContinuousOn (co τ₀) (siegel g) := by
  intro τ hτ
  have hdet := isUnit_sub_bar h₀ hτ
  have hinv : ContinuousAt Inv.inv (τ - bar τ₀) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  have hsub : ContinuousAt (fun x : Pt g => x - bar τ₀) τ :=
    (continuous_id.sub continuous_const).continuousAt
  exact ((ContinuousAt.comp (f := fun x : Pt g => x - bar τ₀) hinv hsub).sub
    continuousAt_const).continuousWithinAt

private theorem continuousOn_siegelChartInverse {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) :
    ContinuousOn (siegelChartInverse τ₀) (disc τ₀) := by
  intro s hs
  have hdet := isUnit_of_mem_disc h₀ hs
  have hinv : ContinuousAt Inv.inv ((τ₀ - bar τ₀)⁻¹ + s) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet.ne_zero
  have hadd : ContinuousAt (fun x : Pt g => (τ₀ - bar τ₀)⁻¹ + x) s :=
    (continuous_const.add continuous_id).continuousAt
  exact (continuousAt_const.add
    (ContinuousAt.comp (f := fun x : Pt g => (τ₀ - bar τ₀)⁻¹ + x) hinv hadd)).continuousWithinAt

theorem L6_holds : L6 := by
  intro g τ₀ h₀
  exact ⟨fun τ hτ => co_mem_disc h₀ hτ,
    fun s hs => ⟨(siegelChartInverse_mem_siegel h₀ hs).1, (siegelChartInverse_mem_siegel h₀ hs).2,
      (isUnit_iff_ne_zero.mp (isUnit_of_mem_disc h₀ hs))⟩,
    sub_self _, convex_disc h₀, isOpen_disc h₀, continuousOn_co h₀, continuousOn_siegelChartInverse h₀⟩

end SiegelZilberPink
