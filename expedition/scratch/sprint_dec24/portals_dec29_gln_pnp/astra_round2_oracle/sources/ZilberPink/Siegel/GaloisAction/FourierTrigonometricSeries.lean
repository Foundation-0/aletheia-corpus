import ZilberPink.Siegel.GaloisAction.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaGaloisAction
open Matrix Complex Filter Topology MeasureTheory UnitAddTorus
variable {d : Type} [Fintype d]

abbrev muT (d : Type) [Fintype d] : Measure (UnitAddTorus d) := Measure.pi fun _ => AddCircle.haarAddCircle
def pr (t : d → ℝ) : UnitAddTorus d := fun i => (t i : UnitAddCircle)
theorem isOpenQuotientMap_torusProjection : IsOpenQuotientMap (pr (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
def lf (x : UnitAddTorus d) : d → ℝ := Function.surjInv isOpenQuotientMap_torusProjection.surjective x
theorem exists_int_lift_torusProjection_eq_add (t : d → ℝ) : ∃ m : d → ℤ, cr (lf (pr t)) = cr t + cz m := by
  have h : pr (lf (pr t)) = pr t := Function.surjInv_eq _ _
  have : ∀ i, ∃ n : ℤ, lf (pr t) i = t i + n := fun i => by
    obtain ⟨n, hn⟩ := (QuotientAddGroup.eq.1 (congrFun h i).symm)
    exact ⟨n, by simp at hn; linarith⟩
  choose m hm using this
  exact ⟨m, by ext i; simp [cr, hm, cz_apply_eq_intCast]⟩
theorem mFourier_pr_eq_ex_dotProduct (n : d → ℤ) (t : d → ℝ) : mFourier n (pr t) = ex (cz n ⬝ᵥ cr t) := by
  simp only [mFourier, pr, ContinuousMap.coe_mk, fourier_coe_apply, ex, dotProduct, Finset.mul_sum, exp_sum]
  congr 1; ext i; congr 1; simp [cz_apply_eq_intCast, cr, mul_assoc]

def Per (G : (d → ℂ) → ℂ) : Prop := ∀ z m, G (z + cz m) = G z
def hat (G : (d → ℂ) → ℂ) (w : d → ℂ) (x : UnitAddTorus d) : ℂ := G (w + cr (lf x))
def avg (G : (d → ℂ) → ℂ) (w : d → ℂ) : ℂ := ∫ x, hat G w x ∂muT d
variable {G : (d → ℂ) → ℂ}
theorem torusDescent_torusProjection (hp : Per G) (w : d → ℂ) (t : d → ℝ) : hat G w (pr t) = G (w + cr t) := by
  obtain ⟨m, hm⟩ := exists_int_lift_torusProjection_eq_add t
  rw [hat, hm, ← add_assoc, hp]
theorem hat_cont (hc : Continuous G) (hp : Per G) : Continuous fun p : (d → ℂ) × UnitAddTorus d => hat G p.1 p.2 := by
  rw [← (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_torusProjection).continuous_comp_iff]
  simp only [Function.comp_def, Prod.map, id, torusDescent_torusProjection hp]
  unfold cr; fun_prop
theorem hat_int (hc : Continuous G) (hp : Per G) (w : d → ℂ) : Integrable (hat G w) (muT d) :=
  ((hat_cont hc hp).comp (Continuous.prodMk_right w)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem avg_real (hp : Per G) {w : d → ℂ} (hw : IsRealVector₂ w) : avg G w = avg G 0 := by
  rw [avg, avg, ← integral_add_right_eq_self (hat G 0) (pr fun i => (w i).re)]
  congr 1; ext x
  obtain ⟨t, rfl⟩ := isOpenQuotientMap_torusProjection.surjective x
  have : pr t + (pr fun i => (w i).re) = pr (t + fun i => (w i).re) := by ext i; simp [pr]
  rw [this, torusDescent_torusProjection hp, torusDescent_torusProjection hp]; congr 1
  ext i; apply Complex.ext <;> simp [cr, hw i, add_comm]
theorem avg_diff (he : Ent G) (hp : Per G) (p q : d → ℂ) : Differentiable ℂ fun ζ : ℂ => avg G (p + ζ • q) := by
  intro ζ₀
  let F : UnitAddTorus d → ℂ → ℂ := fun x ζ => hat G (p + ζ • q) x
  have hF : Continuous F.uncurry :=
    (hat_cont he.1 hp).comp (f := fun z : UnitAddTorus d × ℂ => (p + z.2 • q, z.1)) (by fun_prop)
  have hd : ∀ x, Differentiable ℂ (F x) := fun x => by
    simpa only [F, hat, add_right_comm p] using he.2 (p + cr (lf x)) q
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall ζ₀ 2)).exists_bound_of_continuousOn hF.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := muT d) (F := fun ζ x => F x ζ)
    (F' := fun ζ x => deriv (F x) ζ) (bound := fun _ => C / 1) (Metric.ball_mem_nhds ζ₀ one_pos)
    (Eventually.of_forall fun ζ => (hat_int he.1 hp _).1) (hat_int he.1 hp _)
    ((measurable_deriv_with_param hF).comp (measurable_prodMk_right)).aestronglyMeasurable
    (Eventually.of_forall fun x ζ hζ => ?_) (integrable_const _)
    (Eventually.of_forall fun x ζ _ => (hd x ζ).hasDerivAt)).2.differentiableAt
  refine norm_deriv_le_of_forall_mem_sphere_norm_le one_pos (hd x).diffContOnCl fun z hz => hC (x, z) ⟨trivial, ?_⟩
  have := dist_triangle z ζ ζ₀
  rw [Metric.mem_sphere] at hz
  rw [Metric.mem_ball] at hζ
  rw [Metric.mem_closedBall]; linarith
theorem avg_const (he : Ent G) (hp : Per G) (w : d → ℂ) : avg G w = avg G 0 := by
  have := line_zero ((avg_diff he hp (cr fun i => (w i).re) (cr fun i => (w i).im)).sub_const (avg G 0))
    (fun x => sub_eq_zero.2 (avg_real hp fun i => by simp [cr])) I
  convert sub_eq_zero.1 this using 2
  ext i; apply Complex.ext <;> simp [cr]
theorem avg_zero (he : Ent G) (hp : Per G)
    (H : ∀ n : d → ℤ, ∃ (c : ℂ) (w : d → ℂ), ∀ z, ex (cz n ⬝ᵥ z) * G z = c * G (w + z)) (h0 : avg G 0 = 0) (z : d → ℂ) :
    G z = 0 := by
  refine he.real_zero (fun y hy => ?_) z
  let f : C(UnitAddTorus d, ℂ) := ⟨hat G 0, (hat_cont he.1 hp).comp (Continuous.prodMk_right 0)⟩
  have hc : mFourierCoeff f = 0 := by
    ext n
    obtain ⟨c, w, h⟩ := H (-n)
    have : mFourierCoeff f n = ∫ x, c * hat G w x ∂muT d := by
      change ∫ x, mFourier (-n) x • hat G 0 x ∂muT d = _
      congr 1; ext x
      obtain ⟨t, rfl⟩ := isOpenQuotientMap_torusProjection.surjective x
      rw [mFourier_pr_eq_ex_dotProduct, torusDescent_torusProjection hp, torusDescent_torusProjection hp, zero_add, smul_eq_mul, h]
    rw [this, integral_const_mul]
    change c * avg G w = 0
    rw [avg_const he hp, h0, mul_zero]
  have hs := hasSum_mFourier_series_of_summable (f := f) (by rw [hc]; exact summable_zero)
  simp only [hc, Pi.zero_apply, zero_smul] at hs
  have : hat G 0 (pr fun i => (y i).re) = 0 := DFunLike.congr_fun (hs.unique hasSum_zero) _
  rwa [torusDescent_torusProjection hp, zero_add, ← hy.eq] at this
theorem four_uniq {Ξ : Type} [DecidableEq d] {b : Ξ → ℂ} (hb : Summable fun ξ => ‖b ξ‖) (n : Ξ → d → ℤ)
    (h : ∀ t : d → ℝ, ∑' ξ, b ξ * ex (cz (n ξ) ⬝ᵥ cr t) = 0) (n₀ : d → ℤ) :
    HasSum (fun ξ => if n₀ = n ξ then b ξ else 0) 0 := by
  have h1 : Summable fun ξ => b ξ • mFourier (n ξ) :=
    Summable.of_norm (by simpa only [norm_smul, mFourier_norm, mul_one] using hb)
  have h2 : ∑' ξ, b ξ • mFourier (n ξ) = 0 := by
    ext x
    obtain ⟨t, rfl⟩ := isOpenQuotientMap_torusProjection.surjective x
    rw [← ContinuousMap.tsum_apply h1]
    simpa [mFourier_pr_eq_ex_dotProduct] using h t
  have h3 := (h2 ▸ h1.hasSum).mapL ((innerSL ℂ (ContinuousMap.toLp (E := ℂ) 2 (muT d) ℂ (mFourier n₀))).comp
    (ContinuousMap.toLp (E := ℂ) 2 (muT d) ℂ))
  rw [map_zero] at h3
  refine (funext fun ξ => ?_ : (fun ξ => if n₀ = n ξ then b ξ else 0) = _) ▸ h3
  have := orthonormal_iff_ite.1 (orthonormal_mFourier (d := d)) n₀ (n ξ)
  rw [map_smul, smul_eq_mul]
  change _ = b ξ * inner ℂ (mFourierLp 2 n₀) (mFourierLp 2 (n ξ))
  rw [this]; simp

end SiegelZilberPink.ThetaGaloisAction
