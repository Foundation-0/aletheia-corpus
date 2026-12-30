import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma expTwoPiI_add₁₀ (a b : ℝ) : ee (a + b) = ee a * ee b := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma expTwoPiI_zero₄ : ee 0 = 1 := by simp [ee]

private lemma expTwoPiI_nat_mul₄ (n : ℕ) (t : ℝ) : ee (n * t) = ee t ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma int_of_expTwoPiI_eq_one {t : ℝ} (h : ee t = 1) : ∃ n : ℤ, t = n := by
  unfold ee at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma omegaForm_add_left (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E (x + y) z = om E x z + om E y z := by
  simp [om, add_dotProduct]

private lemma omegaForm_add_right (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    om E x (y + z) = om E x y + om E x z := by
  simp [om, mulVec_add, dotProduct_add]

private lemma omegaForm_neg_left (E : Matrix ι ι ℤ) (x z : ι → ℝ) : om E (-x) z = -om E x z := by
  simp [om]

private lemma omegaForm_swap_eq_neg {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : om E x y = -om E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold om
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma intBilinForm_self {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : om E x x = 0 := by
  have := omegaForm_swap_eq_neg hE x x; linarith

private lemma dual_add {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [omegaForm_add_left, hm, hn]; push_cast; ring⟩

private lemma dual_neg {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [omegaForm_neg_left, hm]; push_cast; ring⟩

private def twist (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := ee (om E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma twist_comm {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (twist E W w).comp (twist E W w') = ee (om E w' w) • (twist E W w').comp (twist E W w) := by
  ext F p
  simp only [twist, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : ee (om E w p / 2) * ee (om E w' (p + w) / 2) =
      ee (om E w' w) * (ee (om E w' p / 2) * ee (om E w (p + w') / 2)) := by
    rw [← expTwoPiI_add₁₀, ← expTwoPiI_add₁₀, ← expTwoPiI_add₁₀]
    congr 1
    rw [omegaForm_add_right, omegaForm_add_right, omegaForm_swap_eq_neg hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma twist_neg {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (twist E W w).comp (twist E W (-w)) = LinearMap.id := by
  ext F p
  simp only [twist, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← expTwoPiI_add₁₀, omegaForm_neg_left, omegaForm_add_right, intBilinForm_self hE]
  have : om E w p / 2 + -(om E w p + 0) / 2 = 0 := by ring
  rw [this, expTwoPiI_zero₄, one_mul]

private lemma twist_translate {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (hTr : ∀ y z (f : (ι → ℝ) → ℂ), Tr E y (Tr E z f) = ee (om E z y / 2) • Tr E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    twist E W w (fun x : W => Tr E y θ x) = ee (om E y w / 2) • fun x : W => Tr E (w + y) θ x := by
  funext p
  have h := congrFun (hTr w y θ) p
  simp only [twist, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem C5_of : A1 → C5 := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ hdep
  have hTr := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => Tr E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => hbsub (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := hdep (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (hbli.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← hbspan, rank_span_set hbli]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, Tr, om, ee] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' hdw hdw'
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, twist E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (twist E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, twist_translate hTr]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, dual_add hu y.2⟩, rfl⟩)
    exact hle hF
  have hdet : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((twist E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have hnu : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact dual_neg hu
    have h : ((twist E W u).restrict (hmaps u hu)).comp ((twist E W (-u)).restrict (hmaps (-u) hnu))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (twist_neg hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((twist E W a).restrict (hmaps a hdw)).comp ((twist E W a').restrict (hmaps a' hdw'))
      = ee (om E w' w) • ((twist E W a').restrict (hmaps a' hdw')).comp
        ((twist E W a).restrict (hmaps a hdw)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (twist_comm hE a a') F
  have hpow : ee (om E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have hne := mul_ne_zero (hdet a hdw) (hdet a' hdw')
    refine mul_right_cancel₀ hne ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := int_of_expTwoPiI_eq_one ((expTwoPiI_nat_mul₄ _ _).trans hpow)
  refine ⟨-n, ?_⟩
  rw [omegaForm_swap_eq_neg hE w w', mul_neg, hn]
  push_cast
  ring

end MumfordTateComplexity
