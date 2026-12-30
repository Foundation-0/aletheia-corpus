module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationUltralimit.LawConvergence
public import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.FilUltralimit
universe u
open HCone Fil

section One
variable {L : Type*} [RkLat L]

theorem integral_law_eq (x : Fil L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.law = ∫ p, f p.1 ∂law2 x x := by
  rw [← map_fst_jointLaw x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem lev_id : Lev id := ⟨monotone_id, 1, fun a => by simp⟩

theorem lev_mul (t : ℝ≥0) : Lev fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem level_clip (A : ℝ≥0) : Lev fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem dist_comp_left_sq {φ : ℝ → ℝ} (h : Lev φ) (x y : Fil L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂law2 x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_id lev_id y]
  rw [dist_sq, law2_comp, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_addConst_le (x : Fil L) (c d : ℝ) : dist (x.addConst c) (x.addConst d) ≤ |c - d| * √(mass L) :=
  dist_le_of_le (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem norm_box_sq_eq_inner (x y : Fil L) : nrm (x ⊞₂ y) ^ 2 = ip (x ⊞₂ y) x + ip (x ⊞₂ y) y := by
  have h₁ := dist_box_self x y
  have h₂ := dist_box_self y x
  rw [box_comm y x] at h₂
  rw [ip, ip, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, RkLat (L i)] {N : Type u} [RkLat N]
  {U : RkLat.IsUltra 𝒰 L N} {x y : ∀ i, Fil (L i)} {z w : Fil N}

namespace IsLim

theorem tendsto_law (hx : IsLim U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).law) 𝒰 (𝓝 (∫ a, f a ∂z.law)) := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_law_eq _ hf]
  exact hx.tendsto_law2 hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC0)

theorem tendsto_inner_of_isLim₂ (hx : IsLim U x z) (hy : IsLim U y w) : Tendsto (fun i => ip (x i) (y i)) 𝒰 (𝓝 (ip z w)) := by
  simp only [ip_eq_integral_law2]
  refine hx.tendsto_law2 hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_nrm (hx : IsLim U x z) : Tendsto (fun i => nrm (x i)) 𝒰 (𝓝 (nrm z)) := by
  simpa only [coneInner_self, Real.sqrt_sq (nrm_nonneg _)] using (hx.tendsto_inner_of_isLim₂ hx).sqrt

theorem tendsto_dist (hx : IsLim U x z) (hy : IsLim U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [coneInner_self, ← dist_sq_eq, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_inner_of_isLim₂ hx).add (hy.tendsto_inner_of_isLim₂ hy)).sub ((hx.tendsto_inner_of_isLim₂ hy).const_mul 2)).sqrt

theorem tendsto_mean (hx : IsLim U x z) : Tendsto (fun i => (x i).mean) 𝒰 (𝓝 z.mean) :=
  hx.tendsto_law continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : IsLim U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : IsLim U y z :=
  ⟨hx.ui.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.cls_congr (h.mono fun i hi => by rw [hi])⟩

theorem of_step (hx : HasUniformSquareTails 𝒰 x) (h : ∀ a, clsStep U x a = z.step a) : IsLim U x z :=
  ⟨hx, fun a => by simp only [limStep, h, ← z.left]⟩

theorem of_dist (hx : IsLim U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : IsLim U y z := by
  obtain ⟨w, hy⟩ := exists_isLim U (x := y) <| HasUniformSquareTails.of_near fun ε hε =>
    ⟨x, hx.ui, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_dist hy) h)]

theorem ind (U : RkLat.IsUltra 𝒰 L N) (S : ∀ i, L i) : IsLim U (fun i => ind (S i)) (ind (U.cls S)) := by
  refine of_step (HasUniformSquareTails.of_within (R := 1) (.of_forall fun i => ⟨fun a ha => ind_step_of_nonpos _ (by linarith),
    fun a ha => ind_step_of_one_lt _ ha⟩)) fun a => ?_
  simp only [clsStep, ind_step]
  split_ifs
  exacts [U.cls_top, rfl, U.cls_bot]

theorem const (U : RkLat.IsUltra 𝒰 L N) (c : ℝ) : IsLim U (fun _ => const c) (const c) := by
  refine of_step (HasUniformSquareTails.of_within (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => const_step_of_le (ha.trans (neg_abs_le c)),
      fun a ha => const_step_of_lt ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [clsStep, const_step]
  split_ifs
  exacts [U.cls_top, U.cls_bot]

theorem box (hx : IsLim U x z) (hy : IsLim U y w) : IsLim U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, hv⟩ := exists_isLim U (hx.ui.box hy.ui)
  have norm : nrm v ^ 2 = nrm (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (hv.tendsto_nrm.pow 2) ?_
    simp only [nrm_box_sq]
    exact ((hx.tendsto_nrm.pow 2).add (hy.tendsto_nrm.pow 2)).add ((hx.tendsto_inner_of_isLim₂ hy).const_mul 2)
  have prod : nrm v ^ 2 = ip v z + ip v w := by
    refine tendsto_nhds_unique (hv.tendsto_nrm.pow 2) ?_
    simp only [norm_box_sq_eq_inner]
    exact (hv.tendsto_inner_of_isLim₂ hx).add (hv.tendsto_inner_of_isLim₂ hy)
  rwa [← eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : IsLim U x z) {φ : ℝ → ℝ} (h : Lev φ) (hc : Continuous φ) :
    IsLim U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, hv⟩ := exists_isLim U (hx.ui.comp h)
  obtain ⟨C, hC⟩ := h.growth
  have lim := hx.tendsto_law2 hv (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_comp_left_sq h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem clip (hx : IsLim U x z) (A : ℝ≥0) : IsLim U (fun i => (x i).clip A) (z.clip A) := by
  simpa only [clip_eq_comp A (level_clip A)] using hx.comp (level_clip A) (by fun_prop)

theorem smul (hx : IsLim U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    IsLim U (fun i => t i • x i) (τ • z) := by
  have fixed : IsLim U (fun i => τ • x i) (τ • z) := by
    simpa only [smul_eq_comp τ (lev_mul τ)] using hx.comp (lev_mul τ) (by fun_prop)
  refine fixed.of_dist ?_
  simpa only [HCone.dist_ray, sub_self, abs_zero, zero_mul, nrm] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_nrm

theorem addConst (hx : IsLim U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    IsLim U (fun i => (x i).addConst (c i)) (z.addConst γ) := by
  have fixed : IsLim U (fun i => (x i).addConst γ) (z.addConst γ) := by
    simpa only [box_const] using hx.box (const U γ)
  refine fixed.of_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_addConst_le _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_mass.sqrt

theorem mapVal {L' : I → Type u} [∀ i, RkLat (L' i)] {N' : Type u} [RkLat N'] (U' : RkLat.IsUltra 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (hv : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : IsLim U x z) : IsLim U' (fun i => mapVal (f i) (hv i) (ht i) (x i)) (mapVal F hV hT z) := by
  refine ⟨hx.ui.of_law (.of_forall fun i => law_mapVal _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => clsStep U x b :=
    Antitone.directed_ge fun _ _ h => antitone_clsStep U x h
  rw [mapVal_step, hx.step, limStep, limStep, iInf_subtype', iInf_subtype',
    RkLat.map_iInf_of_directed F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem of_map {L₀ : Type*} [RkLat L₀] (f : ∀ i, L₀ →o L i) (hv : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : Fil L₀) :
    IsLim U (fun i => Fil.mapVal (f i) (hv i) (ht i) z) (Fil.mapVal F hV hT z) :=
  of_step (HasUniformSquareTails.of_const_law (.of_forall fun _ => law_mapVal _ _ _ _)) fun _ => (hF _).symm

end IsLim
end AbcFoundations.FilUltralimit
