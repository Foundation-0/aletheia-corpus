module

public import AbcConjecture.Foundations.Heights.Transfer.Place
public import AbcConjecture.Foundations.Heights.Variables.Basic

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

theorem LimitPlaceIndex.IsAdmissiblePlace.tendsto_depth {R : Regime} {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_log.1

theorem LimitPlaceIndex.IsAdmissiblePlace.log_pos {R : Regime} {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace Setup
variable {R : Regime} (S : Setup R)

theorem lam_atTop_along : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.lam_top).mono_left R.hU

theorem one_le_scales : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.lam_atTop_along.eventually_ge_atTop 1).and (R.tendsto_J.eventually_ge_atTop 1)

theorem tendsto_rescale {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendsto_depth.mul hf).congr' ?_
  filter_upwards [h.log_pos, S.one_le_scales] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendsto_unscale {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendsto_depth hd.ne').congr' ?_
  filter_upwards [h.log_pos, S.one_le_scales] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem Rep.tendsto_norm_rep_div {x : S.X} {y} (h : S.Rep y x.1) :
    Tendsto (fun i => HCone.nrm (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (nrm x)) := (Rep.tendsto_nrm h).1

theorem Rep.tendsto_dist_rep_div {x z : S.X} {y y'} (h : S.Rep y x.1) (h' : S.Rep y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := Rep.tendsto_dist h h'

theorem exists_standard_nat {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bdd a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x ∧ ∀ i, HarderNarasimhan.IsIntegerLabel (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.exists_standard (a := c) (x := x) (Bdd.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem clip_mem_bounded (a : ℝ≥0) (x : S.X) : S.clip a x ∈ S.bdd (2 * a) := S.ultralimitClip_mem_bounded_of_tame a x.1 x.2

namespace LimPlace.Laws
variable {v : S.LimPlace} (h : v.Laws)
include h

theorem place_busemann_zero (p : v.B) : v.auxiliaryFunction₃ 0 p = 0 := by
  simpa [BoxCone.zero_smul'] using h.b_smul 0 0 p

theorem busemann_sub_busemann_le (x y : S.X) (p q : v.B) :
    v.auxiliaryFunction₃ x p - v.auxiliaryFunction₃ y q ≤ dist x y * dist p (v.ν 0) + nrm y * dist p q := by
  have h₁ := h.b_lip x y p (v.ν 0)
  have h₂ := h.b_lip y 0 p q
  rw [h.b_base, h.b_base] at h₁
  rw [h.place_busemann_zero, h.place_busemann_zero] at h₂
  rw [nrm]
  linarith

theorem tendsto_place_busemann {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.auxiliaryFunction₃ (x a) (p a)) l (𝓝 (v.auxiliaryFunction₃ x₀ p₀)) := by
  have dx := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (dx.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (nrm x₀))
  have low := (dx.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.auxiliaryFunction₃ x₀ p₀))
    (by simpa using up.const_add (v.auxiliaryFunction₃ x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.busemann_sub_busemann_le x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), nrm] at this
    linarith
  · linarith [h.busemann_sub_busemann_le (x a) x₀ (p a) p₀]

theorem continuous_nu_map : Continuous v.ν :=
  (LipschitzWith.mk_one h.ν_lip).continuous

theorem tendsto_busemann_clip (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.auxiliaryFunction₃ (S.clip a y) (v.ν (ξ • S.clip a z))) atTop (𝓝 (v.auxiliaryFunction₃ y (v.ν (ξ • z)))) :=
  h.tendsto_place_busemann (S.tendsto_clip_atTop y) ((h.continuous_nu_map.tendsto _).comp
    ((BoxCone.continuous_smul'.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendsto_clip_atTop z))))
end LimPlace.Laws
end Setup

end AbcFoundations.Heights
