import PCurvature.Hull.Use.Combo
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace PCurvatureTheory.Hull.Use
open Matrix Function

theorem auerbach {X : Type} [Fintype X] {K : Set (X → ℂ)} (hK : IsCompact K) :
    ∃ u φ : X → X → ℂ, (∀ v, ∑ i, (φ i ⬝ᵥ v) • u i = v) ∧ ∀ i, ∀ v ∈ K, ‖φ i ⬝ᵥ v‖ ≤ K.indicator 1 (u i) := by
  classical
  obtain ⟨P, ⟨u₀, h0, hP⟩, max⟩ := (Set.toFinite {P : Set X | ∃ u : X → X → ℂ, (of u).det ≠ 0 ∧ ∀ i ∈ P, u i ∈ K}).exists_maximal
    ⟨∅, of.symm 1, by simp⟩
  have m : u₀ ∈ Set.univ.pi fun i => insert (u₀ i) K := fun _ _ => .inl rfl
  obtain ⟨u, hu, best⟩ := (isCompact_univ_pi fun i => hK.insert (u₀ i)).exists_isMaxOn ⟨_, m⟩ (f := fun u => ‖(of u).det‖)
    (Continuous.matrix_det (A := of) continuous_id).norm.continuousOn
  have pos : 0 < ‖(of u).det‖ := (norm_pos_iff.2 h0).trans_le (best m)
  have unit := (norm_pos_iff.1 pos).isUnit
  have inK (i) (h : i ∈ P) : u i ∈ K := (hu i trivial).elim (· ▸ hP i h) id
  have e (i v) : ((of u)⁻¹ · i) ⬝ᵥ v = (v ᵥ* (of u)⁻¹) i := dotProduct_comm ..
  refine ⟨u, fun i => ((of u)⁻¹ · i), fun v => ?_, fun i v hv => ?_⟩ <;> simp only [e]
  · exact (vecMul_eq_sum _ (of u)).symm.trans (by rw [vecMul_vecMul, nonsing_inv_mul _ unit, vecMul_one])
  have : (of u).det * (v ᵥ* (of u)⁻¹) i = (of (update u i v)).det :=
    (congrFun (det_smul_inv_vecMul_eq_cramer_transpose (of u) v unit) i).trans (cramer_transpose_apply ..)
  refine le_of_mul_le_mul_left ?_ pos
  rw [← norm_mul, this]
  by_cases hi : u i ∈ K
  · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    exact best (a := update u i v) fun j _ => by have := hu j trivial; grind
  suffices (of (update u i v)).det = 0 by simp [this, hi]
  by_contra ne
  exact hi (inK i (max (y := insert i P) ⟨_, ne, by grind⟩ (Set.subset_insert ..) (.inl rfl)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {X α : σ → Type} [∀ s, Fintype (X s)] {t : (∀ s, X s) → ℂ}
  {ℓ : ∀ s, α s → X s → ℂ} {b : ∀ s, α s → ℝ}

def tensor (v : ∀ s, X s → ℂ) (x : ∀ s, X s) : ℂ := ∏ s, v s (x s)

def polar {X α : Type} [Fintype X] (ℓ : α → X → ℂ) (b : α → ℝ) : Set (X → ℂ) := {v | ∀ a, ‖ℓ a ⬝ᵥ v‖ ≤ b a}

theorem polar_le {X α : Type} [Fintype X] {ℓ : α → X → ℂ} {b : α → ℝ} (hb : ∀ a, 0 ≤ b a) {ψ v : X → ℂ} {β r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v ∈ polar ℓ b, ‖ψ ⬝ᵥ v‖ ≤ β) (hv : ∀ a, ‖ℓ a ⬝ᵥ v‖ ≤ b a * r) : ‖ψ ⬝ᵥ v‖ ≤ β * r := by
  refine ge_of_tendsto (((continuous_const_mul β).tendsto r).mono_left (nhdsWithin_le_nhds (s := .Ioi r))) (eventually_nhdsWithin_of_forall fun s (lt : r < s) => ?_)
  have hs := hr.trans_lt lt
  have e (ψ β) : ‖ψ ⬝ᵥ (s : ℂ)⁻¹ • v‖ ≤ β ↔ ‖ψ ⬝ᵥ v‖ ≤ β * s := by simp [abs_of_pos hs, inv_mul_le_iff₀' hs]
  exact (e ..).1 (h _ fun a => (e ..).2 ((hv a).trans (mul_le_mul_of_nonneg_left lt.le (hb a))))

variable (hb : ∀ s a, 0 ≤ b s a) (h : ∀ a : ∀ s, α s, ‖tensor (fun s => ℓ s (a s)) ⬝ᵥ t‖ ≤ ∏ s, b s (a s))
include hb h

theorem tensor_le {ψ : ∀ s, X s → ℂ} {β : σ → ℝ} (le : ∀ s, ∀ v ∈ polar (ℓ s) (b s), ‖ψ s ⬝ᵥ v‖ ≤ β s) : ‖tensor ψ ⬝ᵥ t‖ ≤ ∏ s, β s := by
  classical
  suffices ∀ u : Finset σ, (∀ s ∉ u, ∃ a, ℓ s a = ψ s ∧ b s a = β s) → ‖tensor ψ ⬝ᵥ t‖ ≤ ∏ s, β s from this .univ (by simp)
  intro u
  induction u using Finset.induction generalizing ψ β with
  | empty =>
    intro H
    choose a e e' using fun s => H s (by simp)
    simpa only [e, e'] using h a
  | insert s u _ ih =>
    intro H
    obtain ⟨v, hv⟩ : ∃ v, ∀ φ, tensor (update ψ s φ) ⬝ᵥ t = φ ⬝ᵥ v := by
      refine ⟨∑ x, Pi.single (x s) ((∏ k ∈ {s}ᶜ, ψ k (x k)) * t x), fun φ => ?_⟩
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [dotProduct_single, ← mul_assoc, tensor, Fintype.prod_eq_mul_prod_compl s, update_self]
      congr 2
      exact Finset.prod_congr rfl (by simp +contextual)
    have e (c) : ∏ k, update β s c k = c * ∏ k ∈ {s}ᶜ, β k := Finset.prod_update_of_mem (Finset.mem_univ s) ..
    have := polar_le (hb s) (v := v) (r := ∏ k ∈ {s}ᶜ, β k)
      (Finset.prod_nonneg fun k _ => (norm_nonneg _).trans (le k 0 fun a => by simpa using hb k a)) (le s) fun a => ?_
    · simpa only [← hv, ← e, update_eq_self] using this
    rw [← hv, ← e]
    refine ih (fun k => ?_) fun k hk => ?_ <;> obtain rfl | ne := eq_or_ne k s
    · simp +contextual [polar]
    · simpa [ne] using le k
    · exact ⟨a, by simp⟩
    · simpa [ne] using H k (by simp [ne, hk])

theorem tensor_combo {M : σ → ℝ} (hM : ∀ s, ∀ v ∈ polar (ℓ s) (b s), ‖v‖ ≤ M s) :
    Combo (tensor '' Set.univ.pi fun s => polar (ℓ s) (b s)) (Fintype.card (∀ s, X s)) t := by
  classical
  have (s : σ) : IsCompact (polar (ℓ s) (b s)) := Metric.isCompact_of_isClosed_isBounded
    (by convert isClosed_iInter fun a => isClosed_le (f := fun v => ‖ℓ s a ⬝ᵥ v‖) (by fun_prop) (continuous_const (y := b s a)); ext; simp [polar])
    (isBounded_iff_forall_norm_le.2 ⟨_, hM s⟩)
  choose u φ e le using fun s => auerbach (this s)
  have one (s x y) : ∑ i, φ s i y * u s i x = if x = y then 1 else 0 := by simpa [Pi.single_apply] using congrFun (e s (Pi.single y 1)) x
  have : ∑ i : ∀ s, X s, (tensor (fun s => φ s (i s)) ⬝ᵥ t) • tensor (fun s => u s (i s)) = t := by
    funext x
    have (y : ∀ s, X s) := Fintype.prod_sum fun s i => φ s i (y s) * u s i (x s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul, mul_right_comm _ (t _), tensor, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← this, one, Finset.prod_ite_zero, ← funext_iff]
  rw [← this]
  refine (Combo.sum _ (r := fun _ => 1) fun i _ => ?_).mono (by simp)
  have := tensor_le hb h fun s => le s (i s)
  simp only [Set.indicator, Pi.one_apply, Finset.prod_boole] at this
  split_ifs at this with m
  · exact ((Combo.mem (Set.mem_image_of_mem tensor (by simpa using m))).smul _).mono (by simpa using this)
  · simpa only [norm_le_zero_iff.1 this, zero_smul] using Combo.zero.mono zero_le_one

end PCurvatureTheory.Hull.Use
