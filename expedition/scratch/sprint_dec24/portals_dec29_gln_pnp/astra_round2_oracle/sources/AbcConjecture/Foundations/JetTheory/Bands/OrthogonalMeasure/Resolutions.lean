module

public import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.ProductCalculus

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.OrthogonalMeasure
open HCone Hadamard Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

structure Res (X P₀ : Member a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → Member a
  Q : ℝ → Member a
  base₀ : Compat P₀ X
  base : ∀ t ∈ D, Compat (E t) X
  compatible_base : ∀ t ∈ D, Compat (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, Compat (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → MemberLe (E s) (E t)
  orth : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → ipL (E s) (E t) = ipL (E s) (E s)
  bot : ∀ t ∈ D, t < lo → ipL (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsSum P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, MemberLe ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → MemberLe (Q t) ((p * t).toNNReal • X)

namespace Res
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : Member a} {lo : ℝ} {D : Set ℝ} (R : Res X P₀ lo D)
theorem sq_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : ipL (R.E s) (R.E s) ≤ ipL (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).memberInner_le_of_le (R.compat s hs t ht) (compatible_self _)
  rwa [R.orth s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem compatible_Q {t} (ht : t ∈ D) {W} (h₀ : Compat P₀ W) (h : Compat (R.E t) W) : Compat (R.Q t) W :=
  (R.sum t ht).compat h₀ (compatible_smul_left h _)

theorem exists_right {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, Lim (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compat (R.E (u k)) W) → Compat Y W := by
  let G : ℕ → ℝ := fun k => ipL (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.sq_mono (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact memberInner_self_nonneg _⟩
  have hcau : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [dist_f_sq, R.orth _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_lim _ (fun m k => R.compat _ (hD m) _ (hD k)) hcau
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_univ (hD : Dense D) : ∃ R' : Res X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => ipL (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu huD hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE hEc using fun t => R.exists_right (hu t).antitone fun k => (huD t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (huD t k).2
  have ut : ∀ t k, t < u t k := fun t k => (huD t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have cD : ∀ t, ∀ d ∈ D, Compat (E t) (R.E d) := fun t d hd => hEc t _ fun k => R.compat _ (uD t k) d hd
  have cE : ∀ s t, Compat (E s) (E t) := fun s t => hEc s _ fun k => (cD t _ (uD s k)).symm
  have c₀ : ∀ t, Compat (E t) P₀ := fun t => hEc t _ fun k => R.compatible_base _ (uD t k)
  have cu : ∀ t m k, Compat (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → MemberLe (E t) (R.E d) := fun t d hd h =>
    le_of_lim ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (cu t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => compatible_self _) (hE t) (lim_const _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → MemberLe (R.E d) (E t) := fun t d hd h =>
    le_of_lim (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (ut t k).le)) (fun _ _ => compatible_self _)
      (fun _ k => R.compat d hd _ (uD t k)) (cu t) (lim_const _) (hE t)
  have ip₁ : ∀ t, ∀ d ∈ D, t < d → ipL (E t) (R.E d) = ipL (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).ipL _) ((hE t).tendsto_memberInner_self.congr'
      ((ev h).mono fun k hk => (R.orth _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → ipL (E t) (E t) ≤ ipL (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).tendsto_memberInner_self ((ev h).mono fun k hk => R.sq_mono (uD t k) hd hk.le)
  have hs : ∀ t, Compat P₀ (((p : ℝ≥0) - 1) • E t) := fun t => compatible_smul_right (c₀ t).symm _
  have hQ : ∀ t, Lim (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    lim_sum (fun k => R.sum _ (uD t k)) (isSum_box _) (lim_const _) (lim_smul tendsto_const_nhds (hE t))
  have cQX : ∀ t k, Compat (R.Q (u t k)) X := fun t k => R.compatible_Q (uD t k) R.base₀ (R.base _ (uD t k))
  have cQQ : ∀ t m k, Compat (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.compatible_Q (uD t m) (R.compatible_Q (uD t k) (compatible_self _) (R.compatible_base _ (uD t k))).symm
      (R.compatible_Q (uD t k) (R.compatible_base _ (uD t m)).symm (cu t k m)).symm
  let R' : Res X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      base₀ := R.base₀
      base := fun t _ => hEc t _ fun k => R.base _ (uD t k)
      compatible_base := fun t _ => c₀ t
      compat := fun s _ t _ => cE s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact MemberLe.refl _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (cE s t)
      orth := fun s _ t _ h => by
        have := (hE t).ipL (E s)
        simp only [memberInner_comm _ (E s), ip₁ s _ (uD t _) (h.trans_lt (ut t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (memberInner_self_nonneg _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (ut t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => isSum_box _
      lower := fun t _ =>
        le_of_lim (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (compatible_self X).smul _ _)
          (fun _ k => compatible_smul_left (cQX t k).symm _) (cQQ t)
          (lim_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (lim_const X)) (hQ t)
      upper := fun t _ h =>
        le_of_lim (.of_forall fun k => R.upper _ (uD t k) (h.trans (ut t k).le)) (cQQ t)
          (fun m _ => compatible_smul_right (cQX t m) _) (fun _ _ => (compatible_self X).smul _ _) (hQ t)
          (lim_smul ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (lim_const X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.sq_mono trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).tendsto_memberInner_self.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (ut t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end Res

end AbcFoundations.JetTheory.OrthogonalMeasure
