module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones
public import AbcConjecture.Foundations.Heights.LimitSpace.CrossDefect
import AbcConjecture.Foundations.Heights.ShearWords.InvariantShears

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimData
open Regime ShearWords L2
variable {R : Regime} (W : LimData R)

private theorem exists_chart {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} (h : Fam R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : FlatChart W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.K_flat Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.exists_span fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem cancel_K {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → IntVariableSeq) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), Fam R Z ∧ Fam R Z' ∧ W.Clean 𝔭 (Set.range (W.K Z)) ∧
      W.Clean 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, nrm (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => ip (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.cancel_orth h𝔭 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hZ, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.exists_chart hZ a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.exists_chart hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.K_add hZ, W.K_add hZ', ← hb] at this

private def endWt (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_endWt {X Y : IntVariableSeq} {x y} (h : R.Config ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (endWt R.n r)) (W.ζ r X) ≤ R.n * √W.z2 := by
  have hF := Fam.of_config h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.K_single hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.κ_pos.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.dist_K_sq hF, mul_pow, Real.sq_sqrt (by unfold z2; positivity)]
  simp only [endWt, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => sum_wt_sub_top R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, z2]
  linarith

private def rung {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def midWt (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def outWt (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => endWt n r (α, p.2)) 0

private def sizes (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sizes_mem {𝔭 : LimitPlaceIndex} {𝔖 r z} (hl : W.Ladder 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sizes z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem keeps_copy {𝔭 : LimitPlaceIndex} {𝔖 r z} (hr : 0 < r) (hl : W.Ladder 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    Keeps W 𝔭 (sizes z r m) (outWt R.n r m + midWt R.n r l) (.inl 0) (.inl 1) (𝔭.mult ^ r) := by
  have h := keeps_ladder (a := outWt R.n r m + midWt R.n r l) hl (W.sizes_mem hl m) (rung r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [rung, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold rung
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold rung
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold rung
    split_ifs with h₀ h₁
    · simp [outWt, midWt, endWt, h₀]
    · simp [outWt, midWt]
    · simp [outWt, midWt, endWt, show k = r by omega]

private theorem inner_middleWeight {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntVariableSeq} (h : Fam R Z) (l l' : Fin m) :
    ip (W.K Z (midWt R.n r l)) (W.K Z (midWt R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner_cone_cone h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hne => by simp [midWt, hne]) (by simp)]
  split_ifs with hl <;> simp [midWt, hl]

private theorem K_outWt {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntVariableSeq} (h : Fam R Z) :
    W.K Z (outWt R.n r m) = W.K (Z ∘ .inl) (endWt R.n r) :=
  W.K_sub Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [outWt])

private theorem ν_endWt {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.Ladder 𝔭 𝔖 r z) {Z Y : IntVariableSeq} (h : R.Config ![Z, Y] ![z 0, z r]) :
    R.Config ![Z + (𝔭.mult ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (endWt R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.mult ^ r) • Y, Y] (endWt R.n r)) := by
  have copies : ∀ m : ℕ, ∃ V : Fin m × Fin r → IntVariableSeq, R.Config (Sum.elim ![Z, Y] V) (sizes z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := fresh_config h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have outer : ∀ {m : ℕ} (V : Fin m × Fin r → IntVariableSeq),
      shear (.inl 0) (.inl 1) (𝔭.mult ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.mult ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := copies 1
    exact outer V ▸ (W.keeps_copy hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.cancel_K h𝔭 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := copies (m + 1)
  have hV' := (W.keeps_copy hr hl 0 _ hV).1
  have hF := Fam.of_config hV
  have hF' := Fam.of_config hV'
  refine ⟨_, inferInstance, _, _, outWt R.n r (m + 1), outWt R.n r (m + 1), fun l => midWt R.n r l.succ,
    fun l => midWt R.n r l.succ, hF, hF', hc _ _ hV (W.sizes_mem hl _), hc _ _ hV' (W.sizes_mem hl _),
    W.K_outWt hF, by rw [W.K_outWt hF', outer], fun l => W.K_congr hF hF' _ ?_, fun l => ?_, fun l l' hne => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [shear]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [BoxCone.nrm_sq, W.inner_middleWeight hF, ite_eq_left rfl]
  · exact (W.inner_middleWeight hF _ _).trans (ite_eq_right fun e => hne (Fin.succ_injective _ e))
  · rw [(W.keeps_copy hr hl l.succ _ hV).2, dist_self]

theorem dist_nu_zeta_add_le_of_config {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.Ladder 𝔭 𝔖 r z)
    {Z Y : IntVariableSeq} (h : R.Config ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.mult ^ r) • Y))) ≤ 2 * R.n * √W.z2 := by
  obtain ⟨h', e⟩ := W.ν_endWt h𝔭 hc hr hl h
  have d := (W.ν_lip 𝔭 _ _ h𝔭).trans (W.dist_endWt h r)
  have d' := (W.ν_lip 𝔭 _ _ h𝔭).trans (W.dist_endWt h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.mult ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (endWt R.n r)))]

private theorem nInd_unit {Z Y : IntVariableSeq} (hZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i)))) :
    R.NearlyIndependent Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (hZ i)).prodMk (loc_measurable (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (loc_measurable (hY i))] at this

private theorem config_pair_swap {X Y : IntVariableSeq} {x y} (hX : R.HasSize X x) (hY : R.HasSize Y y)
    (h : R.NearlyIndependent Y fun _ : Unit => X) : R.Config ![X, Y] ![x, y] := by
  have := (Config.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem locality {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z} (hl : W.Ladder 𝔭 𝔖 r z) {Z Y : IntVariableSeq}
    (hZ : R.HasSize Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i))))
    (hb : R.Below Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.mult ^ r) • Y))) ≤ 4 * R.n * √W.z2 := by
  have small : R.Below ((𝔭.mult ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine below_smul hb _ ?_
    filter_upwards [pow_mul_exp_le hl r le_rfl, ShearDivision.eventually_J_pos] with i h hJ
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (mult_nonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJ.le
  have hZ' : R.HasSize (Z + (𝔭.mult ^ r) • Y) (z 0) :=
    (hasSize_nearlyIndependent_add_small hZ (fun _ => hY) (nInd_unit (hZ.1 ()) hY hi) (fun i y => (𝔭.mult ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.ζ_smul hZ, W.ζ_smul hZ', Nat.cast_zero, BoxCone.zero_smul', BoxCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZ.1 (), hY]
  obtain ⟨T, hT, hind⟩ := fresh l (hl.1 r le_rfl).2
  have hTi := nInd_of_indepFun (R := R) (hT.1 ()) l hind
  obtain ⟨hT', hTi'⟩ := hasSize_nearlyIndependent_add_small hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.Config ![Z, T + Y] ![z 0, z r] :=
    config_pair_swap hZ hT' (hTi'.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.Config ![Z + (𝔭.mult ^ r) • Y, T] ![z 0, z r] :=
    config_pair_swap hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.mult ^ r) i * x 1)
  have d₁ := W.dist_nu_zeta_add_le_of_config h𝔭 hc hr hl c₁
  have d₂ := W.dist_nu_zeta_add_le_of_config h𝔭 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.mult ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.mult ^ r) • Y + (𝔭.mult ^ r) • T)))]
end LimData

end AbcFoundations.Heights
