module

public import AbcConjecture.Foundations.Heights.LimitSpace.Locality
public import AbcConjecture.Foundations.Heights.ShearWords.InvariantShears

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.OrderLadder
open Regime LimData ShearWords L2

variable {R : Regime} {W : LimData R} {w : ℕ → Fin R.n → ℝ≥0}

theorem keeps_ladder (hw : ∀ i, Interlace (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : LimitPlaceIndex}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.Ladder 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    Keeps W 𝔭 s a (e 0) (e (k + 1)) (𝔭.mult ^ (k + 1)) ∧ Keeps W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.mult ^ (k + 1)) := by
  have step : ∀ k < r, Keeps W 𝔭 s a (e k) (e (k + 1)) 𝔭.mult ∧ Keeps W 𝔭 s a (e k) (e (k + 1)) (-𝔭.mult) := by
    intro k hk
    refine keeps_of_step hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.commutator h₁ h₂ h₃ p' q q', p'.commutator h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩

def endWt {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def rung {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def midWt {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def outWt {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => endWt w r (α, p.2)) 0

private def sizes (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem sizes_mem {𝔭 : LimitPlaceIndex} {𝔖 r z} (hl : W.Ladder 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sizes z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem keeps_copy (hw : ∀ i, Interlace (w (i + 1)) (w i)) {𝔭 : LimitPlaceIndex} {𝔖 r z} (hr : 0 < r)
    (hl : W.Ladder 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    Keeps W 𝔭 (sizes z r m) (outWt w r m + midWt w r l) (.inl 0) (.inl 1) (𝔭.mult ^ r) := by
  have h := keeps_ladder hw (a := outWt w r m + midWt w r l) hl (sizes_mem hl m) (rung r l) ?_ ?_ ?_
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

private theorem ip_midWeight {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntVariableSeq} (h : Fam R Z) (l l' : Fin m) :
    ip (W.K Z (midWt w r l)) (W.K Z (midWt w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.inner_cone_cone h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hne => by simp [midWt, hne]) (by simp)]
  split_ifs with hl <;> simp [midWt, hl]

private theorem K_outWt {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntVariableSeq} (h : Fam R Z) :
    W.K Z (outWt w r m) = W.K (Z ∘ .inl) (endWt w r) :=
  W.K_sub Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [outWt])

theorem ν_endWt (hw : ∀ i, Interlace (w (i + 1)) (w i)) {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {𝔖} (hc : W.SClean 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.Ladder 𝔭 𝔖 r z) {Z Y : IntVariableSeq} (h : R.Config ![Z, Y] ![z 0, z r]) :
    R.Config ![Z + (𝔭.mult ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (endWt w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.mult ^ r) • Y, Y] (endWt w r)) := by
  have copies : ∀ m : ℕ, ∃ V : Fin m × Fin r → IntVariableSeq, R.Config (Sum.elim ![Z, Y] V) (sizes z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := fresh_config h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have outer : ∀ {m : ℕ} (V : Fin m × Fin r → IntVariableSeq),
      shear (.inl 0) (.inl 1) (𝔭.mult ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.mult ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := copies 1
    exact outer V ▸ (keeps_copy hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.cancel_K h𝔭 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := copies (m + 1)
  have hV' := (keeps_copy hw hr hl 0 _ hV).1
  have hF := Fam.of_config hV
  have hF' := Fam.of_config hV'
  refine ⟨_, inferInstance, _, _, outWt w r (m + 1), outWt w r (m + 1), fun l => midWt w r l.succ,
    fun l => midWt w r l.succ, hF, hF', hc _ _ hV (sizes_mem hl _), hc _ _ hV' (sizes_mem hl _),
    K_outWt hF, by rw [K_outWt hF', outer], fun l => W.K_congr hF hF' _ ?_, fun l => ?_, fun l l' hne => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [shear]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [BoxCone.nrm_sq, ip_midWeight hF, ite_eq_left rfl]
  · exact (ip_midWeight hF _ _).trans (ite_eq_right fun e => hne (Fin.succ_injective _ e))
  · rw [(keeps_copy hw hr hl l.succ _ hV).2, dist_self]

theorem nInd_unit {Z Y : IntVariableSeq} (hZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i)))) :
    R.NearlyIndependent Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, Y i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (hZ i)).prodMk (loc_measurable (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (loc_measurable (hY i))] at this

theorem config_pair_swap {X Y : IntVariableSeq} {x y} (hX : R.HasSize X x) (hY : R.HasSize Y y)
    (h : R.NearlyIndependent Y fun _ : Unit => X) : R.Config ![X, Y] ![x, y] := by
  have := (Config.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end AbcFoundations.Heights.OrderLadder
