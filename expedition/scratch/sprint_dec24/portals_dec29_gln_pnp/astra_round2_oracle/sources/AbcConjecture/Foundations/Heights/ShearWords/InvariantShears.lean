module

public import AbcConjecture.Foundations.Heights.LimitSpace.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.ShearWords
open Regime Function

variable {R : Regime} {σ : Type}

theorem mult_nonneg (𝔭 : LimitPlaceIndex) (i : ℕ) : 0 ≤ 𝔭.mult i := by
  cases 𝔭 <;> simp [LimitPlaceIndex.mult]

theorem below_smul {Y : IntVariableSeq} {N N' : ℕ → ℝ} (h : R.Below Y N) (u : IntegerSeq)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  refine IsNegligible₂.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, integerSeq_smul_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def shear [DecidableEq σ] (α γ : σ) (u : IntegerSeq) (Z : σ → IntVariableSeq) : σ → IntVariableSeq := update Z α (Z α + u • Z γ)

section Shear
variable [DecidableEq σ] {α β γ : σ}

theorem shear_shear_neg (hne : α ≠ γ) (u : IntegerSeq) (Z : σ → IntVariableSeq) : shear α γ u (shear α γ (-u) Z) = Z := by
  simp [shear, hne.symm]

theorem shear_commutator (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) (u v : IntegerSeq) (Z : σ → IntVariableSeq) :
    shear α β (-u) (shear β γ (-v) (shear α β u (shear β γ v Z))) = shear α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, shear, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne hβγ.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, shear, update_self, update_of_ne hαβ.symm, update_of_ne hβγ.symm, update_of_ne hαγ.symm]
      module
    · simp only [shear, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem config_shear {Z : σ → IntVariableSeq} {s} (h : R.Config Z s) (hne : α ≠ γ) {u : IntegerSeq}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.Config (shear α γ u Z) s := by
  refine (config_update_add_small h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ hne.symm)) ⟨1, ?_⟩).1
  refine below_smul (h.hasSize γ).below u ?_
  filter_upwards [hu, ShearDivision.eventually_J_pos] with i hi hJ
  rw [le_div_iff₀ hJ]
  linarith

variable (W : LimData R) (𝔭 : LimitPlaceIndex) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def Keeps (α γ : σ) (u : IntegerSeq) : Prop := ∀ Z : σ → IntVariableSeq, R.Config Z s →
  R.Config (shear α γ u Z) s ∧ W.ν 𝔭 (W.K (shear α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem Keeps.commutator (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) {u v : IntegerSeq} (hu : Keeps W 𝔭 s a α β u)
    (hu' : Keeps W 𝔭 s a α β (-u)) (hv : Keeps W 𝔭 s a β γ v) (hv' : Keeps W 𝔭 s a β γ (-v)) :
    Keeps W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := hv Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← shear_commutator hαβ hβγ hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem keeps_of_step {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (hne : α ≠ γ) (hE : W.Step 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.mult i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : Interlace (fun j => a (α, j)) fun j => a (γ, j)) :
    Keeps W 𝔭 s a α γ 𝔭.mult ∧ Keeps W 𝔭 s a α γ (-𝔭.mult) := by
  have habs : ∀ i, |(𝔭.mult i : ℝ)| = 𝔭.mult i := fun i => abs_of_nonneg (by exact_mod_cast mult_nonneg 𝔭 i)
  have step : ∀ Z, R.Config Z s → W.ν 𝔭 (W.K (shear α γ 𝔭.mult Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a hne h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨config_shear h hne (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.Config (shear α γ (-𝔭.mult) Z) s :=
    config_shear h hne (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', shear_shear_neg hne]⟩

theorem keeps_ladder {𝔖 r z} (hl : W.Ladder 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    Keeps W 𝔭 s a (e 0) (e (k + 1)) (𝔭.mult ^ (k + 1)) ∧ Keeps W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.mult ^ (k + 1)) := by
  have step : ∀ k < r, Keeps W 𝔭 s a (e k) (e (k + 1)) 𝔭.mult ∧ Keeps W 𝔭 s a (e k) (e (k + 1)) (-𝔭.mult) := by
    intro k hk
    refine keeps_of_step hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact interlace_wt _ _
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
end Shear

theorem pow_mul_exp_le {W : LimData R} {𝔭 : LimitPlaceIndex} {𝔖 r z} (hl : W.Ladder 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.mult i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendsto_J.eventually_ge_atTop 1] with i h₁ h₂ hJ
    have h0 : (0 : ℝ) ≤ 𝔭.mult i := by exact_mod_cast mult_nonneg 𝔭 i
    have h₃ : 𝔭.mult i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hJ
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end AbcFoundations.Heights.ShearWords
