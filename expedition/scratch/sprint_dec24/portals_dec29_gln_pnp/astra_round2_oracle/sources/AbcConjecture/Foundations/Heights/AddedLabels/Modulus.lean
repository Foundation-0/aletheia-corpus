module

public import AbcConjecture.Foundations.Heights.AddedLabels.SmallRanges
public import AbcConjecture.Foundations.Heights.Transfer.ResidueBound
public import AbcConjecture.Foundations.Heights.Transfer.FlatCones

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

theorem exists_odd (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem exists_fresh_name_pair (q : ℕ) (I : Finset Name) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (nm2 q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace Regime
variable {R : Regime}
theorem log_q_le {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_J.eventually_ge_atTop 4] with i h J4
  have J1 : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_pow_le_pow J4 J1 (by norm_num : 10 < 11), one_le_pow₀ (n := 10) J1]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [mul_pow_le_pow J4 J1 (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) J1]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg J1)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem Hat.exists_finite_dependence_set {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntVariableSeq} {E} (h : R.Hat Z E) :
    ∃ I : ℕ → Finset Name, ∀ᶠ p in R.mostP, DependsOn (fun ω α => E p α ω) (I p.1 : Set Name) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.win i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.most_mem_window] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → IntVariableSeq} {z : Fin 2 → ℕ → ℝ}
theorem Config.size_add (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.HasSize (Z 0 + Z 1) (z 0) := by
  have below : R.Below (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZ.hasSize 1).below
    filter_upwards [hz, tendsto_J.eventually_ge_atTop 1] with i hz J1
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg J1])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (UniformNameMeasure.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top UniformNameMeasure _)
  exact (config_update_add_small hZ 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.hasSize 0

def forms (Z : Fin 2 → IntVariableSeq) : Fin 3 → IntVariableSeq := ![Z 0, Z 0 + Z 1, Z 1]
theorem Config.size_forms (hZ : R.Config Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.HasSize (forms Z v) y := by
  fin_cases v
  exacts [⟨_, hZ.hasSize 0⟩, ⟨_, hZ.size_add hz⟩, ⟨_, hZ.hasSize 1⟩]
theorem Hat.forms {E} (h : R.Hat Z E) (v : Fin 3) :
    R.Hat (fun _ : Unit => forms Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.shear (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (exp_const 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, Regime.forms]
  · exact h.comp (e 1)
end Regime

namespace Setup
variable {R : Regime} (S : Setup R) {Z : Fin 2 → IntVariableSeq} {z : Fin 2 → ℕ → ℝ}
def zc (Z : Fin 2 → IntVariableSeq) (v : Fin 3) : S.X := S.K (fun _ : Unit => Regime.forms Z v) fun p => top R.n 1 p.2
theorem near_reduction_zetaLabels (hZ : R.Config Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.Hat Z E) (v : Fin 3) :
    S.Near (fun p => S.A.reduceFiltration p.2 (S.rep (S.zc Z v) p.1)) fun p => zl (S.ζ p) (E p) v :=
  (red_rep (S.rep_rep _)).near (S.K_red (fun _ => hZ.size_forms hz v) (hE.forms v) _)
end Setup

end AbcFoundations.Heights
