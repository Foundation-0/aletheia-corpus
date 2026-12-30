import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem Good.mul_topLevel_log_bounds (hN : K.Nums) (hS : Shape K dep τ) (hR : RungLaws K dep τ) {R : Ref K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Good R q m) (l : ι) :
    τ l * K.J ≤ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ∧ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.effectiveRungBounds l
  have hcast : ((m * rr K τ l : ℕ) : ℝ) * Real.log (q : ℕ) = (rr K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have hzX := hN.zs.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.mul_pow_le (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.pow_mul_L
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 := hN.pow_mul_div K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L := hN.mul_div_le hN.J_pos.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.J_pos.le (hN.pow_pos' 60).le
  have hL0 : 0 ≤ K.L := hN.L_pos.le
  have ht0 : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1 : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hrr0 : (0 : ℝ) ≤ rr K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (rr K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hb0 : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have hLa : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hrr0, mul_le_mul_of_nonneg_right h3 hLa,
      mul_le_of_le_one_left hb0 ht1]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hrr0, mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0,
      mul_le_mul_of_nonneg_right hp hL0]

theorem sep_top_level_coordinates (hR : RungLaws K dep τ) :
    Sep (fun β : Blk dep => base K dep τ (β, false)) fun β => (Sum.inr (β, true) : EffectiveVariableIndex K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.base_inj h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.base_inj (show base K dep τ (β, false) = base K dep τ (β', true) from h))).2

theorem Good.abs_mul_exp_le (hN : K.Nums) (hR : RungLaws K dep τ) {R : Ref K dep τ} {q : Nat.Primes} {m : ℕ}
    (hg : Good R q m) {z : ι → ℤ} (hz : AdmissibleNumerators₂ K q (fun l => m * rr K τ l) z) (β : Blk dep) :
    |(z (G.Blk.l β) : ℝ)| * Real.exp (sz K dep (Sum.inr (β, true)) + K.zX) ≤
      Real.exp (sz K dep (base K dep τ (β, false))) := by
  have hX : sz K dep (Sum.inr (β, true)) = K.zX := rfl
  have hW : sz K dep (base K dep τ (β, false)) = K.zW + (rr K τ (G.Blk.l β) : ℕ) * K.L :=
    hR.size_rung β _ (hR.effectiveRungBounds _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have hzX := hN.zs.1
  have hzs := hN.zs.2.2.2.1
  have hhi := hg.hi
  have hr1 : (1 : ℝ) ≤ (rr K τ (G.Blk.l β) : ℕ) := by exact_mod_cast (hR.effectiveRungBounds _).1
  have hpow : ((q : ℕ) : ℝ) ^ (m * rr K τ (G.Blk.l β)) ≤ Real.exp ((rr K τ (G.Blk.l β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rr K τ (G.Blk.l β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤ (rr K τ (G.Blk.l β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  calc |(z (G.Blk.l β) : ℝ)| * Real.exp (K.zX + K.zX)
      ≤ Real.exp ((rr K τ (G.Blk.l β) : ℕ) * K.L) * Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.zX + K.zX) :=
        mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = Real.exp ((rr K τ (G.Blk.l β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 + (K.zX + K.zX)) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (K.zW + (rr K τ (G.Blk.l β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

theorem off_one_topShear_zero (hN : K.Nums) (Z : EffectiveVariableIndex K dep → IVar) : Off (mvF 1 Z) (app (shT K dep τ 0) Z) K.π := by
  have e1 : mvF 1 Z = Z := rfl
  have e2 : app (shT K dep τ 0) Z = Z := by
    funext x ω
    simp [app, shT, shA]
  rw [e1, e2]
  simp [Off, AbcFoundations.JetTheory.pr, hN.prob.1.le]

theorem anchorMovesOf : AnchorMovesOf := by
  intro kits hRF hSF hSM A d n ι _ _ K dep τ hN hS R q m hg
  have hR := hRF K dep τ hN hS
  have hSh := hSF K dep τ hN hS
  refine ⟨fun l => hg.mul_topLevel_log_bounds hN hS hR l, ?_⟩
  have hex : ∀ z : ι → ℤ, ∃ g : GG, AdmissibleNumerators₂ K q (fun l => m * rr K τ l) z →
      Off (mvF g R.Z) (app (shT K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : AdmissibleNumerators₂ K q (fun l => m * rr K τ l) z
    · obtain ⟨g, hg'⟩ := hSM K hN (fun β : Blk dep => base K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.Blk.l β)) R.Z (sz K dep) (sep_top_level_coordinates hR) hS.card R.conf (hg.abs_mul_exp_le hN hR hz)
      refine ⟨g, fun _ => ?_⟩
      unfold Off at hg' ⊢
      exact hg'.trans (by linarith [hN.prob.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), if_pos rfl, fun z hz => ?_⟩
  have key : Off (mvF (if z = 0 then 1 else Classical.choose (hex z)) R.Z) (app (shT K dep τ z) R.Z) K.π := by
    by_cases h0 : z = 0
    · subst h0
      rw [if_pos rfl]
      exact off_one_topShear_zero hN R.Z
    · rw [if_neg h0]
      exact Classical.choose_spec (hex z) hz
  refine ⟨key, ?_⟩
  have hmap := kits.var.2.2.2.2.1 _ _ _ key (fun α v => v (base K dep τ α))
  have e : (fun (α : BlockVariableName dep) (ω : NameSampleSpace) => app (shT K dep τ z) R.Z (base K dep τ α) ω) = G.fr dep z R.F := by
    funext α ω
    have h := congrFun (hSh.shT_base z fun x => R.Z x ω) α
    simp only [Function.comp_apply] at h
    rw [show app (shT K dep τ z) R.Z (base K dep τ α) ω = shT K dep τ z (fun x => R.Z x ω) (base K dep τ α) from rfl, h]
    rcases α with ⟨β, _ | _⟩ <;> rfl
  rw [← e]
  exact hmap

end AbcNumberFields.E.Scale
