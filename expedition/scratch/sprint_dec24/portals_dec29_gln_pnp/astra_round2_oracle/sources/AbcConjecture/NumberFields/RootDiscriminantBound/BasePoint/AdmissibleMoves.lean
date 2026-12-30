import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar Off mvF)
open AbcNumberFields.E.Scale (app Sep)
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem exponent_mul_log_bounds (hN : K.Nums) (hS : Shape K dep τ) (hR : RungLaws K dep τ)
    {R : Ref K dep τ} {q : Nat.Primes} {m : ℕ} (hg : Good R q m) (l : ι) :
    τ l * K.J ≤ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * rr K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.rungBounds l
  have hcast : ((m * rr K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (rr K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have hzX := hN.zs.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.mul_pow_le (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.pow_mul_L
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.pow_mul_div K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.mul_div_le hN.J_pos.le (i := 13) (j := 47) (by norm_num)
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
    nlinarith [mul_le_mul_of_nonneg_left hxL hrr0,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0,
      mul_le_mul_of_nonneg_right hp hL0]

omit [DecidableEq ι] in
private theorem top_coords_ne_X_coords (hR : RungLaws K dep τ) :
    Sep (fun β : Blk dep => base K dep τ (β, false)) fun β => (Sum.inr (β, true) : VariableIndex K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.base_inj h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.base_inj
    (show base K dep τ (β, false) = base K dep τ (β', true) from h))).2

private theorem abs_mul_exp_le (hN : K.Nums) (hR : RungLaws K dep τ) {R : Ref K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : Good R q m) {z : ι → K.C → ℤ}
    (hz : IsAdmissibleNumerator K q (fun l => m * rr K τ l) 2 z) (β : Blk dep) (I : K.C) :
    |(z (G.Blk.l β) I : ℝ)| * Real.exp (sz K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.zX) ≤
      Real.exp (sz K dep (base K dep τ (β, false))) := by
  have hX : sz K dep (Sum.inr (β, true)) = K.zX := rfl
  have hW : sz K dep (base K dep τ (β, false)) = K.zW + (rr K τ (G.Blk.l β) : ℕ) * K.L :=
    hR.size_rung β _ (hR.rungBounds _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have hzX := hN.zs.1
  have hzs := hN.zs.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (rr K τ (G.Blk.l β) : ℕ) := Nat.cast_nonneg _
  have hpow : ((q : ℕ) : ℝ) ^ (m * rr K τ (G.Blk.l β)) ≤
      Real.exp ((rr K τ (G.Blk.l β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rr K τ (G.Blk.l β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (rr K τ (G.Blk.l β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.Blk.l β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * rr K τ (G.Blk.l β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.Blk.l β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.zX := by linarith [Real.add_one_le_exp K.zX]
  calc |(z (G.Blk.l β) I : ℝ)| * Real.exp (K.zX + 2 * K.x * K.r + K.zX)
      ≤ Real.exp K.zX * (Real.exp ((rr K τ (G.Blk.l β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.zX + 2 * K.x * K.r + K.zX) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.zX + (rr K τ (G.Blk.l β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.zX + 2 * K.x * K.r + K.zX)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.zW + (rr K τ (G.Blk.l β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem off_one_shear_zero (hN : K.Nums) (Z : VariableIndex K dep × K.C → IVar) :
    Off (mvF 1 Z) (app (shT K dep τ 0) Z) K.π := by
  have e1 : mvF 1 Z = Z := rfl
  have e2 : app (shT K dep τ 0) Z = Z := by
    funext x ω
    simp [app, shT, shV]
  rw [e1, e2]
  simp [Off, AbcFoundations.JetTheory.pr, hN.prob.1.le]

private theorem off_frame (hSh : ShearLaws K dep τ) {R : Ref K dep τ} {g : GG}
    {z : ι → K.C → ℤ} {p : ℝ} (h : Off (mvF g R.Z) (app (shT K dep τ z) R.Z) p) :
    Off (mvF g R.F) (app (frV K dep z) R.F) p := by
  have hmap := AbcNumberFields.E.varTop.2.2.2.2.1 _ _ _ h
    (fun (α : BlockVariableName dep × K.C) v => v (Prod.map (base K dep τ) id α))
  have e : app (frV K dep z) R.F =
      fun α ω => app (shT K dep τ z) R.Z (Prod.map (base K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (hSh.shT_base z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmap

theorem anchorMovesOf : AnchorMovesOf := by
  intro hRF hSF hBM A n ι _ _ K dep τ hN hS R q m hg
  have hR := hRF K dep τ hN hS
  have hSh := hSF K dep τ hN hS
  refine ⟨fun l => exponent_mul_log_bounds hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : GG, IsAdmissibleNumerator K q (fun l => m * rr K τ l) 2 z →
      Off (mvF g R.Z) (app (shT K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : IsAdmissibleNumerator K q (fun l => m * rr K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hBM K hN).2 R.Z (sz K dep) R.conf hR.card.1).2.2
        (fun β : Blk dep => base K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.Blk.l β)) (top_coords_ne_X_coords hR) (abs_mul_exp_le hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold Off at hg' ⊢
      exact hg'.trans (by linarith [hN.prob.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : Off (mvF (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (app (shT K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact off_one_shear_zero hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, off_frame hSh key⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
