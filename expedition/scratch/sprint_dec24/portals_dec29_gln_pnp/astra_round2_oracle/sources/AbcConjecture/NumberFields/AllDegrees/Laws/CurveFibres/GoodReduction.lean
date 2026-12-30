import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReductionStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace CurveReduction

variable {A : Host} {k : ℕ}

open Classical in
def excess (E : A.B.IntegerNodeData₂ k) (π : A.FieldPair) : ℝ :=
  if h : ∃ E' : HarderNarasimhan.Data (A.A₀.res π.1).M k, E.IsRed π E' then
    ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (h.choose.Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1)))
  else 0

def torsion (E : A.B.IntegerNodeData₂ k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.tauAtE P (SectionHeight.gate (SectionHeight.co E.gz E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).oplus (SectionHeight.lam E.z E.R))).toReal

def torsionSum (E : A.B.IntegerNodeData₂ k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.RR), torsion E P j

theorem word_gam (E : A.B.IntegerNodeData₂ k) (e : ℕ) : A.B.toLeveledPartitionPartyModel.Word (E.Gam e) :=
  (E.word_hFam (fun v => (E.fin v).2) e e).2

theorem excess_eq (E : A.B.IntegerNodeData₂ k) {π : A.FieldPair} (h : ∃ E' : HarderNarasimhan.Data (A.A₀.res π.1).M k, E.IsRed π E') :
    excess E π = ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (h.choose.Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1))) := by
  rw [excess, dif_pos h]

theorem excess_nonneg (length : CurveA.RedGamLength) (E : A.B.IntegerNodeData₂ k) (π : A.FieldPair) : 0 ≤ excess E π := by
  by_cases h : ∃ E' : HarderNarasimhan.Data (A.A₀.res π.1).M k, E.IsRed π E'
  · rw [excess_eq E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [excess, dif_neg h]

theorem torsionSum_nonneg (E : A.B.IntegerNodeData₂ k) (P : Nat.Primes) : 0 ≤ torsionSum E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sum_excess_le (length : CurveA.RedGamLength) (E : A.B.IntegerNodeData₂ k) (P : Nat.Primes)
    (s : Finset (A.O →+* Witt P)) : ∑ τ ∈ s, excess E ⟨P, τ⟩ ≤ A.dim * torsionSum E P := by
  classical
  set t := s.filter fun τ => ∃ E' : HarderNarasimhan.Data (A.A₀.res P).M k, E.IsRed ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, excess E ⟨P, τ⟩ = ∑ τ ∈ t, excess E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hne => ?_).symm
    by_contra h
    exact hne (by rw [excess, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, hτ₀⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (torsionSum_nonneg E P)
  have h₀ := (Finset.mem_filter.1 hτ₀).2
  let E' : (A.O →+* Witt P) → HarderNarasimhan.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : HarderNarasimhan.Data (A.A₀.res P).M k, E.IsRed ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.IsRed ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have each : ∀ τ ∈ t, excess E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg ((E' τ).Gam (j + 1)) - FiniteLengthSystem.lg (E.Gam (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [excess_eq E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl each, Finset.sum_comm, torsionSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem logSum_torsion (gam : CurveA.GamLower) (E : A.B.IntegerNodeData₂ k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, torsionSum E P * Real.log (P : ℕ) ≤
      2 * E.RR * (∑ v, A.D (E.z v) + 90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) := by
  rcases Nat.eq_zero_or_pos E.RR with h0 | hpos
  · simp [torsionSum, h0]
  have each : ∀ j ∈ Finset.range (2 * E.RR), ∑ P ∈ t, Real.log (P : ℕ) * torsion E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.RR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (word_gam E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold torsion
    linarith
  calc ∑ P ∈ t, torsionSum E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.RR), ∑ P ∈ t, Real.log (P : ℕ) * torsion E P j := by
        simp only [torsionSum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.RR), (∑ v, A.D (E.z v) + 90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) :=
        Finset.sum_le_sum each
    _ = 2 * E.RR * (∑ v, A.D (E.z v) + 90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem curve_totalRange_eq_mul {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) : C.E.RR = k * R := by
  simp [Data.RR, C.range]

theorem off_res {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (π : A.FieldPair)
    (E' : HarderNarasimhan.Data (A.A₀.res π.1).M k) (hE : C.E.IsRed π E') (s : A.O)
    (unit : ∀ v, IsUnit (π.2 s - (N v : Witt π.1))) : E'.Off (Pair.res π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.lin, hE.1 v, C.gz v, FiberClasses.node, Pair.res, sub_eq_add_neg] using hu

end CurveReduction

open CurveReduction in
theorem curveReduction (data : CurveA.RedDataExists) (length : CurveA.RedGamLength) (fiber : CurveA.RedFiberDist)
    (strong : CurveA.StrongFiberEq) (gam : CurveA.GamLower) : CurveReduction := by
  intro A k R H N z C
  have rr : (C.E.RR : ℝ) = k * R := by exact_mod_cast curve_totalRange_eq_mul C
  refine ⟨excess C.E, torsionSum C.E, ⟨excess_nonneg length C.E, sum_excess_le length C.E⟩,
    ⟨torsionSum_nonneg C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logSum_torsion gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.H_eq, rr, curveMargin]
    have kr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := off_res C P hex.choose hex.choose_spec s unit
    rw [strong A C P hex.choose s hex.choose_spec inj off, excess_eq C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end AbcNumberFields.DegreeFree.Laws
