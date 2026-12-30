import PCurvature.AbelianIntegrals.Logarithm
import Mathlib.RingTheory.LaurentSeries

noncomputable section
namespace PCurvatureTheory.Abel
open MvPowerSeries Set
open scoped LaurentSeries Polynomial
variable {σ K : Type} [Field K] {f g : MvPowerSeries σ K⸨X⸩} {s t u : Set ℤ}

instance instCharZeroLaurentSeries [CharZero K] : CharZero K⸨X⸩ := (HahnSeries.C (Γ := ℤ) (R := K)).charZero_iff HahnSeries.C_injective |>.1 ‹_›

def up : MvPowerSeries σ K →+* MvPowerSeries σ K⸨X⸩ := map HahnSeries.C

def co (k : ℤ) : MvPowerSeries σ K⸨X⸩ →+ MvPowerSeries σ K where
  toFun f α := (coeff α f).coeff k
  map_zero' := rfl
  map_add' _ _ := rfl

def xp (j : ℤ) : MvPowerSeries σ K⸨X⸩ := C (HahnSeries.single j 1)

theorem coeff_co (k α) : coeff α (co k f) = (coeff α f).coeff k := rfl

theorem constantCoeff_co (k) : constantCoeff (co k f) = (constantCoeff f).coeff k := rfl

theorem coeff_up (r : MvPowerSeries σ K) (α) : coeff α (up r) = HahnSeries.single 0 (coeff α r) := rfl

theorem constantCoeff_up (r : MvPowerSeries σ K) : constantCoeff (up r) = HahnSeries.single 0 (constantCoeff r) := rfl

theorem co_ext (h : ∀ k, co k f = co k g) : f = g := by
  ext α k
  rw [← coeff_co, h, coeff_co]

theorem co_up_mul (k) (r : MvPowerSeries σ K) : co k (up r * f) = r * co k f := by
  classical
  ext α
  simp [coeff_co, coeff_mul, coeff_up]

theorem co_C (k) (h : K⸨X⸩) : co (σ := σ) k (C h) = C (h.coeff k) := by
  classical
  ext α
  simp only [coeff_co, coeff_C]; split_ifs <;> simp

theorem coeff_xPow (k j) : co (σ := σ) (K := K) k (xp j) = if k = j then 1 else 0 := by
  rw [xp, co_C, HahnSeries.coeff_single]; split_ifs <;> simp

theorem co_one (k) : co (σ := σ) (K := K) k 1 = if k = 0 then 1 else 0 := by simpa [xp] using coeff_xPow (σ := σ) (K := K) k 0

def Supp (s : Set ℤ) (f : MvPowerSeries σ K⸨X⸩) : Prop := ∀ k ∉ s, co k f = 0

theorem Supp.mono (h : Supp s f) (hs : ∀ k ∈ s, k ∈ t := by grind) : Supp t f := fun k hk => h k (mt (hs k) hk)

theorem Supp.add (hf : Supp s f) (hg : Supp s g) : Supp s (f + g) := fun k hk => by simp [hf k hk, hg k hk]

theorem Supp.neg (hf : Supp s f) : Supp s (-f) := fun k hk => by simp [hf k hk]

theorem Supp.sub (hf : Supp s f) (hg : Supp s g) : Supp s (f - g) := fun k hk => by simp [hf k hk, hg k hk]

theorem supp_one (h : 0 ∈ s := by grind) : Supp s (1 : MvPowerSeries σ K⸨X⸩) := fun k hk => by rw [co_one, ite_eq_right]; rintro rfl; exact hk h

theorem supp_sum {ι} [Fintype ι] (c : ι → MvPowerSeries σ K) {b : ι → K⸨X⸩} (h : ∀ j, ∀ k ∉ s, (b j).coeff k = 0) :
    Supp s (∑ j, up (c j) * C (b j)) := fun k hk => by simp [co_up_mul, co_C, h _ k hk]

theorem supp_C (h : K⸨X⸩) : Supp (σ := σ) (Ici h.order) (C h) := fun k hk => by
  simp [co_C, HahnSeries.coeff_eq_zero_of_lt_order (show k < h.order by simpa using hk)]

theorem Supp.mul (hf : Supp s f) (hg : Supp t g) (h : ∀ a ∈ s, ∀ b ∈ t, a + b ∈ u := by grind) : Supp u (f * g) := fun k hk => by
  classical
  ext α
  rw [coeff_co, coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_contra h0
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset h0
  refine hk (h a (by_contra fun n => ha ?_) b (by_contra fun n => hb ?_))
  · rw [← coeff_co, hf a n, map_zero]
  · rw [← coeff_co, hg b n, map_zero]

theorem Supp.pow (hf : Supp s f) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {d : ℕ} (hd : 0 < d) : Supp s (f ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => simpa
  | succ d _ ih => rw [pow_succ]; exact ih.mul hf h

theorem exists_part (n : ℤ) (f : MvPowerSeries σ K⸨X⸩) : ∃ g, ∀ k, co k g = if n ≤ k then co k f else 0 := by
  refine ⟨fun α => HahnSeries.ofSuppBddBelow (fun k => if n ≤ k then (coeff α f).coeff k else 0) ⟨n, fun k hk => ?_⟩, fun k => ?_⟩
  · by_contra h; exact hk (ite_eq_right h)
  · ext α; rw [apply_ite (coeff α)]; rfl

def ev : (MvPowerSeries σ K)[X] →+* MvPowerSeries σ K⸨X⸩ := Polynomial.eval₂RingHom up (xp (-1))

theorem ev_monomial (n : ℕ) (r : MvPowerSeries σ K) : ev (Polynomial.monomial n r) = up r * xp (-n) := by
  simp [ev, xp, ← map_pow]

theorem co_ev (P : (MvPowerSeries σ K)[X]) (k : ℤ) : co k (ev P) = if k ≤ 0 then P.coeff k.natAbs else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]; split_ifs <;> simp
  | monomial n r => rw [ev_monomial, co_up_mul, coeff_xPow, Polynomial.coeff_monomial]; split_ifs <;> first | omega | simp

theorem ev_injective : Function.Injective (ev (σ := σ) (K := K)) := fun P Q h => Polynomial.ext fun n => by
  simpa [co_ev] using congrArg (co (-n)) h

theorem supp_ev {P : (MvPowerSeries σ K)[X]} {n : ℕ} (h : P.natDegree ≤ n) : Supp (Icc (-n : ℤ) 0) (ev P) := fun k hk => by
  rw [co_ev]
  split_ifs
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by grind)
  · rfl

theorem Supp.exists_ev {n : ℤ} (h : Supp (Ici n) f) (h' : Supp (Iic 0) f) : ∃ P, ev P = f := by
  refine ⟨∑ i ∈ Finset.range (n.natAbs + 1), Polynomial.monomial i (co (-i) f), co_ext fun k => ?_⟩
  rw [co_ev]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs
  · congr 2; omega
  · exact (h k (by grind)).symm
  · exact (h' k (by grind)).symm

variable [CharZero K]

theorem Supp.log (hf : Supp s (f - 1)) (h1 : constantCoeff f = 1) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Log f) := fun k hk =>
  MvPowerSeries.ext fun α => Log_vanish (HahnSeries.coeff.addMonoidHom k) h1 α fun d hd => congrArg (coeff α) (hf.pow h hd k hk)

theorem Supp.exp (hf : Supp s f) (h0 : constantCoeff f = 0) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by grind) : Supp s (Exp f - 1) := fun k hk =>
  MvPowerSeries.ext fun α => Exp_vanish (HahnSeries.coeff.addMonoidHom k) h0 α fun d hd => congrArg (coeff α) (hf.pow h hd k hk)

theorem Supp.of_mul (hf : Supp (Iic 0) f) (h1 : constantCoeff f = 1) (h : Supp (Iic 0) (f * g)) : Supp (Iic 0) g := by
  have e := Exp_mul_Exp_neg (constantCoeff_Log h1)
  rw [Exp_Log h1] at e
  have := (((hf.sub supp_one).log h1).neg.exp (by simp [constantCoeff_Log h1])).add supp_one
  convert (this.mul h : Supp (Iic 0) _) using 1
  linear_combination -g * e

theorem Supp.exists_factor {n : ℕ} (h : Supp (Ici (-n : ℤ)) f) (h1 : constantCoeff f = 1) :
    ∃ g w, f = g * w ∧ constantCoeff g = 1 ∧ constantCoeff w = 1 ∧ Supp (Ico (-n : ℤ) 0) (g - 1) ∧ Supp (Ici 0) w := by
  obtain ⟨l, hl⟩ := exists_part 0 (Log f)
  have f0 := constantCoeff_Log h1
  have l0 : constantCoeff l = 0 := by
    ext k; rw [← constantCoeff_co, hl]; split_ifs <;> simp [constantCoeff_co, f0]
  have m0 : constantCoeff (Log f - l) = 0 := by simp [f0, l0]
  have sl : Supp (Ici 0) l := fun k hk => by rw [hl, ite_eq_right (by grind)]
  have sm : Supp (Iio 0) (Log f - l) := fun k hk => by rw [map_sub, hl, ite_eq_left (by grind), sub_self]
  refine ⟨Exp (Log f - l), Exp l, by rw [← Exp_add m0 l0, sub_add_cancel, Exp_Log h1], constantCoeff_Exp m0, constantCoeff_Exp l0, fun k hk => ?_,
    by simpa using (sl.exp l0).add supp_one⟩
  by_cases h0 : k < 0
  · have e : Supp (Ici 0) (Exp (-l)) := by simpa using (sl.neg.exp (by simp [l0])).add supp_one
    rw [sub_eq_add_neg (Log f), Exp_add f0 (by simp [l0]), Exp_Log h1]
    exact (h.mul e : Supp (Ici (-n : ℤ)) _).sub supp_one k (by grind)
  · exact (sm.exp m0) k h0

end PCurvatureTheory.Abel
