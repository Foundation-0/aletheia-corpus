module

public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.Defect
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.ExceptionalLevels
public import AbcConjecture.Foundations.HarderNarasimhan.TripodContact.LucasTheorem
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.GradingComplements
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.JetTheory.TripodContact
open HarderNarasimhan FiniteLengthSystem HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem choose_eq_binomFn {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = binomFn K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hdiv : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [binomFn, ← choose_add_mul_pow K p _ hn k, ← hdiv, ← choose_mul_pow, Ring.choose_natCast, Int.cast_natCast]

variable (T : TripodIntegerLabels M) (G : IntGrading M) {Lo : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem mapEnd_Val_le (h₁ : ∀ i, G.lt i ≤ Lo i) (h₂ : ∀ i, Lo i ≤ G.lt (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hge : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.ge (H + 1))
    (hLo : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Lo H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).mapEnd (G.fn (binomFn K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ Bad G Lo N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := mem_Val.1 (mem_iff_apply_mem_elements.1 hy)
  obtain ⟨hf, hco⟩ := mem_Sec.1 hf
  have bad : (G.fn (binomFn K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q * n) f ∈ el (Bad G Lo N) := by
    refine fn_sub_mem_Bad G h₁ h₂ fun H hH i => ?_
    have hRz : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (elements_le_elements ((T.x₀.anti (by exact_mod_cast hi)).trans (hge H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (elements_le_elements ((T.x'.anti ?_).trans (hLo H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (choose_eq_binomFn p hn (by linarith) (by linarith)))
  have := add_mem (elements_le_elements (le_sup_left (b := Bad G Lo N)) (hco (p ^ q * n))) (elements_le_elements le_sup_right bad)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem rel_mapEnd_le (f : M.toPP.defEnd) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.mapEnd f ≤ P' ⊔ B) :
    ValLat.rel (P.mapEnd f : M.Sub Unit) P' ≤ lg P - lg Y + lg B := by
  refine (ValLat.rel_triangle (L := M.Sub Unit) _ (Y.mapEnd f) _).trans (add_le_add ?_ ?_)
  · rw [ValLat.rel, inf_eq_right.2 (PP.Sub.mapEnd_mono f hY)]
    exact length_mapEnd_sub_le f hY
  · refine (ValLat.rel_mono_left h _).trans ?_
    rw [ValLat.rel_eq_sup, sup_right_comm, sup_idem, val_eq_length, val_eq_length]
    linarith [length_sup_le₃ P' B]

theorem intPart_step (R : ℕ) (z : M.F) (m : ℤ) :
    (intPart R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [intPart, Fil.round_step, Fil.step_clip_eq_ite]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem intPart_step_le {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (intPart R z).step m ≤ z.step m := by
  rw [intPart_step, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem le_intPart_step {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (intPart R z).step m := by
  rw [intPart_step, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure ComplementaryFiltrationTriple (M : FiniteLengthSystem.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : IntGrading M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.ge i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lt i = L'.step (-(i * h))

namespace ComplementaryFiltrationTriple
variable (S : ComplementaryFiltrationTriple M)

theorem isCompl_step_intPart {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((intPart R (Λ • S.L₀)).step m) ((intPart R ((Λ • S.L').addConst 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, intPart_step, intPart_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), Fil.addConst_step,
      Fil.smul_step hΛ, Fil.smul_step hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def lab {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : TripodIntegerLabels M :=
  ⟨intPart R (Λ • S.L₀), intPart R ((Λ • S.L').addConst 1), intPart R (Λ • S.L₁), R, intLab_intPart _ _,
    intLab_intPart _ _, intLab_intPart _ _, S.isCompl_step_intPart hΛ R⟩

def Lo (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem rel_le {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (hW₀ : 0 < W) (hWQ : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (hv : v ≠ 0) :
    ValLat.rel ((S.L₁.step β).mapEnd (S.G.fn (binomFn K (-1) (-1) n)) : M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (nrm (S.lab hΛ R).x₁ ^ 2 - nrm ((S.lab hΛ R).data.hn.fib v) ^ 2) / 2 / W ^ 2 + lg (Bad S.G (S.Lo θ) N) := by
  have Λpos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have θpos : 0 ≤ θ := (mul_nonneg_iff_of_pos_left Λpos).1 (hW ▸ W.cast_nonneg)
  have θle : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWQ) Λpos
  have QPositive : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast hW₀.trans_le hWQ
  have hWQ' : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWQ
  obtain ⟨hβ₁, hβ₂⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.lab hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.exists_col hv (s₀ := s₀) hW₀ (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := mapEnd_Val_le p T S.G (Lo := S.Lo θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (le_intPart_step (Λ • S.L₁) (by omega))
      rw [Fil.smul_step hΛ]
      refine S.L₁.anti ((div_le_iff₀' Λpos).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (intPart_step_le (Λ • S.L₁) (by omega)).trans ?_
      rw [Fil.smul_step hΛ]
      refine S.L₁.anti ((le_div_iff₀' Λpos).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (ValLat.rel_mono_left (PP.Sub.mapEnd_mono _ low) _).trans ((ValLat.rel_anti_right _ high).trans
      ((rel_mapEnd_le _ (Val_le _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (intPart_step_le (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [Fil.smul_step hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (intPart_step_le _ (by nlinarith)).trans (le_of_eq ?_)
    rw [Fil.addConst_step, Fil.smul_step hΛ, Lo, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end ComplementaryFiltrationTriple
end AbcFoundations.JetTheory.TripodContact
