import PCurvature.TraceFormula.Nuclear.Main
import PCurvature.TraceFormula.FrobeniusPowers.Iterates
import PCurvature.TraceFormula.FrobeniusPowers.SubquotientTraces
import PCurvature.TraceFormula.OverconvergentSeries.Basic

namespace PCurvatureTheory.Trace
open Polynomial Matrix
open scoped PowerSeries
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K] [Fintype ι] [DecidableEq ι] {Q : ℕ}

theorem exists_poles_horizontal {S : Sys K ι} {g : Matrix ι ι K⟦X⟧} (h : IsCrystal S Q g) :
    ∃ c, ∀ f ∈ rows S.q ι ⊓ LinearMap.ker (nabla S), ∀ i, f i ∈ poles S.q c :=
  let ⟨c, hc⟩ := comparison h.stable.toUnital h.apart h.tame h.solvable
  ⟨0 + c, fun f hf => (hc f hf.1).2 0 fun i => by rw [LinearMap.mem_ker.1 hf.2]; exact zero_mem _⟩

theorem IsCrystal.exists_represents_zero {S : Sys K ι} {g : Matrix ι ι K⟦X⟧} (h : IsCrystal S Q g) :
    ∃ (n : ℕ) (v : Fin n → _) (B : _), Represents (dwork Q 0 g) ⊥ (rows S.q ι ⊓ LinearMap.ker (nabla S)) v B := by
  obtain ⟨c, hc⟩ := exists_poles_horizontal h
  have := h.stable.finiteDimensional c
  have hQ : Q ≠ 0 := h.stable.one_lt.ne_bot
  refine exists_represents bot_le (fun f hf => ⟨dwork_mem_rows h.stable (by omega) h.isOver hf.1, ?_⟩)
    (LinearMap.range ((poles S.q c).subtype.compLeft ι)) fun f hf => Submodule.mem_sup_left ⟨fun i => ⟨_, hc f hf i⟩, rfl⟩
  simpa [LinearMap.mem_ker.1 hf.2, hQ] using (h.dwork_nabla f).symm

theorem IsCrystal.exists_represents_one {S : Sys K ι} {g : Matrix ι ι K⟦X⟧} (h : IsCrystal S Q g) :
    ∃ (n : ℕ) (v : Fin n → _) (B : _), Represents (dwork Q (Q - 1) g) ((rows S.q ι).map (nabla S)) (rows S.q ι) v B := by
  obtain ⟨c, hc⟩ := comparison h.stable.toUnital h.apart h.tame h.solvable
  have := h.stable.finiteDimensional c
  have hQ := h.stable.one_lt
  refine exists_represents (Submodule.map_le_iff_le_comap.2 fun f => nabla_mem_rows h.stable.toUnital)
    (fun f => dwork_mem_rows h.stable (by omega) h.isOver) (LinearMap.range ((poles S.q c).subtype.compLeft ι)) fun f hf => ?_
  obtain ⟨k, hk, e⟩ := (hc f hf).1
  exact Submodule.mem_sup.2 ⟨f - nabla S k, ⟨fun i => ⟨_, e i⟩, rfl⟩, _, ⟨k, hk, rfl⟩, sub_add_cancel _ _⟩

variable [IsAlgClosed K]

theorem IsCrystal.trace_formula {S : Sys K ι} {g : Matrix ι ι K⟦X⟧} (h : IsCrystal S Q g) {κ₀ κ₁ : Type*} [Fintype κ₀] [DecidableEq κ₀] [Fintype κ₁]
    [DecidableEq κ₁] {v₀ v₁} {B₀ : Matrix κ₀ κ₀ K} {B₁ : Matrix κ₁ κ₁ K} (h₀ : Represents (dwork Q 0 g) ⊥ (rows S.q ι ⊓ LinearMap.ker (nabla S)) v₀ B₀)
    (h₁ : Represents (dwork Q (Q - 1) g) ((rows S.q ι).map (nabla S)) (rows S.q ι) v₁ B₁) {n : ℕ} (hn : 0 < n) :
    ∑ α ∈ points S.q (Q ^ n), (frobAt S.q Q g α n).trace = Q ^ n * (B₀ ^ n).trace - (B₁ ^ n).trace := by
  have hQ : 0 < Q := h.stable.one_lt.pos
  have r₀ := h₀.pow (by simp) n
  have r₁ := h₁.pow (by
    rintro _ ⟨f, hf, rfl⟩
    rw [h.dwork_nabla]
    exact Submodule.smul_mem _ _ ⟨_, dwork_mem_rows h.stable hQ h.isOver hf, rfl⟩) n
  rw [← dwork_frobPow_zero hQ] at r₀
  rw [← dwork_frobPow_last hQ] at r₁
  rw [← Nat.cast_pow, ← (h.pow hn).lefschetz r₀ r₁]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨hα, hu⟩ := Powers.of_mem_points (h.stable.pow hn).one_lt hα
  rw [value_frobPow h.stable hα hu h.isOver]

theorem exists_poles_tensor {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {q : K[X]} {S : J → Sys K ι} {g : J → Matrix ι ι K⟦X⟧}
    (hq : ∀ j, (S j).q = q) (h : ∀ j, IsCrystal (S j) Q (g j)) : ∃ B Γ : Multiset K,
    (∀ n > 0, ∑ α ∈ points q (Q ^ n), ∏ j, (frobAt q Q (g j) α n).trace = Q ^ n * (B.map (· ^ n)).sum - (Γ.map (· ^ n)).sum) ∧
    ∀ β ∈ B, ∃ (c : (J → ι) → K) (u : K[X]) (P : (J → ι) → K[X]), c ≠ 0 ∧ u ≠ 0 ∧
      ((fun a => (P a : K⟦X⟧)) ᵥ* tensor (fun j => (S j).fund) = fun a => (u : K⟦X⟧) * PowerSeries.C (c a)) ∧
      c ᵥ* tensor (fun j => (g j).map PowerSeries.constantCoeff) = β • c := by
  have T := isCrystal_tensor hq h
  have Y := fund_tensorSys hq
  have hg (j a b) : Over q (g j a b) := hq j ▸ (h j).isOver a b
  obtain rfl : (tensorSys S).q = q := hq _
  obtain ⟨_, _, B₀, h₀⟩ := T.exists_represents_zero
  obtain ⟨_, _, B₁, h₁⟩ := T.exists_represents_one
  refine ⟨B₀.charpoly.roots, B₁.charpoly.roots, fun n hn => ?_, fun β hβ => ?_⟩
  · rw [← Powers.trace_pow, ← Powers.trace_pow, ← T.trace_formula h₀ h₁ hn]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨hα, hu⟩ := Powers.of_mem_points (T.stable.pow hn).one_lt hα
    rw [frobAt_tensor T.stable hα hu hg, trace_tensor]
  obtain ⟨f, hf, ne, e⟩ := h₀.exists_eigenvector hβ
  obtain ⟨m, hm⟩ := exists_poles_horizontal T
  have const (a) : (f ᵥ* (tensorSys S).fund) a = PowerSeries.C (PowerSeries.constantCoeff (f a)) := by
    refine PowerSeries.derivative.ext (by simp [← nabla_vecMul_fund, LinearMap.mem_ker.1 hf.2]) ?_
    simp [RingHom.map_vecMul, Sys.constantCoeff_fund]
  refine ⟨fun a => PowerSeries.constantCoeff (f a), (tensorSys S).q ^ m, fun a => numer (tensorSys S).q m (f a), fun z => ne ?_,
    pow_ne_zero _ (Sys.q_ne_zero _), funext fun a => ?_, funext fun a => ?_⟩
  · exact vecMul_fund_injective (tensorSys S) (a₂ := 0) (funext fun a => by simp [const, congrFun z a])
  · simp only [← const, ← Y, coe_numer (hm f hf _), vecMul, dotProduct, Finset.mul_sum, mul_assoc, Polynomial.coe_pow]
  · simpa [dwork_apply, RingHom.map_vecMul, tensor_map, Function.comp_def] using
      (coeff_cartier Q 0 0 ((f ᵥ* tensor g) a)).symm.trans (congrArg (PowerSeries.coeff 0) (congrFun (sub_eq_zero.1 ((Submodule.mem_bot K).1 e)) a))

end PCurvatureTheory.Trace
