import PCurvature.TraceFormula.Defs
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace PCurvatureTheory.Trace

open Polynomial Matrix Module

variable {K E κ : Type*} [Field K] [AddCommGroup E] [Module K E] [Fintype κ] {u : End K E} {N M : Submodule K E} {v : κ → E} {B : Matrix κ κ K}

theorem Represents.mem (h : Represents u N M v B) (a : κ) : v a ∈ M :=
  h.span.le (Submodule.mem_sup_left (Submodule.subset_span ⟨a, rfl⟩))

theorem Represents.apply_sum (h : Represents u N M v B) (c : κ → K) : u (∑ a, c a • v a) - ∑ b, (c ᵥ* B) b • v b ∈ N := by
  convert N.sum_mem (t := .univ) fun a _ => N.smul_mem (c a) (h.eq a) using 1
  simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem exists_represents (le : N ≤ M) (hu : ∀ x ∈ M, u x ∈ M) (F : Submodule K E) [FiniteDimensional K F] (hF : M ≤ F ⊔ N) :
    ∃ (n : ℕ) (v : Fin n → E) (B : _), Represents u N M v B := by
  have : FiniteDimensional K (M.map N.mkQ) := Submodule.finiteDimensional_of_le (S₂ := F.map N.mkQ) (by simpa using Submodule.map_mono (f := N.mkQ) hF)
  let b := finBasis K (M.map N.mkQ)
  choose v hv e using fun a => Submodule.mem_map.1 (b a).2
  have sum (c : _ → K) : N.mkQ (∑ a, c a • v a) = (∑ a, c a • b a : M.map N.mkQ) := by simp only [map_sum, map_smul, e]; simp
  have rep (x) (hx : x ∈ M) : ∃ c : _ → K, x - ∑ a, c a • v a ∈ N :=
    ⟨b.repr ⟨_, x, hx, rfl⟩, (Submodule.Quotient.eq N).1 ((sum _).trans (by rw [b.sum_repr]; rfl)).symm⟩
  choose B hB using fun a => rep _ (hu _ (hv a))
  refine ⟨_, v, .of B, le_antisymm (sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 hv)) le) fun x hx => ?_, fun c hc => ?_, hB⟩
  · obtain ⟨c, hc⟩ := rep x hx
    exact Submodule.mem_sup.2 ⟨_, (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, rfl⟩, _, hc, add_sub_cancel _ _⟩
  · exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c (Subtype.ext ((sum c).symm.trans ((Submodule.Quotient.mk_eq_zero N).2 hc))))

variable [DecidableEq κ]

theorem Represents.pow (h : Represents u N M v B) (hN : ∀ x ∈ N, u x ∈ N) (n : ℕ) : Represents (u ^ n) N M v (B ^ n) := by
  refine ⟨h.span, h.free, fun a => ?_⟩
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    have := N.add_mem (hN _ ih) (h.apply_sum ((B ^ n) a))
    rw [map_sub, sub_add_sub_cancel] at this
    rw [pow_succ', pow_succ]; exact this

theorem Represents.exists_eigenvector (h : Represents u N M v B) {β : K} (hβ : β ∈ B.charpoly.roots) : ∃ x ∈ M, x ∉ N ∧ u x - β • x ∈ N := by
  obtain ⟨c, hc, e⟩ := exists_vecMul_eq_zero_iff.2 ((B.eval_charpoly β).symm.trans (isRoot_of_mem_roots hβ))
  refine ⟨∑ a, c a • v a, M.sum_mem fun a _ => M.smul_mem _ (h.mem a), mt (h.free c) hc, ?_⟩
  rw [vecMul_sub, sub_eq_zero] at e
  convert h.apply_sum c using 2
  simp [← e, Finset.smul_sum, smul_smul, mul_comm]

theorem Powers.trace_pow [IsAlgClosed K] (B : Matrix κ κ K) (n : ℕ) : (B ^ n).trace = (B.charpoly.roots.map (· ^ n)).sum := by
  classical
  suffices ∀ f : End K (κ → K), (f ^ n).trace K _ = (f.charpoly.roots.map (· ^ n)).sum by simpa [← Matrix.toLin'_pow] using this B.toLin'
  intro f
  have ind := f.independent_maxGenEigenspace
  have maps (z) := f.mapsTo_maxGenEigenspace_of_comm (.refl f) z
  rw [LinearMap.trace_eq_sum_trace_restrict' (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ind f.iSup_maxGenEigenspace_eq_top)
    (WellFoundedGT.finite_ne_bot_of_iSupIndep ind) (f.mapsTo_maxGenEigenspace_of_comm (.self_pow f n)), Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun z => ?_) fun z _ => ?_
  · rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]; simp
  rw [count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
  refine (congrArg _ (End.pow_restrict n (maps z)).symm).trans ?_
  induction n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ', ← mul_smul_comm, ← ih]
    exact LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z (.pow_self _ j) (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z)

end PCurvatureTheory.Trace
