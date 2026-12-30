import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Vec

namespace PCurvatureTheory.Frob.Kron
open Polynomial Matrix
open scoped Kronecker

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι K} {a b z : K}

theorem mem_spectrum : z ∈ spectrum K A ↔ ∃ v ≠ 0, A *ᵥ v = z • v := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff]
  simp [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, sub_eq_zero, eq_comm (a := z • _)]

theorem nonempty_of_spectrum (h : z ∈ spectrum K A) : Nonempty ι :=
  let ⟨_, h, _⟩ := mem_spectrum.1 h; (Function.ne_iff.1 h).nonempty

theorem mem_spectrum_kronecker [IsAlgClosed K] : z ∈ spectrum K (A ⊗ₖ B) ↔ ∃ a ∈ spectrum K A, ∃ b ∈ spectrum K B, a * b = z := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := mem_spectrum.1 h
    obtain ⟨M, rfl⟩ := vec_bijective.2 v
    have : Nonempty ι := let ⟨i, _⟩ := Function.ne_iff.1 hv; ⟨i.1⟩
    rw [kronecker_mulVec_vec, ← vec_smul, vec_inj] at e
    let V : Submodule K (Matrix ι ι K) := Module.End.eigenspace (LinearMap.mulLeftRight K (B, Aᵀ)) z
    have mem (M) : M ∈ V ↔ B * M * Aᵀ = z • M := Module.End.mem_eigenspace_iff
    have : Nontrivial V := ⟨⟨M, (mem M).2 e⟩, 0, by simpa using hv⟩
    obtain ⟨b, ev⟩ := Module.End.exists_eigenvalue ((LinearMap.mulLeft K B).restrict (p := V) (q := V) fun M h => by
      simpa [mem, mul_assoc] using congr(B * $((mem M).1 h)))
    obtain ⟨⟨N, hN⟩, h⟩ := ev.exists_hasEigenvector
    have eb : B * N = b • N := congr($(h.apply_eq_smul).1)
    obtain ⟨i, j, n⟩ : ∃ i j, N i j ≠ 0 := by simpa [← Matrix.ext_iff] using h.2
    have hb : b ∈ spectrum K B := mem_spectrum.2 ⟨(N · j), fun h => n congr($h i), funext fun k => congr($eb k j)⟩
    rw [mem, eb] at hN
    have ha : z ∈ spectrum K (b • A) := mem_spectrum.2 ⟨N i, fun h => n congr($h j), funext fun k => by
      refine .trans (Finset.sum_congr rfl fun l _ => ?_) congr($hN i k)
      simp; ring⟩
    rw [spectrum.smul_eq_smul _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K A)] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    exact ⟨a, ha, b, hb, mul_comm _ _⟩
  · simp only [mem_spectrum, Function.ne_iff]
    rintro ⟨a, ⟨v, ⟨i, hi⟩, hv⟩, b, ⟨w, ⟨j, hj⟩, hw⟩, rfl⟩
    refine ⟨fun k => v k.1 * w k.2, ⟨(i, j), mul_ne_zero hi hj⟩, funext fun k => ?_⟩
    convert congr($hv k.1 * $hw k.2) using 1
    · simp [mulVec, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]
    · simp [mul_mul_mul_comm]

theorem mem_spectrum_inv (h : IsUnit B) : b ∈ spectrum K B⁻¹ ↔ b⁻¹ ∈ spectrum K B := by
  obtain ⟨u, rfl⟩ := h
  rw [← coe_units_inv, ← spectrum.map_inv, Set.mem_inv]

theorem det_div_mem [IsAlgClosed K] (S : Submonoid K) (h : ∀ a ∈ spectrum K A, ∀ b ∈ spectrum K A, a / b ∈ S) (ha : a ∈ spectrum K A) :
    a ^ Fintype.card ι / A.det ∈ S ∧ A.det / a ^ Fintype.card ι ∈ S := by
  have m (b) (hb : b ∈ A.charpoly.roots) := mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hb)
  rw [det_eq_prod_roots_charpoly, ← A.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  constructor
  · simpa [div_eq_mul_inv, Multiset.prod_map_mul, Multiset.prod_map_inv'] using
      S.multiset_prod_mem (A.charpoly.roots.map (a / ·)) (Multiset.forall_mem_map_iff.2 fun b hb => h a ha b (m b hb))
  · simpa using S.multiset_prod_mem (A.charpoly.roots.map (· / a)) (Multiset.forall_mem_map_iff.2 fun b hb => h b (m b hb) a ha)

theorem trace_eq_map [IsAlgClosed K] (τ : K ≃+* K)
    (h : ∀ z ∈ spectrum K A, B.charpoly.rootMultiplicity (τ z) = A.charpoly.rootMultiplicity z) : B.trace = τ A.trace := by
  classical
  rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, map_multiset_sum]
  refine congrArg _ (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun w => ?_) (by simp [IsAlgClosed.card_roots_eq_natDegree])).symm
  obtain ⟨z, rfl⟩ := τ.surjective w
  rw [Multiset.count_map_eq_count' _ _ τ.injective, count_roots, count_roots]
  by_cases hz : z ∈ spectrum K A
  · exact (h z hz).ge
  · simp [rootMultiplicity_eq_zero (mt mem_spectrum_iff_isRoot_charpoly.2 hz)]

end PCurvatureTheory.Frob.Kron
