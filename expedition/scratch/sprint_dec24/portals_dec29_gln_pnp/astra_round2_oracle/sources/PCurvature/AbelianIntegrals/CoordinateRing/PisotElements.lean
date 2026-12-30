import PCurvature.AbelianIntegrals.CoordinateRing.PolarPartsSimultaneousApproximation
import Mathlib.RingTheory.Trace.Basic

namespace PCurvatureTheory.Abel.Ring
open scoped LaurentSeries PowerSeries Polynomial IntermediateField
open HahnSeries Module

section
variable {k L F ι : Type} [Field k] [Field L] [Field F] [Algebra k L] [Algebra k F] [FiniteDimensional k L] [Algebra.IsSeparable k L]
  [Fintype ι] [DecidableEq ι] (b : Basis ι k L) (σ : L →ₐ[k] F)

theorem sum_trace_smul (h : L) : ∑ i, Algebra.trace k L (h * b i) • b.traceDual i = h := by
  simpa using b.traceDual.sum_repr h

theorem sum_mul_traceDual : ∑ i, b i * b.traceDual i = 1 := by
  have e (z : L) (i : ι) : b.repr z i = Algebra.trace k L (z * b.traceDual i) := by
    simpa only [Basis.traceDual_traceDual, Algebra.traceForm_apply] using b.traceDual.traceDual_repr_apply z i
  refine b.traceDual.ext_elem fun j => ?_
  simp only [Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  rw [one_mul, Algebra.trace_eq_matrix_trace b (b j), mul_comm, Finset.mul_sum, map_sum]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul, e, mul_assoc]

noncomputable def rest : L →ₗ[k] F := Algebra.linearMap k F ∘ₗ Algebra.trace k L - σ.toLinearMap

omit [FiniteDimensional k L] [Algebra.IsSeparable k L] in
theorem rest_apply (h : L) : rest σ h = algebraMap k F (Algebra.trace k L h) - σ h := rfl

theorem sum_rest_mul (h : L) : ∑ i, rest σ (h * b i) * σ (b.traceDual i) = 0 := by
  have h1 := congrArg σ (sum_trace_smul b h)
  have h2 := congrArg σ (sum_mul_traceDual b)
  simp only [map_sum, map_mul, map_one, Algebra.smul_def, σ.commutes] at h1 h2
  simp [rest_apply, sub_mul, h1, mul_assoc, ← Finset.mul_sum, h2]

theorem map_mul_eq_sum {M : Type} [AddCommGroup M] [Module k M] (φ : L →ₗ[k] M) (h g : L) :
    φ (h * g) = ∑ i, Algebra.trace k L (h * b i) • φ (b.traceDual i * g) := by
  conv_lhs => rw [← sum_trace_smul b h]
  simp [Finset.sum_mul]

theorem rest_mul (h g : L) : rest σ (h * g) = ∑ i, rest σ (h * b i) * rest σ (b.traceDual i * g) := by
  have := congrArg (σ h * ·) (sum_rest_mul b.traceDual σ g)
  simp only [Basis.traceDual_traceDual, mul_zero, Finset.mul_sum] at this
  rw [map_mul_eq_sum b, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rest_apply σ (h * b i), Algebra.smul_def, mul_comm g, map_mul σ]
  ring

end

variable {K : Type} [Field K]

section
variable {L ι : Type} [Field L] [Algebra (rat K) L] (σ : L →ₐ[rat K] K⸨X⸩)

def Good (h : L) : Prop := (Algebra.trace (rat K) L h : K⸨X⸩) ∈ pol K ∧ rest σ h ∈ reg K

theorem Good.res {h : L} (h1 : Good σ h) (h2 : Good σ ((⟨_, X_mem_rat⟩ : rat K) ^ 2 • h)) : (σ h).coeff (-1) = 0 := by
  have e := h1.2 (-1) (by simp)
  rw [rest_apply, coeff_sub, sub_eq_zero] at e
  refine e.symm.trans ?_
  have := h2.1 1 one_pos
  rw [map_smul, smul_eq_mul, Subfield.coe_mul] at this
  simpa [coeff_single_mul, Subfield.algebraMap_ofSubfield] using this

variable [FiniteDimensional (rat K) L] [Algebra.IsSeparable (rat K) L] [Fintype ι] [DecidableEq ι] (b : Basis ι (rat K) L)

theorem good_mul {h g : L} (hh : ∀ i, Good σ (h * b i)) (hg : ∀ i, Good σ (b.traceDual i * g)) : Good σ (h * g) := by
  rw [Good, rest_mul b, map_mul_eq_sum b, AddSubmonoidClass.coe_finsetSum]
  exact ⟨sum_mem fun i _ => mul_mem (hh i).1 (hg i).1, sum_mem fun i _ => mul_mem (hh i).2 (hg i).2⟩

theorem exists_good {S : Set L} (hS : S.Finite) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f, σ f ∈ G ∧ σ f ∉ reg K ∧ ∀ s ∈ S, Good σ (s * f) := by
  obtain ⟨D, hD, D0, hDS⟩ := exists_den (hS.image2 (fun s i => Algebra.trace (rat K) L (s * b i)) Set.finite_univ)
  obtain ⟨q, hq, h⟩ := exists_approx (fun i => σ (b.traceDual i))
    ((Set.finite_range fun i => σ (b i)).union (hS.image2 (fun s i => D * rest σ (s * b i)) Set.finite_univ))
  choose p hp h using h
  obtain ⟨f, hf⟩ : ∃ f, ∀ φ : L →ₗ[rat K] K⸨X⸩, ∀ s, φ (s * f) = ∑ i, D * p i * φ (s * b i) := by
    refine ⟨∑ i, (⟨D * p i, mem_rat (mul_mem hD (hp i))⟩ : rat K) • b i, fun φ s => ?_⟩
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
    rfl
  have e : σ f = ∑ i, D * p i * σ (b i) := by simpa using hf σ.toLinearMap 1
  refine ⟨f, e ▸ sum_mem fun i _ => mul_mem (hG (mul_mem hD (hp i))) (hb i), ?_, fun s hs => ⟨?_, ?_⟩⟩
  · simp only [e, mul_assoc, ← Finset.mul_sum]
    refine mul_notMem_reg hD D0 fun h1 => hq ?_
    have h2 := congrArg σ (sum_mul_traceDual b)
    simp only [map_sum, map_mul, map_one, mul_comm (σ (b _))] at h2
    simpa [sub_mul, mul_assoc, ← Finset.mul_sum, h2] using sub_mem h1 (sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inl ⟨i, rfl⟩))
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (hp i) (hDS _ ⟨s, hs, i, trivial, rfl⟩) using 1
    exact (hf (Algebra.linearMap _ _ ∘ₗ Algebra.trace (rat K) L) s).trans
      (Finset.sum_congr rfl fun i _ => by rw [mul_comm D, mul_assoc]; rfl)
  · convert sum_mem fun i (_ : i ∈ Finset.univ) => h i _ (.inr ⟨s, hs, i, trivial, rfl⟩) using 1
    rw [hf, ← sub_eq_zero, ← mul_zero (D * q), ← sum_rest_mul b σ s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_res (w : L) (hw : σ w ∈ reg K) {G : Subring K⸨X⸩} (hG : pol K ≤ G) (hb : ∀ i, σ (b i) ∈ G) :
    ∃ f ∈ G, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * σ w).coeff (-1) = 0 := by
  set x : rat K := ⟨_, X_mem_rat⟩
  let S : Set L := {1, w, x ^ 2 • w} ∪ (Set.range b ∪ Set.range b.traceDual)
  have hS : S.Finite := Set.toFinite _
  obtain ⟨f, hf, h0, h⟩ := exists_good σ b ((hS.image2 (· * ·) hS).union (hS.image2 (fun a c => x • (a * c)) hS)) hG hb
  refine ⟨σ f, hf, h0, fun m n => ?_⟩
  let M : Submonoid L :=
    { carrier := {u | u = 1 ∨ ∀ a ∈ S, ∀ c ∈ S, Good σ (a * u * c)}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro u v (rfl | hu) hv
        · rwa [one_mul]
        obtain rfl | hv := hv
        · rw [mul_one]; exact .inr hu
        refine .inr fun a ha c hc => ?_
        rw [← mul_assoc, mul_assoc]
        exact good_mul σ b (fun i => hu a ha _ (by simp [S])) fun i => mul_assoc _ v c ▸ hv _ (by simp [S]) c hc }
  have h1 : f ∈ M := .inr fun a ha c hc => mul_right_comm a c f ▸ h _ (.inl ⟨a, ha, c, hc, rfl⟩)
  have h2 : x • f ∈ M := .inr fun a ha c hc => by simpa [mul_right_comm a c f] using h _ (.inr ⟨a, ha, c, hc, rfl⟩)
  have key : ∀ u ∈ M, (σ (u * w)).coeff (-1) = 0 := by
    rintro u (rfl | hu)
    · simpa using hw (-1) (by simp)
    have hu := hu 1 (by simp [S])
    rw [one_mul] at hu
    exact Good.res σ (hu w (by simp [S])) (mul_smul_comm (x ^ 2) u w ▸ hu _ (by simp [S]))
  have := key _ (mul_mem (pow_mem h1 m) (pow_mem h2 n))
  rwa [map_mul, map_mul, map_pow, map_pow, map_smul] at this

end

theorem exists_pisot [CharZero K] {w : K⟦X⟧} (h : IsAlgebraic K[X] w) :
    ∃ f ∈ laurentAdjoin w, f ∉ reg K ∧ ∀ m n : ℕ, (f ^ m * (single 1 1 * f) ^ n * (w : K⸨X⸩)).coeff (-1) = 0 := by
  have hw := (isAlgebraic_rat h).isIntegral
  have : CharZero K⸨X⸩ := (RingHom.charZero_iff (C : K →+* K⸨X⸩).injective).1 ‹_›
  have := IntermediateField.adjoin.finiteDimensional hw
  refine exists_res (rat K)⟮(w : K⸨X⸩)⟯.val (IntermediateField.adjoin.powerBasis hw).basis
    (IntermediateField.AdjoinSimple.gen _ _) (coe_mem_reg w) (fun _ => mem_laurent_of_mem w) fun i => ?_
  rw [PowerBasis.basis_eq_pow, map_pow]
  exact pow_mem (self_mem_laurent w) _

end PCurvatureTheory.Abel.Ring
