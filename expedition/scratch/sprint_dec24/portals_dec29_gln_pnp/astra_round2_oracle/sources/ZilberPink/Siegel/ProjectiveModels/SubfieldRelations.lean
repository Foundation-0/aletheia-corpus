import Mathlib
import ZilberPink.Siegel.CommutativeAlgebraStatements
set_option autoImplicit false

namespace SiegelZilberPink.F

open MvPolynomial

section Coordinates

variable {κ ι : Type} {K : Subfield ℂ} (b : Module.Basis ι K ℂ)

private noncomputable def coordPoly (i : ι) (Q : MvPolynomial κ ℂ) : MvPolynomial κ K :=
  ∑ m ∈ Q.support, monomial m (b.coord i (Q.coeff m))

private theorem coeff_coordPoly (i : ι) (Q : MvPolynomial κ ℂ) (m : κ →₀ ℕ) :
    (coordPoly b i Q).coeff m = b.coord i (Q.coeff m) := by
  classical
  rw [coordPoly, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem coordPoly_add (i : ι) (Q Q' : MvPolynomial κ ℂ) :
    coordPoly b i (Q + Q') = coordPoly b i Q + coordPoly b i Q' := by
  refine MvPolynomial.ext _ _ fun m => ?_
  simp [coeff_coordPoly]

private theorem coordPoly_monomial (i : ι) (u : κ →₀ ℕ) (z : ℂ) :
    coordPoly b i (monomial u z : MvPolynomial κ ℂ) = monomial u (b.coord i z) := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_coordPoly, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem coordPoly_mul_map (i : ι) (a : MvPolynomial κ ℂ) (P : MvPolynomial κ K) :
    coordPoly b i (a * map (algebraMap K ℂ) P) = coordPoly b i a * P := by
  induction P using MvPolynomial.induction_on' with
  | monomial v k =>
    classical
    refine MvPolynomial.ext _ _ fun m => ?_
    simp only [map_monomial, coeff_coordPoly, coeff_mul_monomial']
    split_ifs
    · rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    · simp
  | add p q hp hq => rw [map_add, mul_add, coordPoly_add, hp, hq, mul_add]

private theorem eval_coordPoly (i : ι) (p : κ → K) (Q : MvPolynomial κ ℂ) :
    eval p (coordPoly b i Q) = b.coord i (eval (fun c => (p c : ℂ)) Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u z =>
    have hu : (u.prod fun c e => (p c : ℂ) ^ e) = algebraMap K ℂ (u.prod fun c e => p c ^ e) := by
      simp only [Finsupp.prod, map_prod, map_pow]
      rfl
    rw [coordPoly_monomial, eval_monomial, eval_monomial, hu, mul_comm z, ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
  | add Q Q' h h' => rw [coordPoly_add, map_add, map_add, h, h', map_add]

private theorem exists_sum_coordPoly (Q : MvPolynomial κ ℂ) :
    ∃ s : Finset ι, Q = ∑ i ∈ s, b i • map (algebraMap K ℂ) (coordPoly b i Q) := by
  classical
  refine ⟨Q.support.biUnion fun m => (b.repr (Q.coeff m)).support, MvPolynomial.ext _ _ fun m => ?_⟩
  rw [coeff_sum]
  simp only [coeff_smul, coeff_map, coeff_coordPoly, Module.Basis.coord_apply, smul_eq_mul]
  by_cases hm : m ∈ Q.support
  · conv_lhs => rw [← b.linearCombination_repr (Q.coeff m), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun m => (b.repr (Q.coeff m)).support) hm)
      (fun i a => a • b i) fun i _ => zero_smul _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
  · rw [notMem_support_iff.mp hm]
    simp

private theorem coordPoly_rename {σ : Type} (i : ι) (j : σ → κ) (R : MvPolynomial σ ℂ) :
    coordPoly b i (rename j R) = rename j (coordPoly b i R) := by
  induction R using MvPolynomial.induction_on' with
  | monomial u z => rw [rename_monomial, coordPoly_monomial, coordPoly_monomial, rename_monomial]
  | add R R' h h' => rw [map_add, coordPoly_add, coordPoly_add, h, h', map_add]

end Coordinates

section Relations

variable {κ : Type} {K : Subfield ℂ} {x : κ → ℂ}

private theorem map_mem_relOver {P : MvPolynomial κ K} (h : aeval x P = 0) :
    map (algebraMap K ℂ) P ∈ relOver K x := by
  refine Ideal.subset_span ⟨fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact SetLike.coe_mem _
  · rw [eval_map, ← aeval_def]
    exact h

private theorem exists_map_of_mem {P : MvPolynomial κ ℂ} (hP : (∀ m, P.coeff m ∈ K) ∧ eval x P = 0) :
    ∃ P' : MvPolynomial κ K, aeval x P' = 0 ∧ map (algebraMap K ℂ) P' = P := by
  obtain ⟨P', hP'⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ)).mpr fun c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP.1 n⟩, rfl⟩
  refine ⟨P', ?_, hP'⟩
  rw [aeval_def, ← eval_map, hP']
  exact hP.2

private theorem aeval_coordPoly_of_mem {ι : Type} (b : Module.Basis ι K ℂ) {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ relOver K x) (i : ι) : aeval x (coordPoly b i Q) = 0 := by
  have key : ∀ a : MvPolynomial κ ℂ, aeval x (coordPoly b i (a * Q)) = 0 := by
    induction hQ using Submodule.span_induction with
    | mem P hP =>
      intro a
      obtain ⟨P', hP', rfl⟩ := exists_map_of_mem hP
      rw [coordPoly_mul_map, map_mul, hP', mul_zero]
    | zero => intro a; simp [coordPoly]
    | add q q' _ _ hq hq' => intro a; rw [mul_add, coordPoly_add, map_add, hq, hq', add_zero]
    | smul c q _ hq => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hq _
  simpa using key 1

private theorem eval_eq_zero_of_mem {Q : MvPolynomial κ ℂ} (hQ : Q ∈ relOver K x) (p : κ → K)
    (hp : ∀ P : MvPolynomial κ K, aeval x P = 0 → eval p P = 0) : eval (fun c => (p c : ℂ)) Q = 0 := by
  have hle : relOver K x ≤ RingHom.ker (eval fun c => (p c : ℂ)) := by
    refine Ideal.span_le.mpr fun P hP => ?_
    obtain ⟨P', hP', rfl⟩ := exists_map_of_mem hP
    have he : eval (fun c => (p c : ℂ)) (map (algebraMap K ℂ) P') = algebraMap K ℂ (eval p P') := by
      rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, he, hp P' hP', map_zero]
  exact hle hQ

end Relations

end SiegelZilberPink.F

open SiegelZilberPink.F MvPolynomial in
theorem SiegelZilberPink.F.P1_holds : SiegelZilberPink.F.P1 := by
  intro κ _ K x
  let b := Module.Basis.ofVectorSpace K ℂ
  refine ⟨fun hK => ?_, fun Q hQ k hk => ?_, fun r j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · haveI := hK
    let I : Ideal (MvPolynomial κ K) := RingHom.ker (aeval x : MvPolynomial κ K →ₐ[K] ℂ)
    haveI hI : I.IsPrime := RingHom.ker_isPrime _
    have hvan : ∀ P : MvPolynomial κ K, (∀ p ∈ zeroLocus K I, eval p P = 0) → P ∈ I := by
      intro P hP
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) I, mem_vanishingIdeal_iff]
      intro p hp
      simpa using hP p hp
    have hzero : ∀ p ∈ zeroLocus K I, ∀ P : MvPolynomial κ K, aeval x P = 0 → eval p P = 0 :=
      fun p hp P hP => by simpa using mem_zeroLocus_iff.mp hp P (RingHom.mem_ker.mpr hP)
    refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {F G} hFG => ?_⟩
    · have h1 : (1 : MvPolynomial κ ℂ) ∈ relOver K x := htop ▸ Submodule.mem_top
      have hle : relOver K x ≤ RingHom.ker (eval x) := Ideal.span_le.mpr fun P hP => hP.2
      simpa using hle h1
    · have key : ∀ i l, coordPoly b i F * coordPoly b l G ∈ I := fun i l => hvan _ fun p hp => by
        have h0 := eval_eq_zero_of_mem hFG p (hzero p hp)
        rw [map_mul] at h0 ⊢
        rw [eval_coordPoly, eval_coordPoly]
        rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
      by_cases hF : ∀ i, coordPoly b i F ∈ I
      · left
        obtain ⟨s, hs⟩ := exists_sum_coordPoly b F
        rw [hs]
        exact Ideal.sum_mem _ fun i _ =>
          Submodule.smul_of_tower_mem _ _ (map_mem_relOver (RingHom.mem_ker.mp (hF i)))
      · right
        push_neg at hF
        obtain ⟨i, hi⟩ := hF
        obtain ⟨s, hs⟩ := exists_sum_coordPoly b G
        rw [hs]
        exact Ideal.sum_mem _ fun l _ => Submodule.smul_of_tower_mem _ _
          (map_mem_relOver (RingHom.mem_ker.mp ((hI.mem_or_mem (key i l)).resolve_left hi)))
  · obtain ⟨s, hs⟩ := exists_sum_coordPoly b Q
    rw [hs]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_, ?_⟩)
    · refine IsHomogeneous.map (fun {d} hd => hk fun h0 => hd ?_) _
      rw [coeff_coordPoly, h0, map_zero]
    · intro m
      rw [coeff_map]
      exact SetLike.coe_mem _
    · rw [eval_map, ← aeval_def]
      exact aeval_coordPoly_of_mem b hQ i
  · rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro R hR
    have hmem := h (map (algebraMap K ℂ) R) (by
      rw [← map_rename]
      exact map_mem_relOver (by rwa [aeval_rename]))
    exact map_injective _ (algebraMap K ℂ).injective (by rw [hmem, map_zero])
  · intro R hR
    obtain ⟨s, hs⟩ := exists_sum_coordPoly b R
    have h0 : ∀ i, coordPoly b i R = 0 := fun i => by
      have := aeval_coordPoly_of_mem b hR i
      rw [coordPoly_rename, aeval_rename] at this
      exact (injective_iff_map_eq_zero _).mp h _ this
    rw [hs]
    simp [h0]
