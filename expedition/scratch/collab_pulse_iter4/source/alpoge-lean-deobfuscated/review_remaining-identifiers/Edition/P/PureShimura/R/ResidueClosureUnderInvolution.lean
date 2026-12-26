/- Reading edition
Proves that the residue closure of anti-invariant generators is stable under the
involution, that closures pull back along injective algebra embeddings, and assembles the
resulting input statement.
-/

import P.PureShimura.U.UniformBoundStatementsForRepresentations
import P.PureShimura.I.IntegralGeneratorsOfMatrixMonoids

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion.DominatesLogIterates
open Matrix BinaryPolynomial2
open Siegel2 (MatrixFamily SymplecticIndex IsInfinitesimallySymplectic)
variable {g l : ℕ} [Fact l.Prime]

theorem involution_mem_residue_closure {G : Set (MatrixFamily g ℚ_[l])} (h : ∀ x ∈ G, degree4 x = -x) {x : MatrixFamily g ℚ_[l]} (m : x ∈ PrimeFieldClosure G) : degree4 x ∈ PrimeFieldClosure G := by
  obtain ⟨⟨x', n⟩, s, p⟩ := m
  have a : ∀ x ∈ Algebra.adjoin ℚ_[l] G, degree4 x ∈ Algebra.adjoin ℚ_[l] G := fun x m => by
    obtain ⟨y, a, b⟩ := adjoint_mem_adjoin (Q := J (Fin g) ℚ_[l])
      (fun x m => ⟨-x, neg_mem (Algebra.subset_adjoin m), by rw [transpose_mul_J_eq, h x m]⟩) m
    rwa [symplecticAdjoint_eq_of_transpose_mul b]
  have k : ∀ {a b : MatrixFamily g ℚ_[l]}, (∀ z ∈ G, a * z * b ∈ G) → ∀ z ∈ G, degree4 b * z * degree4 a ∈ G := fun e z m => by
    have := h _ (e z m)
    rw [degree_mul4, degree_mul4, h z m, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    rw [this]; exact e z m
  refine ⟨⟨degree4 x', a _ n.m, a _ n.m', by rw [← degree_mul4, n.symm.i, degree_basis],
    fun z m => ⟨k (fun z m => (n.g z m).2) z m, k (fun z m => (n.g z m).1) z m⟩⟩, s, fun j => ?_⟩
  have e : ∀ j : ℕ, degree4 x ^ j = degree4 (x ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, degree_basis]
    | succ j ih => rw [pow_succ, ih, pow_succ', degree_mul4]
  rw [xs2, e, degree4, ← smul_mul_assoc, ← mul_smul_comm]
  exact symplecticAdjoint_mem_matrix (p j)
theorem exists_preimage_mem_closure {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℚ_[l] →ₐ[ℚ_[l]] Matrix κ κ ℚ_[l]) (i : Function.Injective Ψ) {G : Set (Matrix ι ι ℚ_[l])}
    {x : Matrix κ κ ℚ_[l]} (m : x ∈ PrimeFieldClosure (Ψ '' G)) : ∃ a ∈ PrimeFieldClosure G, Ψ a = x := by
  obtain ⟨⟨x', m, m', e, n⟩, p⟩ := m
  rw [← AlgHom.map_adjoin, Subalgebra.mem_map] at m m'
  obtain ⟨a, m, rfl⟩ := m
  obtain ⟨a', m', rfl⟩ := m'
  refine ⟨a, ⟨⟨a', m, m', i (by rw [map_mul, map_one, e]), fun z c => ?_⟩, witness_of_injective_algHom Ψ i p⟩, rfl⟩
  simpa only [← map_mul, i.mem_set_image] using n _ ⟨z, c, rfl⟩

theorem closure_input_of_inputs (l1 : Siegel2.coefficientNorm2) (minLie : F.MinimalLieDomainProperties) (hrZeroCond : hodgeCompatibilityStatement) (r1 : uniformImpliesSemisimpleData) : integralModelExistenceStatement := fun D g =>
  ⟨(Fintype.card (SymplecticIndex g)).factorial, fun y U ρ τ i u M M0 => by
  obtain ⟨_, z⟩ := r1 D g
  replace z := z y U ρ τ i u
  have b := u.re.2.2.2.1
  obtain ⟨N, hNPos, o⟩ := pow_bound_le_counting_bound u.re.1.1.2.1 ((minLie D U y).2 u.re.1).2.1 (fun x h => (b x h).2) u.im.1 u.im.2.2
  have m0 := (Fintype.card (SymplecticIndex g)).factorial_pos
  generalize (Fintype.card (SymplecticIndex g)).factorial = m at m0 o
  replace o : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ Submonoid.closure (integralGeneratorsAt U ρ i m l), (N : ℚ_[l]) • x ∈ padicIntMatrices l :=
    fun l _ => o _ (PadicInt.subring l)
  have L : ∀ l : ℕ, ∃ s : ℕ, ∀ [Fact l.Prime], ∀ x ∈ Submonoid.closure (integralGeneratorsAt U ρ i m l ∪ PrimeFieldClosure (integralGeneratorsAt U ρ i m l)), xs2 s x := fun l => by
    by_cases p : l.Prime
    swap
    · exact ⟨0, @fun h => (p h.1).elim⟩
    haveI := Fact.mk p
    obtain ⟨Λ, _, ε, e⟩ := exists_central_idempotent_decomposition (Algebra.adjoin ℚ_[l] (integralGeneratorsAt U ρ i m l))
    obtain ⟨_, _, d⟩ := z.dA
    obtain ⟨s, c, c1, c2⟩ := Nat.exists_eq_pow_mul_and_not_dvd hNPos.ne' l p.ne_one
    have c0 : c ≠ 0 := fun e => c1 (e ▸ dvd_zero l)
    obtain ⟨s, h⟩ := SameWeightHeightLe.degree_le_of_bounded_shear ⟨e, by rw [z.conj_mem_integralGenerators m l m0]; exact ⟨_, _, d.quarterMin⟩, s, fun x h => by
      have := smul_mem_integral (inv_natCast_mem_padicInt c1) (o l x h)
      rwa [c2, mul_comm, Nat.cast_mul, mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 c0), Nat.cast_pow,
        ← _root_.zpow_natCast] at this⟩
    exact ⟨s, @fun _ => h⟩
  choose s hs using L
  obtain ⟨B, B', hBounds, hSubmonoid, hClosure⟩ := exists_rational_conj_integral (fun l _ => Submonoid.closure (integralGeneratorsAt U ρ i m l ∪ {x ∈ PrimeFieldClosure (integralGeneratorsAt U ρ i m l) | l ∣ M}))
    (N := (∏ l ∈ M.divisors, l ^ s l) * N)
    (Nat.mul_pos (Finset.prod_pos fun l h => pow_pos (Nat.pos_of_mem_divisors h) _) hNPos) fun l _ x h => by
      by_cases d : l ∣ M
      · obtain ⟨c, e⟩ := (Finset.dvd_prod_of_mem (fun l => l ^ s l) (Nat.mem_divisors.2 ⟨d, M0.ne'⟩)).mul_right N
        rw [e, mul_comm, Nat.cast_mul, mul_smul, Nat.cast_pow, ← _root_.zpow_natCast]
        exact smul_mem_integral (natCast_mem _ c) (hs l x (Submonoid.closure_mono (Set.union_subset_union_right _ fun _ => And.left) h))
      rw [Nat.cast_mul, mul_smul]
      exact smul_mem_integral (natCast_mem _ _) (o l x (Submonoid.closure_mono (Set.union_subset subset_rfl fun _ a => (d a.2).elim) h))
  obtain ⟨E, e⟩ := exists_symplectic_embedding_integral hBounds hSubmonoid
  have c := (l1 g).1 τ u.re.2.1
  have p : pairConsistencyIndicator y U ρ i (J (Fin g) ℚ) (Siegel2.hcLe2 τ) := ⟨u.re.1, u.re.2.2.1, fun x h => ⟨(b x h).1, u.im.2.2 x h, (b x h).2⟩,
    ⟨u.im.1, u.im.2.1⟩, ⟨c.1, by rw [castMatrix_J]; exact c.2.2.1, fun x h => (hrZeroCond D g U ρ y τ u.re x h).2⟩, u.un, u.hcLe2⟩
  obtain ⟨τ', -, u'⟩ := p.exists_period E
  have q : ∀ (l : ℕ) [Fact l.Prime], integralGeneratorsAt U ((E.Ψ ℚ).toLinearMap ∘ₗ ρ) (E.Ψ ℚ i) m l = E.Ψ ℚ_[l] '' integralGeneratorsAt U ρ i m l :=
    fun l _ => generatorSet_map_algHom (E.Ψ ℚ) (E.Ψ ℚ_[l]) (E.map _) m (PadicInt.subring l)
  have sp : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ integralGeneratorsAt U ρ i m l, degree4 x = -x := fun l _ x h =>
    isInfSymplectic_iff_adjoint_eq_neg.1 (generatorSet_isInfinitesimallySymplectic u.im.2.1 (fun x h => (b x h).1) m (PadicInt.subring l) x h)
  refine ⟨_, τ', _, ⟨u', m0, fun l _ x h => ?_, fun l _ d x h => ?_⟩, fun r c => ⟨c.1, fun A h k t n => ?_⟩⟩
  · rw [q] at h
    obtain ⟨x, h, rfl⟩ := h
    have := hClosure l x (Submonoid.subset_closure (.inl h))
    exact e _ _ x this (by rw [← degree4, sp l x h, mul_neg, neg_mul]; exact neg_mem this)
  · rw [q] at h
    obtain ⟨x, a, rfl⟩ := exists_preimage_mem_closure _ (E.inj _) h
    exact e _ _ x (hClosure l x (Submonoid.subset_closure (.inr ⟨a, d⟩)))
      (hClosure l _ (Submonoid.subset_closure (.inr ⟨involution_mem_residue_closure (sp l) a, d⟩)))
  obtain ⟨A, a, rfl⟩ : ∃ a ∈ Algebra.adjoin ℚ (ρ '' U), E.Ψ ℚ a = A := by
    rw [← Subalgebra.mem_map, AlgHom.map_adjoin, Set.image_image]; exact h
  exact c.2 A a (fun x a => E.inj ℚ (by rw [map_mul, map_mul]; exact k x a)) t
    (AlgHom.spectrum_apply_subset (E.Ψ ℂ) (castRatMatrix ℂ A) (by rw [← E.map]; exact n))⟩

end PureShimura2.HasPermutationExpansion.DominatesLogIterates
