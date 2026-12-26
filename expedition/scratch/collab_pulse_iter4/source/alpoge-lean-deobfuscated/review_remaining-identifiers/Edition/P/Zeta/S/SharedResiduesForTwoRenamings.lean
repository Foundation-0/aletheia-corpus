/- Reading edition
Uses coordinate reduction and divisibility to construct two renamings whose top
coordinates approximately decompose into a shared residue and separate higher digits.
-/

module

public import P.Zeta.C.ChainTopDigitDecomposition

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZetaTheory.SharedResidueRenamings
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem repr_natCast_mul (N : ℕ) (y : 𝓞 L) (j : D) : b.repr ((N : 𝓞 L) * y) j = (N : ℤ) * b.repr y j := by
  rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]

theorem splitEquiv_apply_eq_coordReduce (G : ChainGluingData b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (a : ResidueVector D ((G.q₀ : ℕ) ^ G.n)) (h : ResidueVector D M') :
    ChainDigitDecomposition.copySumFactorEquiv G M' hM (a, h) =
      coordReduce b (G.M 0) (lift2 b a + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift2 b h) := by
  funext j
  rw [ChainDigitDecomposition.copySumFactorEquiv, TowerDigitHelpers.copySumMixedRadixEquiv_apply]
  have e : ((G.q₀ : ℕ) ^ G.n : 𝓞 L) = (((G.q₀ : ℕ) ^ G.n : ℕ) : 𝓞 L) := by push_cast; rfl
  simp only [coordReduce, e, map_add, Finsupp.add_apply, repr_natCast_mul, repr_integerLift]
  push_cast
  rfl

theorem splitEquiv_symm_fst_apply (G : ChainGluingData b c) (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)]
    (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (y : ResidueVector D (G.M 0)) (j : D) :
    ((ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm y).1 j =
      ZMod.castHom (hM ▸ dvd_mul_right _ _ : (G.q₀ : ℕ) ^ G.n ∣ G.M 0) _ (y j) := by
  set p := (ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm y
  have hy : y = ChainDigitDecomposition.copySumFactorEquiv G M' hM p := (Equiv.apply_symm_apply _ y).symm
  rw [hy, ChainDigitDecomposition.copySumFactorEquiv, TowerDigitHelpers.copySumMixedRadixEquiv_apply, map_natCast, Nat.cast_add, Nat.cast_mul,
    ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem exists_nat_multiple_eq_unitB (G : ChainGluingData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    ∃ B : ℕ, (G.q₀ : ℕ) ^ G.n ∣ B ∧ G.totalLift = (B : 𝓞 L) := by
  refine ⟨∑ k ∈ Finset.range G.n, G.s ^ k * (G.q₀ : ℕ) ^ (G.n - k), Finset.dvd_sum fun k hk => ?_, ?_⟩
  · have hk : k ≤ G.n := (Finset.mem_range.1 hk).le
    have h1 : (G.q₀ : ℕ) ^ k ∣ G.s ^ k := by
      rw [ChainGluingData.s, ← pow_mul]
      exact Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left k (by have := G.hECondition3; omega))
    have h2 : (G.q₀ : ℕ) ^ G.n = (G.q₀ : ℕ) ^ k * (G.q₀ : ℕ) ^ (G.n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2]
    exact mul_dvd_mul_right h1 _
  · unfold ChainGluingData.totalLift ChainGluingData.piSuffixProd
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hπ, Finset.prod_const, Nat.card_Ico]

theorem top_low_residue_eq_zero_stage (G : ChainGluingData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (M' : ℕ) [NeZero M']
    [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') (j : ℕ) (ω : SampleDomain) :
    ((ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G j ω)).1 =
      ((ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G 0 ω)).1 := by
  obtain ⟨B, hB, hbe⟩ := exists_nat_multiple_eq_unitB G hπ
  have hS : (G.q₀ : ℕ) ^ G.n ∣ G.S :=
    Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left G.n (by have := G.hECondition3; omega))
  have key : ∀ i : ℕ, ∀ d : D, ((ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G i ω)).1 d =
      ((b.repr (DisjointSwapHelpers.lam G ω) d : ℤ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
    intro i d
    rw [splitEquiv_symm_fst_apply]
    simp only [DisjointSwapHelpers.top, coordReduce, map_intCast, hbe, map_add, Finsupp.add_apply, repr_natCast_mul]
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 hB, (ZMod.natCast_eq_zero_iff _ _).2 hS]
    ring
  funext d
  rw [key j d, key 0 d]

theorem exists_two_renamings_shared_residue (G : ChainGluingData b c) (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (hN : G.N = 2) (hn : 0 < G.n)
    (M' : ℕ) [NeZero M'] [NeZero ((G.q₀ : ℕ) ^ G.n)] (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') :
    ∃ (g : ℕ → RenamingGroup) (E : SampleDomain → ResidueVector D ((G.q₀ : ℕ) ^ G.n)) (H : Fin 2 → SampleDomain → ResidueVector D M'),
      (∀ j < G.N, (∀ k < G.n, rename2 (g j) (G.X k) = fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ∧
        rename2 (g j) G.Z = G.baseCondition3 j) ∧
      Uniform2 (fun ω => (E ω, H 0 ω, H 1 ω, fun k : {k : Fin G.n // 1 ≤ k.1} => G.X k.1 ω)) ∧
      ∀ j : Fin 2, prob (fun ω => rename2 (g j.1) (fun ω => coordReduce b (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω ≠
        coordReduce b (G.M 0) (lift2 b (E ω) + ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift2 b (H j ω))) ≤
        2 * G.n * Fintype.card D / G.u := by
  classical
  have hg : ∀ j : ℕ, ∃ g : RenamingGroup, j < G.N →
      (∀ k < G.n, rename2 g (G.X k) = fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ∧
        rename2 g G.Z = G.baseCondition3 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := DisjointSwapHelpers.exists_rename_shift_and_closure G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  refine ⟨g, ChainDigitDecomposition.commonLowDigit G M' hM, fun j => ChainDigitDecomposition.topHighDigit G M' hM j.1,
    fun j hj => hg j hj, ChainDigitDecomposition.nondegenerate_replace_high_digits G hπ hN hn M' hM, ?_⟩
  intro j
  have hj : j.1 < G.N := by rw [hN]; exact j.2
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  have hd : (1 : ℝ) ≤ Fintype.card D := by
    have : Nonempty D := b.index_nonempty
    exact_mod_cast Fintype.card_pos
  calc prob (fun ω => rename2 (g j.1) (fun ω => coordReduce b (G.M 0) (G.largeRecursionAtLevel 0 ω)) ω ≠
        coordReduce b (G.M 0) (lift2 b (ChainDigitDecomposition.commonLowDigit G M' hM ω) +
          ((G.q₀ : ℕ) ^ G.n : 𝓞 L) * lift2 b (ChainDigitDecomposition.topHighDigit G M' hM j.1 ω)))
      ≤ prob (fun ω => ∃ k ∈ Finset.range G.n, lift2 b (shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j.1 ω))) ≠
          lift2 b (G.X k ω) + G.piSuffixProd k * lift2 b (G.modulus5 j.1 ω)) := by
        refine FiniteProbability.prob_mono fun ω hOmega => ?_
        by_contra hno
        push_neg at hno
        apply hOmega
        have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lift2 b (G.X k ((g j.1).1.symm ω)) =
            (G.s : 𝓞 L) ^ k * lift2 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.piSuffixProd k * lift2 b (G.modulus5 j.1 ω) := by
          intro k hk
          have h1 : G.X k ((g j.1).1.symm ω) = shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j.1 ω)) :=
            congrFun ((hg j.1 hj).1 k (Finset.mem_range.1 hk)) ω
          rw [h1, hno k hk]
          ring
        have hZSymmApply : G.Z ((g j.1).1.symm ω) = G.baseCondition3 j.1 ω := congrFun (hg j.1 hj).2 ω
        have hsum : DisjointSwapHelpers.lam G ((g j.1).1.symm ω) + (G.S : 𝓞 L) * lift2 b (G.Z ((g j.1).1.symm ω)) =
            DisjointSwapHelpers.lam G ω + G.totalLift * lift2 b (G.modulus5 j.1 ω) + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j.1 ω) := by
          unfold DisjointSwapHelpers.lam
          rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, hZSymmApply]
          unfold ChainGluingData.totalLift
          rw [Finset.sum_mul]
        show coordReduce b (G.M 0) (G.largeRecursionAtLevel 0 ((g j.1).1.symm ω)) = _
        rw [DisjointSwapHelpers.initial_eq_lift_reduce_lam_add G, coordReduce_integerLift, hsum, ← splitEquiv_apply_eq_coordReduce G M' hM]
        have hp : (ChainDigitDecomposition.commonLowDigit G M' hM ω, ChainDigitDecomposition.topHighDigit G M' hM j.1 ω) =
            (ChainDigitDecomposition.copySumFactorEquiv G M' hM).symm (DisjointSwapHelpers.top G j.1 ω) :=
          Prod.ext (top_low_residue_eq_zero_stage G hπ M' hM j.1 ω).symm rfl
        rw [hp, Equiv.apply_symm_apply]
        rfl
    _ ≤ ∑ k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
        (DisjointSwapHelpers.measure_exists_mem_finset_le_sum2 _ _).trans
          (Finset.sum_le_sum fun k hk => DisjointSwapHelpers.measure_integer_lift_shift_ne_add_le G hj (Finset.mem_range.1 hk))
    _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 2 * G.n * Fintype.card D / G.u := by
        rw [div_le_div_iff_of_pos_right hu]
        have : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
        nlinarith

end ZetaTheory.SharedResidueRenamings

end
