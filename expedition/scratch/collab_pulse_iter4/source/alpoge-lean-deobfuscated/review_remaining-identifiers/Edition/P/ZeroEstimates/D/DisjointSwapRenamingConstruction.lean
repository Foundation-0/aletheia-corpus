/- Reading edition
Proves finite union and locality-composition lemmas and constructs a family of renamings
realizing prescribed coordinate shifts with jointly nondegenerate reduced outputs and an
explicit disagreement probability bound.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup
public import P.ZeroEstimates.R.RecursiveDigitExpansion
public import P.ZeroEstimates.S.SimultaneousDigitShiftRenaming
public import P.ZeroEstimates.D.DigitShiftWrapProbability
public import P.ZeroEstimates.B.BoundedIdealResidueRepresentatives
public import P.ZeroEstimates.T.TopDigitTranslationInvariance
public import P.ZeroEstimates.T.TopDigitNondegeneracy
public import P.ZeroEstimates.A.ApproximateUniformityFromShifts
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

namespace DisjointSwapHelpers

theorem measure_exists_mem_finset_le_sum2 {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, prob (A k) := by
  unfold prob
  have h : {ω | ∃ k ∈ s, A k ω} = ⋃ k ∈ s, {ω | A k ω} := by
    ext ω
    simp
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le _ _

theorem loc_comp {Γ Δ : Type} {V : SampleDomain → Γ} (hV : Loc V) (f : Γ → Δ) : Loc fun ω => f (V ω) := by
  obtain ⟨I, hI⟩ := hV
  exact ⟨I, fun x y h => congrArg f (hI h)⟩

end DisjointSwapHelpers

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem exists_disjoint_support_swaps {N₀ : ℕ} [NeZero N₀] (hN₀ : Nat.Coprime N₀ G.q₀) {A : ℝ} (hA : 0 ≤ A)
    (hnorm : (Ideal.absNorm (Ideal.span {G.totalLift, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card D) :
    ∃ (g : ℕ → RenamingGroup) (Y : ℕ → SampleDomain → ResidueVector D N₀),
      (∀ j < G.N, (∀ k < G.n, rename2 (g j) (G.X k) = fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ∧
        rename2 (g j) G.Z = G.baseCondition3 j) ∧
      Uniform2 (fun ω (j : Fin G.N) => Y j ω) ∧
      ∀ j < G.N, prob (fun ω => rename2 (g j) (fun ω => coordReduce b N₀ (G.largeRecursionAtLevel 0 ω)) ω ≠ Y j ω) ≤
        (G.n : ℝ) / G.u + G.N * c ^ 2 * A * N₀ / G.M 0 := by
  have hg : ∀ j : ℕ, ∃ g : RenamingGroup, j < G.N →
      (∀ k < G.n, rename2 g (G.X k) = fun ω => shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ∧
        rename2 g G.Z = G.baseCondition3 j := by
    intro j
    by_cases hj : j < G.N
    · obtain ⟨g, hg⟩ := DisjointSwapHelpers.exists_rename_shift_and_closure G hj
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose g hg using hg
  obtain ⟨rep, hrep⟩ := DisjointSwapHelpers.exists_bounded_ideal_representatives G hN₀ hA hnorm
  have hc1 : (1 : ℝ) ≤ c := G.law.one_le
  have hFloorArgNonneg : (0 : ℝ) ≤ c * A * N₀ := by positivity
  set B : ℕ := ⌊c * A * N₀⌋₊ with hBDef
  have hRepBound : ∀ r, maxCoordAbs b (rep r) ≤ B := fun r => Nat.le_floor (hrep r).2.2
  set T : SampleDomain → (Fin G.N → ResidueVector D (G.M 0)) := fun ω j => DisjointSwapHelpers.top G j ω with hT
  have hloc : Loc T := by
    choose I hI using fun j : Fin G.N => (DisjointSwapHelpers.nondegenerate_top G j.2).1
    refine ⟨Finset.univ.biUnion I, fun x y h => funext fun j => hI j fun i hi => h i ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_coe.1 hi⟩)
  set κ : (Fin G.N → ResidueVector D (G.M 0)) → (Fin G.N → ResidueVector D N₀) := fun a j => coordReduce b N₀ (lift2 b (a j)) with hκ
  set τ : ℝ := G.N * (Fintype.card D * B / G.M 0) with hTauDef2
  set t : (Fin G.N → ResidueVector D N₀) → (Fin G.N → ResidueVector D (G.M 0)) := fun i j => coordReduce b (G.M 0) (rep (i j)) with htDef2
  have hBoundedCoord : ∀ (j : Fin G.N) (x : 𝓞 L), maxCoordAbs b x ≤ B →
      prob (fun ω => lift2 b (shiftByElement b (DisjointSwapHelpers.top G j ω) x) ≠ lift2 b (DisjointSwapHelpers.top G j ω) + x) ≤
        Fintype.card D * B / G.M 0 := by
    intro j x hx
    have hU := DisjointSwapHelpers.nondegenerate_top G j.2
    have hi : Indep (DisjointSwapHelpers.top G j) (fun _ : SampleDomain => x) :=
      (FiniteProbability.indep_const_unit hU.1).mono (fun _ _ h => h) (fun _ _ _ => rfl)
    exact prob_integerLift_shift_ne_le b hU hi (fun _ => hx)
  have hinv : ∀ (i : Fin G.N → ResidueVector D N₀) (S : Set ((Fin G.N → ResidueVector D (G.M 0)) × Unit)),
      prob (fun ω => (T ω, ()) ∈ S) = prob (fun ω => (((T ω, ()) : _ × Unit).1 + t i, ((T ω, ()) : _ × Unit).2) ∈ S) :=
    fun i S => DisjointSwapHelpers.top_translation_invariance G (t := fun j => rep (i j)) (fun j => (hrep _).1) {a | (a, ()) ∈ S}
  have hShiftMismatchLeTau : ∀ i : Fin G.N → ResidueVector D N₀,
      prob (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤ τ := by
    intro i
    have h1 : prob (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠ κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i) ≤
        prob (fun ω => ∃ j ∈ (Finset.univ : Finset (Fin G.N)),
          lift2 b (shiftByElement b (DisjointSwapHelpers.top G j ω) (rep (i j))) ≠ lift2 b (DisjointSwapHelpers.top G j ω) + rep (i j)) := by
      refine FiniteProbability.prob_mono fun ω hOmega => ?_
      by_contra hno
      push_neg at hno
      apply hOmega
      funext j
      show coordReduce b N₀ (lift2 b (shiftByElement b (DisjointSwapHelpers.top G j ω) (rep (i j)))) =
        coordReduce b N₀ (lift2 b (DisjointSwapHelpers.top G j ω)) + i j
      rw [hno j (Finset.mem_univ _), coordReduce_add, (hrep _).2.1]
    refine h1.trans ((DisjointSwapHelpers.measure_exists_mem_finset_le_sum2 _ _).trans ?_)
    calc ∑ j ∈ (Finset.univ : Finset (Fin G.N)), prob (fun ω =>
          lift2 b (shiftByElement b (DisjointSwapHelpers.top G j ω) (rep (i j))) ≠ lift2 b (DisjointSwapHelpers.top G j ω) + rep (i j))
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin G.N)), (Fintype.card D * B / G.M 0 : ℝ) :=
          Finset.sum_le_sum fun j _ => hBoundedCoord j _ (hRepBound _)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hτ : (∑ i, prob (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
      κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i)) / Fintype.card (Fin G.N → ResidueVector D N₀) ≤ τ := by
    have hpos : (0 : ℝ) < Fintype.card (Fin G.N → ResidueVector D N₀) := by exact_mod_cast Fintype.card_pos
    rw [div_le_iff₀ hpos]
    calc (∑ i, prob (fun ω => κ (((T ω, ()) : _ × Unit).1 + t i) ≠
          κ ((T ω, ()) : _ × Unit).1 + (Equiv.refl _) i))
        ≤ ∑ _i : Fin G.N → ResidueVector D N₀, τ := Finset.sum_le_sum fun i _ => hShiftMismatchLeTau i
      _ = τ * Fintype.card (Fin G.N → ResidueVector D N₀) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hShiftAux := abs_prob_sub_uniform_le_of_shift (fun ω => (T ω, ())) (DisjointSwapHelpers.loc_comp hloc fun a => (a, ())) t hinv κ
    (Equiv.refl _) hτ
  obtain ⟨E, hE, -, hEApprox⟩ := FiniteProbability.exists_fresh_conditional_samples (Z := fun _ : SampleDomain => ()) (V := fun ω => κ (T ω))
    (FiniteProbability.loc_const ()) (DisjointSwapHelpers.loc_comp hloc κ) (τ := τ) (by
      intro S
      have h := le_trans (le_abs_self _) (hShiftAux {p | (p.2, p.1) ∈ S})
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
      have e1 : prob (fun ω => ((), κ (T ω)) ∈ S) =
          prob (fun ω => (κ ((T ω, ()) : _ × Unit).1, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      have e2 : (∑ x : Fin G.N → ResidueVector D N₀, prob (fun ω => ((), x) ∈ S)) =
          ∑ x : Fin G.N → ResidueVector D N₀, prob (fun ω => (x, ((T ω, ()) : _ × Unit).2) ∈ {p | (p.2, p.1) ∈ S}) := rfl
      rw [e1, e2]
      linarith)
  refine ⟨g, fun j ω => if h : j < G.N then E ω ⟨j, h⟩ else 0, fun j hj => hg j hj, ?_, ?_⟩
  · convert hE using 1
    funext ω j
    simp only [dif_pos j.2]
  · intro j hj
    have hbound : prob (fun ω => rename2 (g j) (fun ω => coordReduce b N₀ (G.largeRecursionAtLevel 0 ω)) ω ≠
        (if h : j < G.N then E ω ⟨j, h⟩ else 0)) ≤
        prob (fun ω => ∃ k ∈ Finset.range G.n, lift2 b (shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ≠
          lift2 b (G.X k ω) + G.piSuffixProd k * lift2 b (G.modulus5 j ω)) + prob (fun ω => E ω ≠ κ (T ω)) := by
      refine FiniteProbability.event_measure_le_add_of_imp_or fun ω hW hC => ?_
      push_neg at hW hC
      rw [dif_pos hj, hC]
      have hX : ∀ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * lift2 b (G.X k ((g j).1.symm ω)) =
          (G.s : 𝓞 L) ^ k * lift2 b (G.X k ω) + (G.s : 𝓞 L) ^ k * G.piSuffixProd k * lift2 b (G.modulus5 j ω) := by
        intro k hk
        have h1 : G.X k ((g j).1.symm ω) = shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω)) :=
          congrFun ((hg j hj).1 k (Finset.mem_range.1 hk)) ω
        rw [h1, hW k hk]
        ring
      have hZSymmEq : G.Z ((g j).1.symm ω) = G.baseCondition3 j ω := congrFun (hg j hj).2 ω
      have hsum : DisjointSwapHelpers.lam G ((g j).1.symm ω) + (G.S : 𝓞 L) * lift2 b (G.Z ((g j).1.symm ω)) =
          DisjointSwapHelpers.lam G ω + G.totalLift * lift2 b (G.modulus5 j ω) + (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω) := by
        unfold DisjointSwapHelpers.lam
        rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, hZSymmEq]
        unfold ChainGluingData.totalLift
        rw [Finset.sum_mul]
      rw [not_ne_iff]
      show coordReduce b N₀ (G.largeRecursionAtLevel 0 ((g j).1.symm ω)) = coordReduce b N₀ (lift2 b (DisjointSwapHelpers.top G j ω))
      rw [DisjointSwapHelpers.initial_eq_lift_reduce_lam_add G, hsum]
      rfl
    refine hbound.trans (add_le_add ?_ ?_)
    · refine (DisjointSwapHelpers.measure_exists_mem_finset_le_sum2 _ _).trans ?_
      calc ∑ k ∈ Finset.range G.n, prob (fun ω => lift2 b (shiftByElement b (G.X k ω) (G.piSuffixProd k * lift2 b (G.modulus5 j ω))) ≠
            lift2 b (G.X k ω) + G.piSuffixProd k * lift2 b (G.modulus5 j ω))
          ≤ ∑ _k ∈ Finset.range G.n, 1 / (G.u : ℝ) :=
            Finset.sum_le_sum fun k hk => DisjointSwapHelpers.measure_integer_lift_shift_ne_add_le G hj (Finset.mem_range.1 hk)
        _ = (G.n : ℝ) / G.u := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    · refine hEApprox.trans ?_
      have hM : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
      have hd : (Fintype.card D : ℝ) ≤ c := G.law.card_le
      have hB : (B : ℝ) ≤ c * A * N₀ := Nat.floor_le hFloorArgNonneg
      have hCardDMulBLe : (Fintype.card D : ℝ) * B ≤ c ^ 2 * A * N₀ := by
        calc (Fintype.card D : ℝ) * B ≤ c * (c * A * N₀) :=
              mul_le_mul hd hB (Nat.cast_nonneg _) (by linarith)
          _ = c ^ 2 * A * N₀ := by ring
      calc τ = G.N * ((Fintype.card D : ℝ) * B) / G.M 0 := by rw [hTauDef2]; ring
        _ ≤ G.N * (c ^ 2 * A * N₀) / G.M 0 := by gcongr
        _ = G.N * c ^ 2 * A * N₀ / G.M 0 := by ring

end ChainGluingData
end ZeroEstimates.Field
