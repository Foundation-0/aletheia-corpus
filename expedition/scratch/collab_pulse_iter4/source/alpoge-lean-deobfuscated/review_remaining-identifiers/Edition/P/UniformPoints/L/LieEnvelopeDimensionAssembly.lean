/- Reading edition
Proves that a weight bound grows monotonically with its size parameter and combines
supplement, power, vector and relation inputs to establish the Lie envelope dimension
condition and an algebraicity statement.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.I.IteratedBudgetAndValuationBounds
import P.AdditionalResults.D.DerivationKernelsAndConstancy

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.LieEnvelopeDimension.V
open IntermediateField GT BoundContext Set UniformBounds2 UniformBounds2.BoxReductionAssembly
open Fintype (card)
theorem isAut_unipotent_real (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (vec : UniformBounds2.derivationMatrixRigidity) (rankEmbeddings_of_tensorPow : UniformBounds2.ProductEmbeddingStructure) : UniformBounds2.forAllGenerators fun k Ω R _ _ _ _ _ r ψ => GeneralType2 Ω R → ∀ s ≥ r + 4, ForAllIndependentEmbeddings k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ hPsi gt s hs L _ _ _ _ ι hIndex
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨relZero, li, top⟩ := hPsi
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι hIndex
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (rankEmbeddings_of_tensorPow k Ω R fg ge r ψ ⟨relZero, li, top⟩ (Fin s) L ι hIndex).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, hSub, tb⟩ := exists_isTranscendenceBasis_subset2 _ top
  have htFinite : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := hSub h; ⟨(i, j), q.symm⟩
  have := htFinite.fintype
  choose u u' hu using fun a : t => hSub a.2
  obtain ⟨D, hD, -⟩ := (hDualDerivations Ω R fg t _ tb).1
  have hCoeEq : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := derivation_map_eq_zero_of_matrix_action ψ ⟨0, relZero⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (hCoeEq ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => ratio_scalar_descends δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, relZero⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (isDerivationAlong_comp (AlgHom.id Ω L) δ).kernelField2 := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (hIndex.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, hwBasis⟩ := exists_isTranscendenceBasis_subset2 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (hDualDerivations E L ⟨S, hS'⟩ w _ hwBasis).1
  refine hwBasis.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem sizeAtMost_mono2 (hHeightDomination : UniformPoints2.W.HeightDominationRules) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : UniformPoints2.V.BoundedAlgebraicPresentation k s z) (l : s ≤ s') : UniformPoints2.V.BoundedAlgebraicPresentation k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((hHeightDomination k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem lie_envelope_dimension_of_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (pow : UniformBounds2.GenericCompositumExists) (generalType_criterion_of_inputs : UniformBounds2.GeneralTypeOfHeightBounds) (general_type_pure_transcendental_descent : UniformBounds2.generalTypePureTranscendentalDescent) (rankEmbeddings_of_tensorPow : UniformBounds2.ProductEmbeddingStructure) (vec : UniformBounds2.derivationMatrixRigidity) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (hHeightDomination : UniformPoints2.W.HeightDominationRules) (width_rank_height_bound : UniformPoints2.V.WidthRankAndHeightBound) (rev : UniformPoints2.V.smallHeightChartExists)
    (bounded_integral_trace_projection : UniformPoints2.V.SizeBoundFiberDescent) : UniformPoints2.V.SubfieldExistenceFromGrowthBasis := by
  obtain ⟨fwdPart, d1, d2⟩ := width_rank_height_bound
  obtain ⟨UniformizationLift, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := bounded_integral_trace_projection
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hDSpec tb coordForm ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D hDSpec tb coordForm ge gt
  have := UniformBounds2.charZero_of_algebra k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ fwdPart (s + m) := (growthRate (derivation_space_properties_proof Ω R coordForm.fg κ y D coordForm m).1 bi.2.1 hψ).trans
    (d2 _ Ω R coordForm.fg κ y D coordForm (sizeAtMost_mono2 hHeightDomination (p2 s k Ω R τ κ t y D hDSpec tb coordForm ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin hDualDerivations rel pow generalType_criterion_of_inputs general_type_pure_transcendental_descent rankEmbeddings_of_tensorPow hDSpec tb coordForm.fg coordForm.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => UniformizationLift (CP (N * N) + CP (N * N) * fwdPart (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := UniformBounds2.charZero_of_algebra k F
      refine ⟨isAut_unipotent_real hDualDerivations pow vec rankEmbeddings_of_tensorPow F Ω R coordForm.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u hUBound hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D hDSpec tb coordForm ge gt (sizeAtMost_mono2 hHeightDomination sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : UniformPoints2.V.BoundedAlgebraicPresentation F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, UniformPoints2.W.Db F z (fwdPart (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (one_le_height7 _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (sizeAtMost_mono2 hHeightDomination s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, hIterTwoPowLe, hIterAckFive⟩, hIterAckSix⟩ := v2 (P + P * fwdPart (P + N)) F B _ z u (sizeAtMost_mono2 hHeightDomination s1 (Nat.le_add_right _ _)) hUBound
        (((hHeightDomination F B _ _ z u _ _).2.1 ((hHeightDomination F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (hUBound.1 (q.trans (map_zero _).symm)), a2, a3, hIterTwoPowLe, fun O o => ⟨hIterAckFive O o, hIterAckSix O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (le_iterate_growth _ hm _ _ _)) bi.1, pow_bound_le_counting_bound p1 d1 v1 cd hm m1 hr hi, h⟩
end UniformPoints2.LieEnvelopeDimension.V
