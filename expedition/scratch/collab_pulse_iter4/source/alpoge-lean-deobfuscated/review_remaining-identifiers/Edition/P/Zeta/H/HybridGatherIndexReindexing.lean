/- Reading edition
Rewrites the hybrid family gather at an active step or its successor as a box sum indexed
by the decomposed active, successor, and spectator index type.
-/

module

public import P.Zeta.A.AdjacentStepProfileDifferenceBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

theorem hybrid_sum_eq_reindexed_box_sum (F : E.DescentStepData) {k height4 : ℕ} (hk : k < F.r) (hLevelCases : height4 = k ∨ height4 = k + 1) :
    mixRows F height4 = coneSum Finset.univ fun α : Option (Spec k F.S.r ⊕ Unit) =>
      E.ℛ.evalOrZero (F.e (gatherIndex k F.S.r α)) (F.S.N (gatherIndex k F.S.r α)) (hybridCoordinate F height4 (gatherIndex k F.S.r α)) := by
  classical
  have hR : F.S.r = F.r := F.r_eq
  have hkLtR : k < F.S.r := by omega
  have hIdxLeR : height4 ≤ F.S.r := by rcases hLevelCases with rfl | rfl <;> omega
  let g : ℕ → E.w.W.M.F := fun n => E.ℛ.evalOrZero (F.e n) (F.S.N n) (hybridCoordinate F height4 n)
  let u : Fin (F.S.r + 1) → E.w.W.M.F := fun n => g n
  let idx : Fin height4 ⊕ Fin (F.S.r + 1 - height4) → ℕ := fun α =>
    Sum.elim (fun i : Fin height4 => (i : ℕ)) (fun i : Fin (F.S.r + 1 - height4) => height4 + (i : ℕ)) α
  let Γ : Fin height4 ⊕ Fin (F.S.r + 1 - height4) → Type := fun α => ResidueVector E.w.D (F.S.N (idx α))
  let Z : ∀ α, SampleDomain → Γ α := fun α => hybridCoordinate F height4 (idx α)
  have hU := F.X.nondegenerate_prefix_suffix height4 hIdxLeR
  have h1 := Locality.nondegenerate_comp_equiv hU (Equiv.prodAssoc _ _ _).symm
  have h2 := Locality.nondegenerate_fst_of_pair h1
  have hZNondeg2 : Uniform2 fun ω α => Z α ω := by
    have h3 := Locality.nondegenerate_comp_equiv h2 (Equiv.sumPiEquivProdPi Γ).symm
    convert h3 using 2 with ω
    funext α
    rcases α with i | i
    · have hi : (i : ℕ) < height4 := i.isLt
      show hybridCoordinate F height4 (i : ℕ) ω = F.X.X' (i : ℕ) ω
      simp [hybridCoordinate, hi]
    · have hi : ¬ height4 + (i : ℕ) < height4 := by omega
      show hybridCoordinate F height4 (height4 + (i : ℕ)) ω = F.X.X (height4 + (i : ℕ)) ω
      simp [hybridCoordinate, hi]
  obtain ⟨hZNondeg, hZSpec⟩ := nondegenerate_family_iff.mp hZNondeg2
  have hidx : ∀ α, idx α ≤ F.S.r := by
    intro α; rcases α with i | i
    · have := i.isLt; show (i : ℕ) ≤ F.S.r; omega
    · have := i.isLt; show height4 + (i : ℕ) ≤ F.S.r; omega
  have hIdxSpec : ∀ α, InFixedPolar (g (idx α)) ∧ Invariant2 (Z α) (g (idx α)) := by
    intro α
    have ht : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e (idx α)) :=
      ⟨le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, profile_on_grid F (idx α)⟩
    have ha : ZetaTheory.IsAdmissibleExtension E.w E.sc F.m' (F.S.N (idx α)) := F.adm _ (by have := hidx α; omega)
    exact ⟨E.ℛ.outputNode (Z α) ht ha (hZNondeg α), E.ℛ.fix (Z α) ht ha (hZNondeg α)⟩
  have : E.w.W.IsDense := E.w.toExt.isDense
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hZSpec hIdxSpec
  have hu : ∀ n, u n ∈ K := by
    intro n
    by_cases hn : (n : ℕ) < height4
    · exact hmem (.inl ⟨n, hn⟩)
    · obtain ⟨j, hj⟩ : ∃ j, (n : ℕ) = height4 + j := ⟨n - height4, by omega⟩
      have hj' : j < F.S.r + 1 - height4 := by have := n.isLt; omega
      have := hmem (.inr ⟨j, hj'⟩)
      simp only [u, hj]
      exact this
  have hF : ∀ t : Finset (Fin (F.S.r + 1)), MixedLift.HasCommonFlatCone t u := fun t => ⟨K, hK, fun i _ => hu i⟩
  have hcomp : ∀ {ι : Type} [DecidableEq ι] (e : ι → Fin (F.S.r + 1)) (s : Finset ι),
      (∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j) → coneSum s (fun i => u (e i)) = coneSum (s.image e) u := by
    intro ι _ e s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro he
      have hF' : MixedLift.HasCommonFlatCone (insert a s) (fun i => u (e i)) := ⟨K, hK, fun i _ => hu _⟩
      have hInjOnS : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j := fun i hi j hj => he i (by simp [hi]) j (by simp [hj])
      have hEaNotMemImage : e a ∉ s.image e := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro j hj hEjEqEa
        exact ha ((he j (by simp [hj]) a (by simp) hEjEqEa) ▸ hj)
      rw [hF'.insert2 ha, Finset.image_insert, (hF _).insert2 hEaNotMemImage, ih hInjOnS]
  have hL : mixRows F height4 = coneSum Finset.univ fun j : Fin F.S.r => u j.castSucc := rfl
  have hcs : ∀ i ∈ (Finset.univ : Finset (Fin F.S.r)), ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      Fin.castSucc i = Fin.castSucc j → i = j := fun i _ j _ h => Fin.castSucc_injective _ h
  have hImageCastSucc : (Finset.univ : Finset (Fin F.S.r)).image Fin.castSucc = Finset.univ.erase (Fin.last F.S.r) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨j, rfl⟩; exact Fin.castSucc_ne_last j
    · intro h; exact ⟨n.castPred h, Fin.castSucc_castPred n h⟩
  have hlast : u (Fin.last F.S.r) = 0 := by
    show E.ℛ.evalOrZero (F.e F.S.r) (F.S.N F.S.r) (hybridCoordinate F height4 F.S.r) = 0
    rw [profile_eq_zero_of_r_le F (by omega)]
    exact E.ℛ.zero _ _
  have hSumErase : coneSum Finset.univ u = coneSum (Finset.univ.erase (Fin.last F.S.r)) u := by
    rw [(hF _).erase (Finset.mem_univ (Fin.last F.S.r)), hlast, zero_box]
  let specIndex : Option (Spec k F.S.r ⊕ Unit) → Fin (F.S.r + 1) := fun α =>
    ⟨gatherIndex k F.S.r α, by have := reindex_le_depth F hk α; omega⟩
  have hPairwise : ∀ a ∈ (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))), ∀ b ∈ Finset.univ,
      specIndex a = specIndex b → a = b := by
    intro a _ b _ hab
    have h : gatherIndex k F.S.r a = gatherIndex k F.S.r b := congrArg Fin.val hab
    rcases a with _ | ((i | i) | ⟨⟩) <;> rcases b with _ | ((j | j) | ⟨⟩) <;> simp only [gatherIndex] at h <;>
      (try have := i.isLt) <;> (try have := j.isLt) <;>
      first | rfl | omega | (congr 2; congr 1; exact Fin.ext (by omega))
  have hImageUniv : (Finset.univ : Finset (Option (Spec k F.S.r ⊕ Unit))).image specIndex = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro n
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hn := n.isLt
    rcases lt_trichotomy (n : ℕ) k with h | h | h
    · exact ⟨some (.inl (.inl ⟨n, h⟩)), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext (by simp [specIndex, gatherIndex, h])⟩
    · by_cases h1 : (n : ℕ) = k + 1
      · exact ⟨some (.inr ()), Fin.ext (by simp [specIndex, gatherIndex, h1])⟩
      · exact ⟨some (.inl (.inr ⟨n - k - 2, by omega⟩)), Fin.ext (by simp [specIndex, gatherIndex]; omega)⟩
  show mixRows F height4 = coneSum Finset.univ fun α => u (specIndex α)
  rw [hcomp specIndex Finset.univ hPairwise, hImageUniv, hL, hcomp Fin.castSucc Finset.univ hcs, hImageCastSucc, ← hSumErase]

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
