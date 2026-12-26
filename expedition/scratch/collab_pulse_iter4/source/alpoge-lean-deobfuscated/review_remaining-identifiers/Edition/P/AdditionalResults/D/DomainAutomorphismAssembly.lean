/- Reading edition
Combines frame coordinate, power, vector and sampling rank embedding hypotheses to derive
the stated domain automorphism properties.
-/

import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria
import P.AdditionalResults.D.DerivationKernelsAndConstancy

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.BoxReductionAssembly
open IntermediateField Set
theorem isAut_unipotent_real (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (pow : UniformBounds2.GenericCompositumExists) (vec : UniformBounds2.derivationMatrixRigidity) (rankEmbeddings_of_tensorPow : UniformBounds2.ProductEmbeddingStructure) : UniformBounds2.EventuallyAlgebraicOverImage := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ hPsi gt
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  refine ⟨r + 4, fun s hs L _ _ _ _ ι hIota => ?_⟩
  obtain ⟨relZero, li, top⟩ := hPsi
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι hIota
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (rankEmbeddings_of_tensorPow k Ω R fg ge r ψ ⟨relZero, li, top⟩ (Fin s) L ι hIota).2.2 (by rw [Fintype.card_fin]; omega) e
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
    exact le (hIota.1.ge trivial)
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
end UniformBounds2.BoxReductionAssembly
