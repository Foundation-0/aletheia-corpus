/- Reading edition
Proves specialization integrality from the imported assumptions, using that elements
bounded at every place over a finitely generated derivation-stable subalgebra are integral
over it.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.D.DerivationsPreserveIntegrality
import P.AdditionalResults.A.AdaptedValuationTransport

noncomputable section

open Set IntermediateField UniformBounds2 DerivationHeights.Frame2.J
open Coordinates4 (Qbar)

namespace ProjectiveVarieties2.K

namespace SpecializationIntegrality2

theorem holomorphic (o : ImportedAssumptions) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
    (B : Subalgebra k L) [IsFractionRing B L] (fg : B.FG) (D : σ → Derivation k L L) (m : ℕ) (g : L)
    (hD : ∀ i, ∀ x ∈ B, D i x ∈ B) (hg : ∀ O, IsDiscreteValuationRingOver k O → (∀ x ∈ B, x ∈ O) → HasLogJacobianValuationBound D O m g 1) : IsIntegral B g := by
  refine ProjectiveVarieties2.DerivationIntegrality3.holomorphic B fg (o.patchAux k L B fg) g fun _ _ _ => o.mem_range_of_mem_all_dvr (integralClosure B L) L g fun O hOLe h => ?_
  obtain ⟨u, h1, h2⟩ := hg O ⟨hOLe, (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring B 0 (fun _ _ => isIntegral_zero) O h).1⟩ fun x hx =>
    (h x).2 ⟨⟨x, isIntegral_algebraMap (R := B) (x := ⟨x, hx⟩)⟩, 1, by simp, by simp⟩
  have j : map_log_jacobian_det D u ∈ O := by
    rw [map_log_jacobian_det, Matrix.det_apply']
    exact sum_mem fun τ _ => mul_mem (intCast_mem O _) (prod_mem fun i _ =>
      (ProjectiveVarieties2.DerivationIntegrality3.derivation_mem_valuationSubring B (D (τ i)) (o.holomorphicInput k L B fg _ (hD _)) O h).2 _ (h1 i))
  rw [one_mul] at h2
  exact (O.valuation_le_one_iff g).1 (h2.trans (pow_le_one' ((O.valuation_le_one_iff _).2 j) m))

theorem dropUnit {k R L T : Type} [Field k] [Field R] [Field L] [CommRing T] [Algebra k L] (B : Subalgebra k L)
    (Φ : T →+* L) (M : T →+* R) (j : Function.Injective Φ) (O : ValuationSubring R)
    (h : ∀ b ∈ B, ∃ w, Φ w = b ∧ M w ∈ O) (x : T) (i : IsIntegral B (Φ x)) : M x ∈ O := by
  let e : T ≃+* Φ.range := RingEquiv.ofBijective Φ.rangeRestrict
    ⟨fun a b h => j (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩
  let ρ : B →+* T := e.symm.toRingHom.comp ((algebraMap B L).codRestrict Φ.range fun b =>
    (h b b.2).imp fun _ t => t.1)
  have h1 : ∀ b, Φ (ρ b) = b := fun b => congrArg Subtype.val (e.apply_symm_apply _)
  have h2 : Φ.comp ρ = algebraMap B L := RingHom.ext h1
  obtain ⟨p, m, ev⟩ := i
  refine UniformBounds2.AdaptedValuationTransport.ScaledPrimitiveForm.int (f := M.comp ρ) (fun b => ?_) ⟨p, m, ?_⟩
  · obtain ⟨w, e1, e2⟩ := h b b.2
    rw [RingHom.comp_apply, j ((h1 b).trans e1.symm)]
    exact e2
  · rw [← h2, ← Polynomial.hom_eval₂, map_eq_zero_iff _ j] at ev
    rw [← Polynomial.hom_eval₂, ev, map_zero]

end SpecializationIntegrality2

theorem specialization_integrality_of_assumptions : ImportedAssumptions → SpecializationIntegrality := by
  intro o Ω R _ _ _ _ _ _ d r q t z D₀ y μ hMuSpec tb hTbBound ge _ _ l r' b ψ
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap Qbar R).injective
  have := fg_top_iff.1 hMuSpec
  have := fg_top_iff.1 hTbBound.fg
  have hFinGen : FinitelyGeneratedExtension Qbar R := fg_top_iff.2 (Algebra.EssFiniteType.comp Qbar Ω R)
  have bu : IsTranscendenceBasis Qbar (Sum.elim (algebraMap Ω R ∘ t) z) := by
    have := (tb.sumElim_comp hTbBound.tb).comp_equiv (Equiv.sumComm (Fin d) (Fin r))
    have e : Sum.elim (algebraMap Ω R ∘ t) z = Sum.elim z (algebraMap Ω R ∘ t) ∘ Equiv.sumComm (Fin d) (Fin r) :=
      funext fun x => by cases x <;> rfl
    rw [e]
    exact this
  obtain ⟨D', hD', -⟩ := (o.left_supplement_of_base Qbar R hFinGen _ _ bu).1
  obtain ⟨A, ⟨S, rfl⟩, fr, hT, δ, hδ⟩ := o.bounded_images_form_sublattice Qbar R (Fin d ⊕ Fin r) (range (algebraMap Ω R ∘ b) ∪ range y) D' hFinGen
    ((finite_range _).union (finite_range _))
  have hA : ∀ i, ∀ a ∈ Algebra.adjoin Qbar (S : Set R), D' i a ∈ Algebra.adjoin Qbar (S : Set R) := fun i a ha => by
    have h := (δ i ⟨a, ha⟩).2
    rw [hδ] at h
    exact h
  refine ⟨S.card, fun i => S.equivFin.symm i, fun m s L _ _ _ _ ι P a D F H O hOValid hb => ?_⟩
  have hS : ∀ x ∈ S, x ∈ O := fun x hx => by simpa using hb (S.equivFin ⟨x, hx⟩)
  obtain ⟨-, -, -, -, p2, -⟩ := o.pow.2 Ω R hTbBound.fg ge L (Fin (s + 1)) ι P
  let B := Algebra.adjoin Qbar (range fun p : Fin (s + 1) × S => ι p.1 p.2)
  have hB : ∀ i, ∀ x ∈ Algebra.adjoin Qbar (S : Set R), ι i x ∈ B := fun i x hx =>
    (Algebra.adjoin_le (S := B.comap ((ι i).restrictScalars Qbar)) fun w hw =>
      Algebra.subset_adjoin ⟨(i, ⟨w, hw⟩), rfl⟩) hx
  have top : adjoin Qbar (range fun p : Fin (s + 1) × S => ι p.1 p.2) = ⊤ := by
    set E := adjoin Qbar (range fun p : Fin (s + 1) × S => ι p.1 p.2)
    have c : ∀ i x, ι i x ∈ E := fun i x => by
      obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin Qbar (S : Set R)) x
      rw [map_div₀]
      exact div_mem (algebra_adjoin_le_adjoin _ _ (hB i _ u.2)) (algebra_adjoin_le_adjoin _ _ (hB i _ v.2))
    exact eq_top_iff.2 fun w _ => (P.1.ge.trans (iSup_le (a := E.toSubfield.toIntermediateField fun w =>
      (ι 0).commutes w ▸ c 0 _) fun i _ m => m.elim fun y w => w ▸ c i y)) (mem_top (x := w))
  have : IsFractionRing B L := IsFractionRing.of_field B L fun w => by
    obtain ⟨u, hu, v, hWitness, e⟩ := mem_adjoin_iff_div.1 (top.ge (mem_top (x := w)))
    exact ⟨⟨u, hu⟩, ⟨v, hWitness⟩, e⟩
  have := bu.isAlgebraic_field
  have hRestrictEq : ∀ i x, (ι i).restrictScalars Qbar (Sum.elim (algebraMap Ω R ∘ t) z x) =
      Z t z ι (Sum.map id (Prod.mk i) x) := fun i x => by
    cases x
    exacts [(ι i).commutes _, rfl]
  have hD : ∀ c, ∀ x ∈ B, D c x ∈ B := fun c x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨i, w⟩, rfl⟩ := hx
      have := chain_of_normal hD'.dual ((ι i).restrictScalars Qbar) (D c) w
      refine (show D c (ι i w) = _ from this) ▸ sum_mem fun x _ =>
        mul_mem ?_ (hB i _ (hA x _ (Algebra.subset_adjoin w.2)))
      rw [hRestrictEq, F.dual]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y hMax2 my hx hy => rw [Derivation.leibniz]; exact add_mem (mul_mem hMax2 hy) (mul_mem my hx)
  have int := SpecializationIntegrality2.holomorphic o B (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) D m _ hD fun O' hOLe2 h => H O' hOLe2
    (fun i => (ι 0).commutes (b i) ▸ h _ (hB 0 _ (hT (.inl ⟨i, rfl⟩)))) fun i j => h _ (hB i _ (hT (.inr ⟨j, rfl⟩)))
  obtain ⟨T, _, Φ, M, σ, j, s1, s2⟩ := UniformBounds2.AdaptedValuationTransport.ScaledPrimitiveForm.toTensor2 ι p2
  have := SpecializationIntegrality2.dropUnit B Φ M j O (fun x hx => ?_) (∑ J, σ 0 (algebraMap Ω R (a J)) * ∏ i, σ i (ψ (J i))) (by
    simpa only [map_sum, map_mul, map_prod, s1, AlgHom.commutes, Algebra.smul_def] using int)
  · simpa only [map_sum, map_mul, map_prod, s2, Algebra.smul_def] using this
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, w⟩, rfl⟩ := hx
    exact ⟨σ i w, s1 _ _, by rw [s2]; exact hS _ w.2⟩
  | algebraMap c =>
    exact ⟨σ 0 (algebraMap Qbar R c), (s1 _ _).trans (((ι 0).restrictScalars Qbar).commutes c), by rw [s2]; exact hOValid c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, hWitness⟩ := hy
    exact ⟨u + v, map_add _ _ _, by rw [map_add]; exact add_mem hu hWitness⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, hWitness⟩ := hy
    exact ⟨u * v, map_mul _ _ _, by rw [map_mul]; exact mul_mem hu hWitness⟩

end ProjectiveVarieties2.K
