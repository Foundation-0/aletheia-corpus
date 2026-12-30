import Motives.AbelianVarieties.Shtukas.Statement.RepresentationHasShtuka
import Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Motives.AbelianVarieties.Shtukas.Shtuka.ChangeOfModulus
import Motives.AbelianVarieties.Shtukas.Galois.SmallIntegerTraces
import Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps

namespace ShtukaTheory.Shtuka
open Filter Weights.Statement
open ShtukaTheory.Statement (Spanned matrixOf GoodPrime FrobAt AtPrimes ShtukaOf)
open Weights.Field (toQ)

namespace ShtukaCorollaries
variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V]
  [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
  {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V} {C θ : ℝ}

theorem exists_rep (hρ : IsNumberFieldGaloisRepresentation ρ) (ss : ρ.IsSemisimpleRepresentation)
    (h : ∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) :
    ∃ (T : GalRep ℤ_[ℓ] (Spanned ρ)) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]), T.G = (toQ K).range ∧ ↑T.S = Galois.bad ρ ∧
      (∀ g, T.ρ (toQ K g) = matrixOf ρ g) ∧ (∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1) ∧
      ∀ I : Index, Small (fun _ : I => T) tr := by
  obtain ⟨D⟩ := Galois.nonempty_order hρ
  let f : D.O →ₐ[ℤ_[ℓ]] Module.End ℚ_[ℓ] V := .mk' D.ι fun c x => (D.ι_smul c x).trans (algebraMap_smul ℚ_[ℓ] c _)
  have r : f.range = Spanned ρ := by
    refine le_antisymm ?_ (Algebra.adjoin_le (by rintro _ ⟨g, rfl⟩; exact ⟨_, D.ι_rep g⟩))
    rintro _ ⟨x, rfl⟩
    have : Submodule.span ℤ_[ℓ] (.range D.rep) ≤ (Subalgebra.toSubmodule (Spanned ρ)).comap f.toLinearMap :=
      Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact Algebra.subset_adjoin ⟨g, (D.ι_rep g).symm⟩)
    exact this (D.span.ge (Submodule.mem_top (x := x)))
  let e : D.O ≃ₐ[ℤ_[ℓ]] Spanned ρ := (AlgEquiv.ofInjective f D.injective).trans (Subalgebra.equivOfEq _ _ r)
  let E : Galois.Order ℓ ρ :=
    { O := Spanned ρ
      free := .of_equiv e.toLinearEquiv
      finite := .equiv e.toLinearEquiv
      ι := (Spanned ρ).val
      injective := Subtype.val_injective
      ι_smul c x := (algebraMap_smul ℚ_[ℓ] c x.1).symm
      rep := e.toMonoidHom.comp D.rep
      ι_rep := D.ι_rep
      span := by
        have := congrArg (Submodule.map e.toLinearEquiv.toLinearMap) D.span
        rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
      continuous l := D.continuous (l ∘ₗ e.toLinearMap)
      finrank_le := e.toLinearEquiv.finrank_eq.ge.trans D.finrank_le }
  have hS := (Galois.finite_bad hρ).coe_toFinset
  exact ⟨E.galRep hS.ge, E.tr, E.galRep_G _, (congrArg _ (E.galRep_S _)).trans hS,
    fun g => (E.galRep_toQ _ g).trans (Subtype.ext (D.ι_rep g)), E.coe_tr, fun I => E.small _ I ss (h.mono fun _ h _ => h)⟩

end ShtukaCorollaries

theorem theoremD [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] (W : HeightedPlaceSystem) [W.HasShtukas] : ShtukaTheory.Statement.RepresentationHasShtuka W := by
  intro ℓ _ K _ _ V _ _ _ _ _ _ ρ C θ hρ ss hθ h
  obtain ⟨T, tr, hG, hS, hT, htr, small⟩ := ShtukaCorollaries.exists_rep hρ ss h
  refine ⟨tr, T.shtuka W, htr, fun I s hs => ?_⟩
  have hV := small I
  have := hV.finite
  have := hV.free
  have z := HeightedPlaceSystem.HasShtukas.zFacts (W := W) hV
  have st := standard_self hs
  have good p : GoodPrime ρ p ↔ p.Prime ∧ p ∉ T.S := by
    rw [← Finset.mem_coe, hS]
    simp only [Galois.bad, Set.mem_ofPred_eq, not_and, not_or, not_exists, not_le, not_not]
    exact ⟨fun g => ⟨g.1, fun _ => ⟨g.2, g.3, g.4⟩⟩, fun ⟨a, b⟩ => ⟨a, (b a).1, (b a).2.1, (b a).2.2⟩⟩
  have place {ω F} (f : FrobAt W ρ ω F) : GoodPlace W (fun _ : I => T) ω :=
    ⟨⟨f.good.mono fun _ g => g.1, f.good.mono fun _ g => ((good _).1 g).2, f.moderate⟩,
      f.frob.mono fun _ e => hG.ge ⟨_, e⟩⟩
  have primes {P} (k : ∀ p a, Good (fun _ : I => T) p → I.SizeLE (fun i => p i) a →
      HoldsAtPlacesOverPrimeSequence W (fun _ => T) p fun ω => ∀ F, FrobAt W ρ ω F → P a ω F) : AtPrimes W ρ I P := fun p a ha hp =>
    Eventually.mono (k p a ⟨hp.mono fun _ g => g.1, hp.mono fun _ g => ((good _).1 g).2, ha.moderate⟩ ha)
      fun _ k F f => k (place f).degOne F f
  refine ⟨z.low hs, fun m n t hm => z.scale hs (hm.cast (fun i => (mul_div_cancel_right₀ _ (hs i).ne').symm) rfl) n t,
    fun ω F Δ f => z.lattice Δ hs (place f), fun ω F j f => ?_, primes fun p a hp ha => ?_, fun Y l k => ?_,
    primes fun p a hp _ => .of_nearly ?_⟩
  · obtain ⟨a, b⟩ := z.frob j hs (place f) st.sizeLE
    exact ⟨a.of_eq (f.frob.mono fun i e => by simp only [GalRep.conj, ← e, ← map_pow, ← map_inv, hT]),
      b.of_eq (f.frob.mono fun i e => by simp only [GalRep.conj, ← e, ← map_pow, ← map_inv, hT])⟩
  · refine (Z_frob W hV hs hp ha hθ st ?_).mono fun ω v F f => v.of_eq (f.frob.mono fun i e => by rw [← e, hT])
    obtain ⟨B, hB⟩ := Galois.exists_finset_of_cofinite h
    refine ⟨max C (B.sup id + 1 : ℕ), .of_forall fun _ v hp le _ mem => ?_⟩
    obtain ⟨g, e⟩ := hG.le mem
    obtain ⟨u, hu, F⟩ := Galois.place_of_isFrob (e ▸ AlgebraicPrime.isFrob_frob hp)
    obtain ⟨t, ht, bound⟩ := hB u (fun m => by
      rw [Weights.Field.below_eq_of_placeNorm_eq hp hu] at m
      exact (Nat.lt_of_succ_le (Nat.cast_le.1 (le_of_max_le_right le))).not_ge (Finset.le_sup (f := id) m)) g F
    refine ⟨t, PadicInt.ext ?_, (hu ▸ bound).trans (by gcongr; exact le_max_left ..)⟩
    rw [← e, hT, htr, PadicInt.coe_intCast]
    exact ht
  · refine Equal.of_le (z.low hs).toIsLattice l.toIsLattice (Z_out hV hs l st (AtLarge.atWindow (.of_forall fun p hp ha => ?_)))
    refine ((HoldsAtPlacesOverPrimeSequence.goodPlace W hp).and (.of_nearly (k p 0 ha.negligible ((hp.prime.and hp.notMem).mono fun _ => (good _).2)))).mono
      fun ω ⟨⟨g, _⟩, k⟩ => ?_
    obtain ⟨F, hF⟩ := I.skolem (P := fun i F => toQ K F = W.frob (ω i)) (g.degOne.mono fun _ m => hG.le m)
    exact ((k F ⟨g.moderate, (g.prime.and g.notMem).mono fun _ => (good _).2, hF⟩).mono (by simp)).of_eq
      (hF.mono fun i e => by rw [← e, hT]; rfl)
  · filter_upwards [Z_tfae W hV hs hp st, nearly_isLattice (z.low hs) hs st p] with ω t l _ _
    refine ⟨(W.generic_finer _).bdd (Z_one W hV hs), fun x y a b hx hy => ?_, fun x a => t x a _ (.head _) _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
    exact ((((t x a _ (.head _) _ (.tail _ (.head _))).1 hx).comp hy (Fibre.isLattice_β _) l l).mono (add_comm ..).le).of_eq
      (.of_forall fun i => LinearMap.ext_ring (by simp))

end ShtukaTheory.Shtuka
