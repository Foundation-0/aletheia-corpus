/- Reading edition
Extracts period matrices from normalized uniformizations, reads Galois action on torsion
through a frame as a matrix congruence, and combines these to prove pairing compatibility
of uniformizations.
-/

import P.AdditionalResults.R.ReductionStepsForIsogenyBounds
import P.AdditionalResults.L.LatticeChangeAndWeilPairingRelations

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.PairingCompatibility
open Matrix PeriodLatticeRealization CategoryTheory AlgebraicGeometry

theorem exists_compatible_lattice_period_matrix {K : AbelianVarietyGalois.ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AbelianVarietyGalois.AlgNumbers →+* ℂ} (F : UniformizationData A e (AbelianVarietyGalois.dim A))
    {U : A.X.left.Opens} {t : Fin (AbelianVarietyGalois.dim A) → Γ(A.X.left, U)}
    {u : (Fin (AbelianVarietyGalois.dim A) → ℂ) →+ AbelianVarietyGalois.CoordinateFamily A (e.comp (algebraMap K _))} (x : AbelianVarietyGalois.IsNormalizedExponential t u) :
    ∃ P, IsLatticePeriodMatrix u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : Hypotheses.IsNormalizedExponential (X := diagonalEqualizer.stepFiber.model5 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : Hypotheses.IsNormalizedExponential (X := diagonalEqualizer.stepFiber.model5 A) F.parameter F.exp := ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  obtain ⟨T, h⟩ := exists_exponential_transition_matrix (A := diagonalEqualizer.stepFiber.model5 A) (e := e) a b
  obtain ⟨T', h'⟩ := exists_exponential_transition_matrix (A := diagonalEqualizer.stepFiber.model5 A) (e := e) b a
  exact ⟨_, right_independent_of_basis_change u F.exp h h' ⟨F.periodLattice4.2, F.kernel, F.periodLattice4.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem extendedGroupLaw {K : AbelianVarietyGalois.ComplexSubfield} {A : AbelianVarietyGalois.AbelianVariety3 K} {e : AbelianVarietyGalois.AlgNumbers →+* ℂ} {g : ℕ} (F : UniformizationData A e g)
    (s : AbelianVarietyGalois.absoluteGaloisGroup K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : symplecticIndex g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).schemeHom =
      AbelianVarietyGalois.specMap2 τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).schemeHom) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : symplecticIndex g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      AbelianVarietyGalois.CoordinateFamily.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (AbelianVarietyGalois.CoordinateFamily.map A (i := algebraMap K AbelianVarietyGalois.AlgNumbers) e rfl) :=
    Hypotheses.map_injective_of_field (diagonalEqualizer.stepFiber.model5 A) e rfl
  refine (F.torsionSmulIff s n m q).1 (inj (AbelianVarietyGalois.CoordinateFamily.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : AbelianVarietyGalois.AlgNumbers →+* AbelianVarietyGalois.AlgNumbers) = τ.comp e := RingHom.ext h
  show AbelianVarietyGalois.specMap2 e ≫ AbelianVarietyGalois.specMap2 (s.1 : AbelianVarietyGalois.AlgNumbers →+* AbelianVarietyGalois.AlgNumbers) ≫ P.schemeHom =
    AbelianVarietyGalois.specMap2 τ ≫ AbelianVarietyGalois.specMap2 e ≫ P.schemeHom
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end TorsionPoints2.P.PairingCompatibility

open TorsionPoints2.P.PairingCompatibility Matrix in
theorem TorsionPoints2.P.uniformizationPairingCompatible_of_galois_restriction (res : TorsionPoints2.CompatibleGaloisRestrictionExists) : TorsionPoints2.UniformizationPairingCompatible := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := exists_compatible_lattice_period_matrix F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ TorsionPoints2.FixingAutomorphisms (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine exists_root_of_pow_eq e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (pair2 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := extendedGroupLaw F (TorsionPoints2.toAbelianVarietyGaloisGroup (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
