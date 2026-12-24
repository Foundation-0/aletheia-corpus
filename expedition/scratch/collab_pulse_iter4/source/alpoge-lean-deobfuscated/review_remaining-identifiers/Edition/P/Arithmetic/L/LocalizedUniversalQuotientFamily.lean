/- Reading edition
Localizes the universal Witt evaluation at the denominator's leading coefficient, builds
the quotient family there, and shows evaluations factor through it whenever the
denominator's constant coefficient is a unit.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

namespace LocalizedUniversalFamily

variable {p : ℕ} {K : Type} [Field K]

theorem ev_map_algHom [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : CoordinateFamily p ι S) (Q : CoordPolynomial K dep) :
    ev K dep (CoordinateFamily.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [CoordinateFamily.map, WittVector.map_coeff]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : CoordinateFamily p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem truncate_wittEval_congr [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : CoordinateFamily p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (evalWittPolynomial p K z P) = WittVector.truncate n (evalWittPolynomial p K z' P) := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem map_wittEval [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : CoordinateFamily p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (evalWittPolynomial p K z P) = evalWittPolynomial p K (CoordinateFamily.map f.toRingHom z) P := by
  unfold evalWittPolynomial
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_X {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : CoordinateFamily p ι S) (v : CoordIndex dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_map_ev_genericWitt [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : CoordinateFamily p ι S) (l : ι) :
    WittVector.truncate n
        (CoordinateFamily.map (ev K (fun _ : ι => n) z).toRingHom (wittVariables p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, CoordinateFamily.map, WittVector.map_coeff, wittVariables, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_X _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def denCoeffZero : UniformCoordPolynomial K n α := (evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0

abbrev LocalizedRing : Type := Localization.Away (denCoeffZero p K n den)

def localizedUniversal : CoordinateFamily p α (LocalizedRing p K n den) :=
  CoordinateFamily.map (IsScalarTower.toAlgHom K (UniformCoordPolynomial K n α) (LocalizedRing p K n den)).toRingHom
    (wittVariables p (fun _ : α => n) K)

theorem universal_den_coeff_zero :
    (evalWittPolynomial p K (localizedUniversal p K n den) den).coeff 0 =
      algebraMap _ (LocalizedRing p K n den) (denCoeffZero p K n den) := by
  rw [localizedUniversal, ← map_wittEval, WittVector.map_coeff]
  rfl

def denUnit [CharP (LocalizedRing p K n den) p] : (WittVector p (LocalizedRing p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (denCoeffZero p K n den)).unit)
    (A := evalWittPolynomial p K (localizedUniversal p K n den) den) (by
      rw [universal_den_coeff_zero, IsUnit.unit_spec])

def localizedQuotientFamily [CharP (LocalizedRing p K n den) p] : CoordinateFamily p (α ⊕ β) (LocalizedRing p K n den) :=
  Sum.elim (localizedUniversal p K n den) fun l =>
    ↑(denUnit p K n den)⁻¹ * evalWittPolynomial p K (localizedUniversal p K n den) (num l)

theorem ev_denCoeffZero (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S) :
    ev K (fun _ : α => n) x (denCoeffZero p K n den) = (evalWittPolynomial p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (truncate_wittEval_congr n _ x (truncate_map_ev_genericWitt (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← map_wittEval, WittVector.map_coeff]
  rfl

def localizedLift (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S)
    (h : IsUnit ((evalWittPolynomial p K x den).coeff 0)) : LocalizedRing p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (denCoeffZero p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, ev_denCoeffZero p K n den hn]
    exact h.pow k)

theorem localizedLift_algebraMap (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : CoordinateFamily p α S)
    (h : IsUnit ((evalWittPolynomial p K x den).coeff 0)) (r : UniformCoordPolynomial K n α) :
    localizedLift p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [localizedLift, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem ev_eq_lift_quotient [CharP (LocalizedRing p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : CoordinateFamily p (α ⊕ β) S) (h : IsUnit ((evalWittPolynomial p K (x ∘ .inl) den).coeff 0))
    (hEvalRel : ∀ l, evalWittPolynomial p K (x ∘ .inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ .inl) (num l))
    (A : UniformCoordPolynomial K n (α ⊕ β)) :
    ev K _ x A = localizedLift p K n den hn (x ∘ .inl) h (ev K _ (localizedQuotientFamily p K n den num) A) := by
  set ψ := localizedLift p K n den hn (x ∘ .inl) h
  have hTruncateEq : ∀ a, WittVector.truncate n (CoordinateFamily.map ψ.toRingHom (localizedUniversal p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : CoordinateFamily.map ψ.toRingHom (localizedUniversal p K n den) a =
        CoordinateFamily.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (wittVariables p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [CoordinateFamily.map, localizedUniversal, WittVector.map_coeff]
      exact localizedLift_algebraMap p K n den hn _ h _
    rw [e, truncate_map_ev_genericWitt]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (evalWittPolynomial p K (localizedUniversal p K n den) P)) =
      WittVector.truncate n (evalWittPolynomial p K (x ∘ .inl) P) := fun P => by
    rw [map_wittEval]
    exact truncate_wittEval_congr n _ _ hTruncateEq P
  have key : ∀ l, WittVector.truncate n (CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact hTruncateEq a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(denUnit p K n den)⁻¹) *
          WittVector.truncate n (evalWittPolynomial p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(denUnit p K n den) : WittVector p (LocalizedRing p K n den)) =
            evalWittPolynomial p K (localizedUniversal p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(denUnit p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (evalWittPolynomial p K (localizedUniversal p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← hEvalRel l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← ev_map_algHom, ev_eq_of_truncate_eq n x (CoordinateFamily.map ψ.toRingHom (localizedQuotientFamily p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem quotient_family_factors : VanishingAtPolesCriterion := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 hEvalRel hA
  have hu : IsUnit ((evalWittPolynomial p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (LocalizedRing p K n den) :=
    (localizedLift p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (LocalizedRing p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have hEvZero : ev K _ (localizedQuotientFamily p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (denCoeffZero p K n den))
      (ev K _ (localizedQuotientFamily p K n den num) A)
    have h1 := congrArg (localizedLift p K n den hn _ hu) hrm
    rw [map_mul, ← ev_eq_lift_quotient p K n den num hn x hu hEvalRel A, hA, zero_mul, localizedLift_algebraMap] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' hXNe hXSpec
  rw [ev_eq_lift_quotient p K n den num hn x' (isUnit_iff_ne_zero.mpr hXNe) hXSpec A, hEvZero, map_zero]

end LocalizedUniversalFamily

open LocalizedUniversalFamily in
theorem localized_universal_holds : LocalizedUniversalFamily := fun _ => quotient_family_factors

end ArithmeticCore.FixedDegree2
