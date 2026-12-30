module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.Vojta.Taylor.RootLift

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)
open AbcFoundations.JetTheory (Kb)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

private theorem comp_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalAt c x) = evalAt (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalAt]
  · intro i; cases i <;> simp [evalAt]

private theorem map_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_evalAt]; rfl

private theorem map_evalRoot (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalRoot c x Θ a) = evalRoot (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalRoot, Polynomial.hom_eval₂, comp_evalAt]

private theorem satisfies_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : Satisfies I c) : Satisfies I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

private theorem isPoint_comp {Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : Taylor.IsPoint 𝓜 c T Θ v) :
    Taylor.IsPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_evalAt]; exact h1.map φ, by rw [← map_evalRoot, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_evalAt, ← map_evalRoot, ← map_mul, h3 f]

end General

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem verschiebung_iterate_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

private theorem coeff_zero_frobenius_iterate [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

private theorem eq_zero_of_mul_eq_zero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, verschiebung_iterate_mul]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, coeff_zero_frobenius_iterate, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

private theorem root_unique [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

private theorem isUnit_of_isUnit_coeff_zero [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

private theorem charP_of_ringHom {A : Type} [CommRing A] [Nontrivial A] (f : Kb p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

end Witt

section Fibre
variable {C : Type} [CommRing C] (g : Polynomial C)

private def toFraction : AdjoinRoot g →+* AdjoinRoot (g.map (algebraMap C (FractionRing C))) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (algebraMap C (FractionRing C))) (AdjoinRoot.root _) (by
    rw [← Polynomial.eval₂_map, AdjoinRoot.eval₂_root])

private theorem toFraction_of (a : C) :
    toFraction g (AdjoinRoot.of g a) = AdjoinRoot.of _ (algebraMap C (FractionRing C) a) :=
  AdjoinRoot.lift_of _

private theorem toFraction_injective (hg : g.Monic) : Function.Injective (toFraction g) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective z
  have e : toFraction g (AdjoinRoot.mk g a) =
      AdjoinRoot.mk _ (a.map (algebraMap C (FractionRing C))) := by
    rw [toFraction, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
  rw [e, AdjoinRoot.mk_eq_zero] at hz
  have hm : (a %ₘ g).map (algebraMap C (FractionRing C)) = 0 := by
    rw [Polynomial.map_modByMonic (algebraMap C (FractionRing C)) hg]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hg.map _)).mpr hz
  have hm' : a %ₘ g = 0 :=
    Polynomial.map_injective _ (IsFractionRing.injective C (FractionRing C))
      (by rw [hm, Polynomial.map_zero])
  exact AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd hg).mp hm')

private theorem isReduced_adjoinRoot {K : Type} [Field K] {h : Polynomial K} (hs : h.Separable) :
    IsReduced (AdjoinRoot h) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
  rw [AdjoinRoot.mk_eq_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [pow_zero] at hm
    exact hm.trans (one_dvd b)
  · exact (hs.squarefree.dvd_pow_iff_dvd hm0.ne').mp hm

end Fibre

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : Model γ s Φ B) (c : γ → WittVector p (Kb p))

private abbrev CoordRing (p s : ℕ) [Fact p.Prime] (η : Type) : Type :=
  MvPolynomial ((Fin s ⊕ η) × ℕ) (Kb p)

private def baseParams : γ → CoordRing p s η := fun g => C ((c g).coeff 0)

private def baseCoords (p s : ℕ) [Fact p.Prime] : Fin s → CoordRing p s η :=
  fun i => X (Sum.inl i, 0)

private def baseDenom : CoordRing p s η :=
  evalAt (baseParams η (s := s) c) (baseCoords η p s) 𝓜.dl * ∏ j : η, X (Sum.inr j, 0)

private abbrev LocRing : Type := Localization.Away (baseDenom η 𝓜 c)

private def rootEquation : Polynomial (LocRing η 𝓜 c) :=
  𝓜.W.map ((algebraMap (CoordRing p s η) (LocRing η 𝓜 c)).comp
    (evalAt (baseParams η c) (baseCoords η p s)))

private abbrev JetRing : Type := AdjoinRoot (rootEquation η 𝓜 c)

private def toJet : CoordRing p s η →+* JetRing η 𝓜 c :=
  (AdjoinRoot.of (rootEquation η 𝓜 c)).comp (algebraMap (CoordRing p s η) (LocRing η 𝓜 c))

private def univParams : γ → WittVector p (JetRing η 𝓜 c) :=
  fun g => WittVector.map ((toJet η 𝓜 c).comp C) (c g)

private def univCoords : Fin s → WittVector p (JetRing η 𝓜 c) :=
  fun i => WittVector.mk p fun j => toJet η 𝓜 c (X (Sum.inl i, j))

private theorem eval₂_rootEquation {S : Type} [CommRing S] (μ : LocRing η 𝓜 c →+* S) (x : S) :
    (rootEquation η 𝓜 c).eval₂ μ x =
      evalRoot ((μ.comp (algebraMap (CoordRing p s η) (LocRing η 𝓜 c))) ∘ baseParams η c)
        ((μ.comp (algebraMap (CoordRing p s η) (LocRing η 𝓜 c))) ∘ baseCoords η p s) x 𝓜.W := by
  unfold rootEquation evalRoot
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_evalAt]

private theorem evalRoot_root :
    evalRoot (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s)
      (AdjoinRoot.root (rootEquation η 𝓜 c)) 𝓜.W = 0 := by
  have := eval₂_rootEquation η 𝓜 c (AdjoinRoot.of (rootEquation η 𝓜 c))
    (AdjoinRoot.root (rootEquation η 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

private theorem isUnit_toJet_denom : IsUnit (toJet η 𝓜 c (baseDenom η 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (baseDenom η 𝓜 c)).map (AdjoinRoot.of _)

private theorem isUnit_toJet_denominator :
    IsUnit (toJet η 𝓜 c (evalAt (baseParams η (s := s) c) (baseCoords η p s) 𝓜.dl)) := by
  have h : IsUnit (toJet η 𝓜 c (evalAt (baseParams η (s := s) c) (baseCoords η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnit_toJet_denom η 𝓜 c
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private theorem isUnit_toJet_unit (j : η) : IsUnit (toJet η 𝓜 c (X (Sum.inr j, 0))) := by
  have h : IsUnit (toJet η 𝓜 c (evalAt (baseParams η (s := s) c) (baseCoords η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0))) := isUnit_toJet_denom η 𝓜 c
  rw [map_mul, map_prod] at h
  exact IsUnit.prod_univ_iff.mp (isUnit_of_mul_isUnit_right h) j

private theorem satisfies_toJet {I : Ideal (MvPolynomial γ ℤ)} (hc : Satisfies I c) :
    Satisfies I (toJet η 𝓜 c ∘ baseParams η (s := s) c) :=
  satisfies_comp ((toJet η 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

private theorem isUnit_derivative {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) :
    IsUnit (evalRoot (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s)
      (AdjoinRoot.root (rootEquation η 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd :
      IsUnit (evalAt (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s) 𝓜.dl) := by
    rw [← map_evalAt]; exact isUnit_toJet_denominator η 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalRoot (toJet η 𝓜 c ∘ baseParams η c)
    (toJet η 𝓜 c ∘ baseCoords η p s) (AdjoinRoot.root _) (𝓜.el f)) (satisfies_toJet η 𝓜 c hc) hd
    (evalRoot_root η 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

private theorem separable_rootEquation {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) : (rootEquation η 𝓜 c).Separable := by
  have h := isUnit_derivative η 𝓜 c hM hc
  have e : evalRoot (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s)
      (AdjoinRoot.root (rootEquation η 𝓜 c)) (Polynomial.derivative 𝓜.W) =
        AdjoinRoot.mk _ (Polynomial.derivative (rootEquation η 𝓜 c)) := by
    have hd : Polynomial.derivative (rootEquation η 𝓜 c) = (Polynomial.derivative 𝓜.W).map
        ((algebraMap (CoordRing p s η) (LocRing η 𝓜 c)).comp
          (evalAt (baseParams η c) (baseCoords η p s))) :=
      Polynomial.derivative_map _ _
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, AdjoinRoot.algebraMap_eq, hd,
      Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_evalAt]
    rfl
  rw [e] at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot (rootEquation η 𝓜 c))
  have h1 : AdjoinRoot.mk (rootEquation η 𝓜 c) (Polynomial.derivative (rootEquation η 𝓜 c) * b) =
      AdjoinRoot.mk _ 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_mk.mp h1
  exact ⟨-q, b, by linear_combination hq⟩

private theorem constantCoeff_univParams :
    WittVector.constantCoeff ∘ univParams η 𝓜 c = toJet η 𝓜 c ∘ baseParams η c := by
  funext g; simp [univParams, baseParams, WittVector.map_coeff]

private theorem constantCoeff_univCoords :
    WittVector.constantCoeff ∘ univCoords η 𝓜 c = toJet η 𝓜 c ∘ baseCoords η p s := by
  funext i; simp [univCoords, baseCoords]

private theorem exists_isPoint_univ {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) [Nontrivial (JetRing η 𝓜 c)] :
    ∃ (Θ : WittVector p (JetRing η 𝓜 c)) (v : Φ → WittVector p (JetRing η 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (rootEquation η 𝓜 c) ∧
      Taylor.IsPoint 𝓜 (univParams η 𝓜 c) (univCoords η 𝓜 c) Θ v := by
  have : CharP (JetRing η 𝓜 c) p := charP_of_ringHom ((toJet η 𝓜 c).comp C)
  have hroot : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (JetRing η 𝓜 c)),
      (evalRoot (univParams η 𝓜 c) (univCoords η 𝓜 c) θ a).coeff 0 =
        evalRoot (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s) (θ.coeff 0) a := by
    intro a θ
    have := map_evalRoot WittVector.constantCoeff (univParams η 𝓜 c) (univCoords η 𝓜 c) θ a
    rw [constantCoeff_univParams, constantCoeff_univCoords] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evalAt (univParams η 𝓜 c) (univCoords η 𝓜 c) f).coeff 0 =
        evalAt (toJet η 𝓜 c ∘ baseParams η c) (toJet η 𝓜 c ∘ baseCoords η p s) f := by
    intro f
    have := map_evalAt WittVector.constantCoeff (univParams η 𝓜 c) (univCoords η 𝓜 c) f
    rw [constantCoeff_univParams, constantCoeff_univCoords] at this
    exact this
  obtain ⟨Θ, hΘ, hΘ0⟩ := Taylor.RootLift.rootLift p (JetRing η 𝓜 c) 1
    (𝓜.W.map (evalAt (univParams η 𝓜 c) (univCoords η 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (rootEquation η 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := hroot 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (rootEquation η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalRoot_root] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := hroot (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (rootEquation η 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnit_derivative η 𝓜 c hM hc))
  have hdl : IsUnit (evalAt (univParams η 𝓜 c) (univCoords η 𝓜 c) 𝓜.dl) := by
    apply isUnit_of_isUnit_coeff_zero
    rw [hat, ← map_evalAt]
    exact isUnit_toJet_denominator η 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalRoot (univParams η 𝓜 c) (univCoords η 𝓜 c) Θ (𝓜.el f),
    (hΘ0 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private theorem exists_univUnits [Nontrivial (JetRing η 𝓜 c)] :
    ∃ u : η → (WittVector p (JetRing η 𝓜 c))ˣ,
      ∀ j k, (u j : WittVector p (JetRing η 𝓜 c)).coeff k = toJet η 𝓜 c (X (Sum.inr j, k)) := by
  have : CharP (JetRing η 𝓜 c) p := charP_of_ringHom ((toJet η 𝓜 c).comp C)
  refine ⟨fun j => (isUnit_of_isUnit_coeff_zero
    (x := WittVector.mk p fun k => toJet η 𝓜 c (X (Sum.inr j, k)))
    (by rw [WittVector.coeff_mk]; exact isUnit_toJet_unit η 𝓜 c j)).unit, fun j k => ?_⟩
  rw [IsUnit.unit_spec, WittVector.coeff_mk]

end Universal

section Point
variable {p : ℕ} [Fact p.Prime] {Φ η : Type}

private theorem ev_comp {ι S S' : Type} [CommRing S] [CommRing S'] [Algebra (Kb p) S'] {dep : ι → ℕ}
    (f : Kb p →+* S) (φ : S →+* S') (hf : algebraMap (Kb p) S' = φ.comp f) (z : Pt p ι S)
    (Q : O (Kb p) dep) :
    ev (Kb p) dep (fun l => WittVector.map φ (z l)) Q =
      φ (eval₂ f (fun w => (z w.1.1).coeff w.1.2) Q) := by
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  simp [ev, MvPolynomial.aeval_def, WittVector.map_coeff, Function.comp_def]

private theorem map_unitsPoint {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (v : Pt p Φ A) (u : η → (WittVector p A)ˣ) :
    (fun l => WittVector.map φ (Sum.elim v (Sum.elim (fun j => (u j : WittVector p A))
      fun j => ((u j)⁻¹ : (WittVector p A)ˣ)) l)) =
    Sum.elim (fun f => WittVector.map φ (v f))
      (Sum.elim (fun j => (Units.map (WittVector.map φ).toMonoidHom (u j) : WittVector p A'))
        fun j => ((Units.map (WittVector.map φ).toMonoidHom (u j))⁻¹ : (WittVector p A')ˣ)) := by
  funext l
  rcases l with f | j | j <;> simp

end Point

section Generic
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} (η : Type) [Fintype η] {s : ℕ}
  (𝓜 : Model γ s Φ Unit) (c : γ → WittVector p (Kb p))

private theorem exists_genericField {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) {z : JetRing η 𝓜 c} (hz : z ≠ 0) :
    ∃ (F : Type) (_ : Field F) (ψ : JetRing η 𝓜 c →+* F),
      Function.Injective (ψ.comp (toJet η 𝓜 c)) ∧ ψ z ≠ 0 := by
  have hd : baseDenom η 𝓜 c ≠ 0 := by
    intro h
    have hsub : Subsingleton (LocRing η 𝓜 c) :=
      IsLocalization.subsingleton (M := Submonoid.powers (baseDenom η 𝓜 c)) ⟨1, by simp [h]⟩
    apply hz
    have h10 : (1 : JetRing η 𝓜 c) = 0 := by
      rw [← map_one (AdjoinRoot.of (rootEquation η 𝓜 c)),
        ← map_zero (AdjoinRoot.of (rootEquation η 𝓜 c)), Subsingleton.elim (1 : LocRing η 𝓜 c) 0]
    rw [← mul_one z, h10, mul_zero]
  have : IsDomain (LocRing η 𝓜 c) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  have hρ := toFraction_injective (rootEquation η 𝓜 c) (𝓜.monic.1.map _)
  have hred := isReduced_adjoinRoot
    (h := (rootEquation η 𝓜 c).map (algebraMap _ (FractionRing (LocRing η 𝓜 c))))
    (separable_rootEquation η 𝓜 c hM hc).map
  have hz' : toFraction (rootEquation η 𝓜 c) z ≠ 0 := fun h =>
    hz (hρ (h.trans (map_zero _).symm))
  obtain ⟨Q, hQ, hzQ⟩ : ∃ Q : Ideal (AdjoinRoot ((rootEquation η 𝓜 c).map
      (algebraMap _ (FractionRing (LocRing η 𝓜 c))))), Q.IsPrime ∧
        toFraction (rootEquation η 𝓜 c) z ∉ Q := by
    by_contra h
    push Not at h
    have hn : toFraction (rootEquation η 𝓜 c) z ∈ nilradical _ := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun Q hQ => h Q hQ
    exact hz' (hred.eq_zero _ (mem_nilradical.mp hn))
  let L := AdjoinRoot ((rootEquation η 𝓜 c).map (algebraMap _ (FractionRing (LocRing η 𝓜 c))))
  let κ : L →+* FractionRing (L ⧸ Q) :=
    (algebraMap (L ⧸ Q) (FractionRing (L ⧸ Q))).comp (Ideal.Quotient.mk Q)
  refine ⟨FractionRing (L ⧸ Q), inferInstance, κ.comp (toFraction (rootEquation η 𝓜 c)), ?_, ?_⟩
  · have e : ∀ a, (κ.comp (toFraction (rootEquation η 𝓜 c))).comp (toJet η 𝓜 c) a =
        (κ.comp (AdjoinRoot.of _)) (algebraMap (LocRing η 𝓜 c) (FractionRing (LocRing η 𝓜 c))
          (algebraMap (CoordRing p s η) (LocRing η 𝓜 c) a)) := fun a => by
      simp only [toJet, RingHom.comp_apply]
      exact congrArg κ (toFraction_of _ _)
    intro a b h
    rw [e, e] at h
    exact IsLocalization.injective (M := Submonoid.powers (baseDenom η 𝓜 c)) (LocRing η 𝓜 c)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      (IsFractionRing.injective (LocRing η 𝓜 c) (FractionRing (LocRing η 𝓜 c))
        ((κ.comp (AdjoinRoot.of _)).injective h))
  · intro h
    apply hzQ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact IsFractionRing.injective (L ⧸ Q) (FractionRing (L ⧸ Q)) (h.trans (map_zero _).symm)

private theorem map_universal_eq_zero {n : ℕ} (P : Jet (Kb p) n (Φ ⊕ η ⊕ η))
    (hgen : ∀ (Ω : Type) [Field Ω] [Algebra (Kb p) Ω] T Θ (v : Pt p Φ Ω)
      (u : η → (WittVector p Ω)ˣ), WittPoint 𝓜 p c T Θ v →
      Function.Injective (ev (Kb p) (fun _ : Fin s => n) T) →
      ev (Kb p) _ (Sum.elim v (Sum.elim (fun j => u j)
        fun j => ((u j)⁻¹ : (WittVector p Ω)ˣ))) P = 0)
    {ΘU : WittVector p (JetRing η 𝓜 c)} {vU : Φ → WittVector p (JetRing η 𝓜 c)}
    (hU : Taylor.IsPoint 𝓜 (univParams η 𝓜 c) (univCoords η 𝓜 c) ΘU vU)
    (uU : η → (WittVector p (JetRing η 𝓜 c))ˣ) {F : Type} [Field F] (ψ : JetRing η 𝓜 c →+* F)
    (hψ : Function.Injective (ψ.comp (toJet η 𝓜 c))) :
    ψ (eval₂ ((toJet η 𝓜 c).comp C) (fun w => (Sum.elim vU (Sum.elim
      (fun j => (uU j : WittVector p _)) fun j => ((uU j)⁻¹ : (WittVector p (JetRing η 𝓜 c))ˣ))
        w.1.1).coeff w.1.2) P) = 0 := by
  let _ : Algebra (Kb p) F := (ψ.comp ((toJet η 𝓜 c).comp C)).toAlgebra
  let emb : Var (fun _ : Fin s => n) → (Fin s ⊕ η) × ℕ := fun w => (Sum.inl w.1.1, w.1.2)
  have hemb : Function.Injective emb := by
    intro a b h
    simp only [emb, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have hev : ∀ Q' : Jet (Kb p) n (Fin s),
      ev (Kb p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (univCoords η 𝓜 c i)) Q' =
        ψ (toJet η 𝓜 c (rename emb Q')) := by
    intro Q'
    rw [ev_comp ((toJet η 𝓜 c).comp C) ψ rfl]
    congr 1
    calc eval₂ ((toJet η 𝓜 c).comp C) (fun w => (univCoords η 𝓜 c w.1.1).coeff w.1.2) Q'
        = eval₂ ((toJet η 𝓜 c).comp C) ((toJet η 𝓜 c ∘ X) ∘ emb) Q' := rfl
      _ = eval₂ ((toJet η 𝓜 c).comp C) (toJet η 𝓜 c ∘ X) (rename emb Q') :=
        (eval₂_rename _ _ _ _).symm
      _ = toJet η 𝓜 c (eval₂ C X (rename emb Q')) := (eval₂_comp_left _ _ _ _).symm
      _ = toJet η 𝓜 c (rename emb Q') := by rw [eval₂_eta]
  have hinj : Function.Injective
      (ev (Kb p) (fun _ : Fin s => n) (fun i => WittVector.map ψ (univCoords η 𝓜 c i))) := by
    intro a b h
    rw [hev, hev] at h
    exact rename_injective emb hemb (hψ h)
  have hpt := isPoint_comp 𝓜 (WittVector.map ψ) hU
  have e1 : WittVector.map ψ ∘ univParams η 𝓜 c =
      fun g => WittVector.map (algebraMap (Kb p) F) (c g) := by
    funext g; ext j; simp [univParams, WittVector.map_coeff, RingHom.algebraMap_toAlgebra]
  rw [e1] at hpt
  have h0 := hgen F (fun i => WittVector.map ψ (univCoords η 𝓜 c i)) (WittVector.map ψ ΘU)
    (fun f => WittVector.map ψ (vU f))
    (fun j => Units.map (WittVector.map ψ).toMonoidHom (uU j)) hpt hinj
  rw [← map_unitsPoint, ev_comp ((toJet η 𝓜 c).comp C) ψ rfl] at h0
  exact h0

end Generic

theorem genericVanishing_holds : GenericVanishing := by
  intro γ Φ η _ s 𝓜 I hM p _ n c P hc _ hgen S _ _ T Θ v u hpt
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := charP_of_ringHom (algebraMap (Kb p) S)
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Kb p) S) (c g)
  have hpt' : Taylor.IsPoint 𝓜 cS T Θ v := hpt
  let β₀ : CoordRing p s η →+* S := eval₂Hom (algebraMap (Kb p) S) fun ij =>
    (Sum.elim T (fun j => (u j : WittVector p S)) ij.1).coeff ij.2
  have hβp : β₀ ∘ baseParams η (s := s) c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, baseParams, cS, WittVector.map_coeff]
  have hβc : β₀ ∘ baseCoords η p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, baseCoords]
  have hβd : IsUnit (β₀ (baseDenom η 𝓜 c)) := by
    change IsUnit (β₀ (evalAt (baseParams η (s := s) c) (baseCoords η p s) 𝓜.dl *
      ∏ j : η, X (Sum.inr j, 0)))
    rw [map_mul, map_evalAt, hβp, hβc, ← map_evalAt, map_prod]
    refine (hpt'.1.map _).mul (IsUnit.prod_univ_iff.mpr fun j => ?_)
    have := (u j).isUnit.map (WittVector.constantCoeff (p := p) (R := S))
    simpa [β₀] using this
  let μ : LocRing η 𝓜 c →+* S := IsLocalization.Away.lift (baseDenom η 𝓜 c) hβd
  have hμ : μ.comp (algebraMap (CoordRing p s η) (LocRing η 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hβd
  have hroot : (rootEquation η 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval₂_rootEquation, hμ, hβp, hβc]
    have := map_evalRoot WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt'.2.1, map_zero] at this
    exact this.symm
  let φ : JetRing η 𝓜 c →+* S := AdjoinRoot.lift μ (Θ.coeff 0) hroot
  have hφ : ∀ a, φ (toJet η 𝓜 c a) = β₀ a := fun a => by
    simp only [φ, toJet, RingHom.comp_apply, AdjoinRoot.lift_of]
    exact RingHom.congr_fun hμ a
  have : Nontrivial (JetRing η 𝓜 c) := φ.domain_nontrivial
  obtain ⟨ΘU, vU, hΘ0, hU⟩ := exists_isPoint_univ η 𝓜 c hM hc
  obtain ⟨uU, huU⟩ := exists_univUnits η 𝓜 c
  have hP : WittVector.map φ ∘ univParams η 𝓜 c = cS := by
    funext g; ext j; simp [univParams, cS, WittVector.map_coeff, hφ, β₀]
  have hC : WittVector.map φ ∘ univCoords η 𝓜 c = T := by
    funext i; ext j; simp [univCoords, WittVector.map_coeff, hφ, β₀]
  have hS' := isPoint_comp 𝓜 (WittVector.map φ) hU
  rw [hP, hC] at hS'
  have hΘ : WittVector.map φ ΘU = Θ := by
    refine root_unique (𝓜.W.map (evalAt cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact hpt'.2.1
    · rw [Polynomial.eval_map]; exact hS'.2.1
    · simp only [WittVector.map_coeff, hΘ0, φ, AdjoinRoot.lift_root]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have hcS : Satisfies I cS := satisfies_comp (WittVector.map (algebraMap (Kb p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v hcS hpt'.1 hpt'.2.1 hpt'.2.2).1).map
        WittVector.constantCoeff
  have hv : (fun f => WittVector.map φ (vU f)) = v := by
    funext f
    apply hpt'.1.mul_left_cancel
    rw [hpt'.2.2 f]
    have := hS'.2.2 f
    rw [hΘ] at this
    exact this
  have hu : ∀ j, Units.map (WittVector.map φ).toMonoidHom (uU j) = u j := fun j => by
    ext k
    simp [WittVector.map_coeff, huU, hφ, β₀]
  have hf : algebraMap (Kb p) S = φ.comp ((toJet η 𝓜 c).comp C) := by
    ext k; simp [hφ, β₀]
  have e : (Sum.elim v (Sum.elim (fun j => (u j : WittVector p S))
      fun j => ((u j)⁻¹ : (WittVector p S)ˣ)) : Pt p (Φ ⊕ η ⊕ η) S) =
      fun l => WittVector.map φ (Sum.elim vU (Sum.elim (fun j => (uU j : WittVector p _))
        fun j => ((uU j)⁻¹ : (WittVector p (JetRing η 𝓜 c))ˣ)) l) := by
    rw [map_unitsPoint, hv]
    simp only [hu]
  rw [e, ev_comp ((toJet η 𝓜 c).comp C) φ hf _ P]
  refine (congrArg φ ?_).trans (map_zero φ)
  by_contra hz
  obtain ⟨F, _, ψ, hψ, hψz⟩ := exists_genericField η 𝓜 c hM hc hz
  exact hψz (map_universal_eq_zero η 𝓜 c P hgen hU uU ψ hψ)

end AbcNumberFields.V.Four
