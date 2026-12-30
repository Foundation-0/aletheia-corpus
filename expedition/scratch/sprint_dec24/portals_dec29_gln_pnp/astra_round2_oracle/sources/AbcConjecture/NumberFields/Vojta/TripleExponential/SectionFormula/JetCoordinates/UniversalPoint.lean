module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.JetCoordinates.JetSpans
public import AbcConjecture.NumberFields.Vojta.Taylor.RootLift

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.JetCoordinatesOf
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcFoundations.JetTheory (Kb)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem verschiebung_iterate_mul (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem coeff_zero_frobenius_iterate [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eq_zero_of_mul_eq_zero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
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

theorem root_unique [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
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

theorem isUnit_of_isUnit_coeff_zero [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

end Witt

section Universal
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)
  (c : γ → WittVector p (Kb p))

abbrev CoordRing (p s : ℕ) [Fact p.Prime] : Type := MvPolynomial (Fin s × ℕ) (Kb p)

def baseParams : γ → CoordRing p s := fun g => C ((c g).coeff 0)

def baseCoords (p s : ℕ) [Fact p.Prime] : Fin s → CoordRing p s := fun i => X (i, 0)

def baseDenom : CoordRing p s := evalAt (baseParams (s := s) c) (baseCoords p s) 𝓜.dl

abbrev LocRing : Type := Localization.Away (baseDenom 𝓜 c)

def rootEquation : Polynomial (LocRing 𝓜 c) :=
  𝓜.W.map ((algebraMap (CoordRing p s) (LocRing 𝓜 c)).comp (evalAt (baseParams c) (baseCoords p s)))

abbrev JetRing : Type := AdjoinRoot (rootEquation 𝓜 c)

def toJet : CoordRing p s →+* JetRing 𝓜 c :=
  (AdjoinRoot.of (rootEquation 𝓜 c)).comp (algebraMap (CoordRing p s) (LocRing 𝓜 c))

def univParams : γ → WittVector p (JetRing 𝓜 c) :=
  fun g => WittVector.map (algebraMap (Kb p) (JetRing 𝓜 c)) (c g)

def univCoords : Fin s → WittVector p (JetRing 𝓜 c) :=
  fun i => WittVector.mk p fun j => toJet 𝓜 c (X (i, j))

theorem toJet_C (k : Kb p) : toJet 𝓜 c (C k) = algebraMap (Kb p) (JetRing 𝓜 c) k := rfl

theorem eval₂_rootEquation {S : Type} [CommRing S] (μ : LocRing 𝓜 c →+* S) (x : S) :
    (rootEquation 𝓜 c).eval₂ μ x =
      evalRoot ((μ.comp (algebraMap (CoordRing p s) (LocRing 𝓜 c))) ∘ baseParams c)
        ((μ.comp (algebraMap (CoordRing p s) (LocRing 𝓜 c))) ∘ baseCoords p s) x 𝓜.W := by
  unfold rootEquation evalRoot
  rw [Polynomial.eval₂_map, ← RingHom.comp_assoc, comp_evalAt]

theorem evalRoot_root :
    evalRoot (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s)
      (AdjoinRoot.root (rootEquation 𝓜 c)) 𝓜.W = 0 := by
  have := eval₂_rootEquation 𝓜 c (AdjoinRoot.of (rootEquation 𝓜 c))
    (AdjoinRoot.root (rootEquation 𝓜 c))
  rw [AdjoinRoot.eval₂_root] at this
  exact this.symm

theorem isUnit_toJet_denom : IsUnit (toJet 𝓜 c (baseDenom 𝓜 c)) :=
  (IsLocalization.Away.algebraMap_isUnit (baseDenom 𝓜 c)).map (AdjoinRoot.of _)

theorem satisfies_toJet {I : Ideal (MvPolynomial γ ℤ)} (hc : Satisfies I c) :
    Satisfies I (toJet 𝓜 c ∘ baseParams c) :=
  satisfies_comp ((toJet 𝓜 c).comp (C.comp WittVector.constantCoeff)) hc

theorem isUnit_derivative {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) :
    IsUnit (evalRoot (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s)
      (AdjoinRoot.root (rootEquation 𝓜 c)) (Polynomial.derivative 𝓜.W)) := by
  have hd : IsUnit (evalAt (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s) 𝓜.dl) := by
    rw [← map_evalAt]; exact isUnit_toJet_denom 𝓜 c
  exact (hM _ _ _ _ (fun f => ↑hd.unit⁻¹ * evalRoot (toJet 𝓜 c ∘ baseParams c)
    (toJet 𝓜 c ∘ baseCoords p s) (AdjoinRoot.root _) (𝓜.el f)) (satisfies_toJet 𝓜 c hc) hd
    (evalRoot_root 𝓜 c) (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1

theorem charP_of_ringHom {A : Type} [CommRing A] [Nontrivial A] (f : Kb p →+* A) :
    CharP A p :=
  charP_of_injective_ringHom f.injective p

theorem constantCoeff_univParams :
    WittVector.constantCoeff ∘ univParams 𝓜 c = toJet 𝓜 c ∘ baseParams c := by
  funext g; simp [univParams, baseParams, WittVector.map_coeff, toJet_C]

theorem constantCoeff_univCoords :
    WittVector.constantCoeff ∘ univCoords 𝓜 c = toJet 𝓜 c ∘ baseCoords p s := by
  funext i; simp [univCoords, baseCoords]

theorem exists_isPoint_univ {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) [Nontrivial (JetRing 𝓜 c)] :
    ∃ (Θ : WittVector p (JetRing 𝓜 c)) (v : Φ → WittVector p (JetRing 𝓜 c)),
      Θ.coeff 0 = AdjoinRoot.root (rootEquation 𝓜 c) ∧
      IsPoint 𝓜 (univParams 𝓜 c) (univCoords 𝓜 c) Θ v := by
  have : CharP (JetRing 𝓜 c) p := charP_of_ringHom ((toJet 𝓜 c).comp C)
  have hroot : ∀ (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (θ : WittVector p (JetRing 𝓜 c)),
      (evalRoot (univParams 𝓜 c) (univCoords 𝓜 c) θ a).coeff 0 =
        evalRoot (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s) (θ.coeff 0) a := by
    intro a θ
    have := map_evalRoot WittVector.constantCoeff (univParams 𝓜 c) (univCoords 𝓜 c) θ a
    rw [constantCoeff_univParams, constantCoeff_univCoords] at this
    exact this
  have hat : ∀ f : MvPolynomial (γ ⊕ Fin s) ℤ,
      (evalAt (univParams 𝓜 c) (univCoords 𝓜 c) f).coeff 0 =
        evalAt (toJet 𝓜 c ∘ baseParams c) (toJet 𝓜 c ∘ baseCoords p s) f := by
    intro f
    have := map_evalAt WittVector.constantCoeff (univParams 𝓜 c) (univCoords 𝓜 c) f
    rw [constantCoeff_univParams, constantCoeff_univCoords] at this
    exact this
  obtain ⟨Θ, hΘ, hΘ0⟩ := Taylor.RootLift.rootLift p (JetRing 𝓜 c) 1
    (𝓜.W.map (evalAt (univParams 𝓜 c) (univCoords 𝓜 c)))
    (WittVector.teichmuller p (AdjoinRoot.root (rootEquation 𝓜 c))) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      have h := hroot 𝓜.W (WittVector.teichmuller p (AdjoinRoot.root (rootEquation 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero, evalRoot_root] at h
      exact h)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      have h := hroot (Polynomial.derivative 𝓜.W)
        (WittVector.teichmuller p (AdjoinRoot.root (rootEquation 𝓜 c)))
      rw [WittVector.teichmuller_coeff_zero] at h
      exact (congrArg IsUnit h).mpr (isUnit_derivative 𝓜 c hM hc))
  have hdl : IsUnit (evalAt (univParams 𝓜 c) (univCoords 𝓜 c) 𝓜.dl) := by
    apply isUnit_of_isUnit_coeff_zero
    rw [hat, ← map_evalAt]
    exact isUnit_toJet_denom 𝓜 c
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalRoot (univParams 𝓜 c) (univCoords 𝓜 c) Θ (𝓜.el f),
    (hΘ0 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem exists_specialisation {S : Type} [CommRing S] [Algebra (Kb p) S] {T : Fin s → WittVector p S}
    {Θ : WittVector p S} {v : Φ → WittVector p S}
    (hpt : IsPoint 𝓜 (fun g => WittVector.map (algebraMap (Kb p) S) (c g)) T Θ v) :
    ∃ φ : JetRing 𝓜 c →+* S,
      (∀ q, φ (toJet 𝓜 c q) = eval₂ (algebraMap (Kb p) S) (fun ij => (T ij.1).coeff ij.2) q) ∧
        φ (AdjoinRoot.root (rootEquation 𝓜 c)) = Θ.coeff 0 := by
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (Kb p) S) (c g)
  let β₀ : CoordRing p s →+* S := eval₂Hom (algebraMap (Kb p) S) fun ij => (T ij.1).coeff ij.2
  have hβp : β₀ ∘ baseParams c = WittVector.constantCoeff ∘ cS := by
    funext g; simp [β₀, baseParams, cS, WittVector.map_coeff]
  have hβc : β₀ ∘ baseCoords p s = WittVector.constantCoeff ∘ T := by
    funext i; simp [β₀, baseCoords]
  have hβd : IsUnit (β₀ (baseDenom 𝓜 c)) := by
    rw [baseDenom, map_evalAt, hβp, hβc, ← map_evalAt]
    exact hpt.1.map _
  let μ : LocRing 𝓜 c →+* S := IsLocalization.Away.lift (baseDenom 𝓜 c) hβd
  have hμ : μ.comp (algebraMap (CoordRing p s) (LocRing 𝓜 c)) = β₀ :=
    IsLocalization.Away.lift_comp _ hβd
  have hroot : (rootEquation 𝓜 c).eval₂ μ (Θ.coeff 0) = 0 := by
    rw [eval₂_rootEquation, hμ, hβp, hβc]
    have := map_evalRoot WittVector.constantCoeff cS T Θ 𝓜.W
    rw [hpt.2.1, map_zero] at this
    exact this.symm
  refine ⟨AdjoinRoot.lift μ (Θ.coeff 0) hroot, fun q => ?_, AdjoinRoot.lift_root hroot⟩
  simp only [toJet, RingHom.comp_apply, AdjoinRoot.lift_of]
  exact RingHom.congr_fun hμ q

end Universal

theorem ev_map {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra (Kb p) S] [CommRing S']
    [Algebra (Kb p) S'] {dep : ι → ℕ} (φ : S →+* S')
    (hf : ∀ k, φ (algebraMap (Kb p) S k) = algebraMap (Kb p) S' k) (z : Pt p ι S) (Q : O (Kb p) dep) :
    ev (Kb p) dep (fun l => WittVector.map φ (z l)) Q = φ (ev (Kb p) dep z Q) := by
  simp only [ev, MvPolynomial.aeval_def, WittVector.map_coeff]
  rw [MvPolynomial.hom_eval₂]
  congr 1
  ext k
  exact (hf k).symm

end AbcNumberFields.V.Four.JetCoordinatesOf
