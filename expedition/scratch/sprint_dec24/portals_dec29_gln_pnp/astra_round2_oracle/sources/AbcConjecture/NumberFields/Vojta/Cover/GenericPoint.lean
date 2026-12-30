module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials

variable {p : ℕ} [Fact p.Prime]

private theorem truncate_eq_iff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2

private theorem map_evalAt {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : γ → WittVector p A)
    (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (evalAt c x P) =
      evalAt (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (evalAt c x) =
      evalAt (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · intro v
      cases v <;> simp [evalAt]
  exact RingHom.congr_fun h P

private theorem truncate_evalAt {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S} (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evalAt c x P) = WittVector.truncate n (evalAt c x' P) := by
  have e : (WittVector.truncate n).comp (evalAt c x) = (WittVector.truncate n).comp (evalAt c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · intro v
      cases v <;> simp [evalAt, h]
  exact RingHom.congr_fun e P

private theorem truncate_cancel {S : Type} [Field S] [CharP S p] (n : ℕ) {d d' a a' b b' : WittVector p S}
    (hd : d.coeff 0 ≠ 0) (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]

private theorem map_map_algebraMap {K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) = WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]

private theorem map_evalAt_alg {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (f : B →ₐ[K] C) (c : γ → WittVector p K) (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (evalAt (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      evalAt (fun g => WittVector.map (algebraMap K C) (c g)) (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [map_evalAt]
  simp only [map_map_algebraMap]

private theorem evalRoot_zero {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalRoot c x 0 a = evalAt c x (a.coeff 0) := by
  rw [evalRoot, Polynomial.eval₂_at_zero]

private theorem ev_congr {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) {z z' : Pt p ι S}
    (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : O K dep) : ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : Var dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]

private theorem ev_map {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]
    (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : O K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]

private theorem ev_X {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S) (v : Var dep) :
    ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _

private theorem ev_uni {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : O K dep) : ev K dep (uni p dep K) Q = Q := by
  have h : (fun v : Var dep => (uni p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp [uni, v.2]
    try rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]

private theorem truncate_evalAt_uni {γ ι : Type} (n : ℕ) (c : γ → WittVector p (JetTheory.Kb p)) {S : Type}
    [CommRing S] [Algebra (JetTheory.Kb p) S] (x : Pt p ι S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (JetTheory.Kb p) (fun _ : ι => n) x : _ →+* S)
        (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : ι => n)) (c g))
          (uni p (fun _ : ι => n) (JetTheory.Kb p)) P)) := by
  rw [map_evalAt_alg]
  apply truncate_evalAt
  intro l
  rw [truncate_eq_iff]
  intro j hj
  simp [WittVector.map_coeff, uni, hj]
  exact (ev_X (K := JetTheory.Kb p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm

theorem genericPoint : GenericPoint := by
  intro γ σ ν ζ φ 𝒜 p _ n c f Q₀ k hn hW H
  classical
  obtain ⟨dU, hdU⟩ : ∃ d : O (JetTheory.Kb p) (fun _ : σ ⊕ ν => n),
      (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : σ ⊕ ν => n)) (c g))
        (uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p)) 𝒜.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (JetTheory.Kb p) S] (x : Pt p (σ ⊕ ν) S),
      (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)) x 𝒜.D).coeff 0 =
        ev (JetTheory.Kb p) (fun _ : σ ⊕ ν => n) x dU := by
    intro S _ _ x
    rw [truncate_eq_iff.1 (truncate_evalAt_uni n c x 𝒜.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  have hΘ : ∀ (S : Type) [CommRing S] (c' : γ → WittVector p S) (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S),
      evalRoot c' x Θ 𝒜.W = 0 → Θ = 0 := by
    intro S _ c' x Θ h
    rwa [hW, evalRoot, Polynomial.eval₂_X] at h
  by_cases h0 : dU = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro S _ _ _ x Θ β Z
    dsimp only
    intro hD
    exact absurd (by rw [hD0 S x, h0, map_zero]) hD
  have hpow := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  haveI : IsDomain (Localization.Away dU) := IsLocalization.isDomain_localization hpow
  haveI : CharP (Localization.Away dU) p :=
    charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) (Localization.Away dU)).injective p
  let i₀ := IsScalarTower.toAlgHom (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : σ ⊕ ν => n) (Localization.Away dU)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using IsLocalization.injective (Localization.Away dU) hpow
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away dU) := Pt.map (i₀ : _ →+* _) (uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p))
  let c₀ := fun g => WittVector.map (algebraMap (JetTheory.Kb p) (Localization.Away dU)) (c g)
  have hcoeff₀ : (evalAt c₀ x₀ 𝒜.D).coeff 0 = i₀ dU := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (map_evalAt_alg i₀ c (uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p)) 𝒜.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ dU) := by
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away dU) dU
  let u := WittVector.mkUnit (a := hu.unit) (A := evalAt c₀ x₀ 𝒜.D) (by rw [hcoeff₀, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away dU)) = evalAt c₀ x₀ 𝒜.D := WittVector.coe_mkUnit _
  let Z₀ : Pt p ζ (Localization.Away dU) := fun i => ↑u⁻¹ * evalAt c₀ x₀ ((𝒜.z f i).coeff 0)
  let β₀ : WittVector p (Localization.Away dU) := ↑u⁻¹ * evalAt c₀ x₀ ((𝒜.β f).coeff 0)
  have hZ₀ : ∀ i, evalAt c₀ x₀ 𝒜.D * Z₀ i = evalAt c₀ x₀ ((𝒜.z f i).coeff 0) := fun i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : evalAt c₀ x₀ 𝒜.D * β₀ = evalAt c₀ x₀ ((𝒜.β f).coeff 0) := by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away dU))
  let ι₀ : Localization.Away dU →+* Ω₀ := (algebraMap (FractionRing (Localization.Away dU)) Ω₀).comp
    (algebraMap (Localization.Away dU) (FractionRing (Localization.Away dU)))
  have hι₀ : Function.Injective ι₀ := (algebraMap (FractionRing (Localization.Away dU)) Ω₀).injective.comp
    (IsFractionRing.injective (Localization.Away dU) (FractionRing (Localization.Away dU)))
  letI alg : Algebra (JetTheory.Kb p) Ω₀ := (ι₀.comp (algebraMap (JetTheory.Kb p) (Localization.Away dU))).toAlgebra
  let j₀ : Localization.Away dU →ₐ[JetTheory.Kb p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hj₀ : Function.Injective j₀ := hι₀
  have hmapΩ : ∀ P, evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (evalAt c₀ x₀ P) :=
    fun P => (map_evalAt_alg j₀ c x₀ P).symm
  have hev : ∀ Q, ev (JetTheory.Kb p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q = j₀ (i₀ Q) := by
    intro Q
    rw [ev_map]
    show j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p))) Q) = _
    rw [ev_map, ev_uni]
  have hinj : Function.Injective (ev (JetTheory.Kb p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀)) :=
    fun a b hab => hi₀ (hj₀ ((hev a).symm.trans (hab.trans (hev b))))
  have hDΩ : (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) Ω₀) (c g)) (Pt.map (j₀ : _ →+* Ω₀) x₀)
      𝒜.D).coeff 0 ≠ 0 := by
    rw [hmapΩ, WittVector.map_coeff, hcoeff₀]
    intro h
    exact hu.ne_zero (hj₀ (h.trans (map_zero j₀).symm))
  obtain ⟨y, hy, hQ⟩ := @H Ω₀ _ _ alg (Pt.map (j₀ : _ →+* Ω₀) x₀) (WittVector.map (j₀ : _ →+* Ω₀) β₀)
    (Pt.map (j₀ : _ →+* Ω₀) Z₀) hinj hDΩ
    (fun i => by (rw [evalRoot_zero, hmapΩ, hmapΩ, ← hZ₀ i, map_mul]) <;> rfl)
    (by (rw [evalRoot_zero, hmapΩ, hmapΩ, ← hβ₀, ← map_mul]) <;> rfl)
  unfold jetSpan at hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hy
  have hE : ev (JetTheory.Kb p) _ (fun l => x₀ (.inl l)) Q₀ =
      β₀.coeff 0 ^ p ^ (n - 1) * ev (JetTheory.Kb p) (fun _ : ζ => n) Z₀ R := by
    apply hj₀
    have e₁ := ev_map (fun _ : σ => n) j₀ (fun l => x₀ (.inl l)) Q₀
    have e₂ := ev_map (fun _ : ζ => n) j₀ Z₀ R
    rw [map_mul, map_pow, ← e₁, ← e₂]
    exact hQ
  refine ⟨R, hR, ?_⟩
  intro S _ _ _ x Θ β Z
  dsimp only
  intro hD hWΘ hZ hβ
  obtain rfl := hΘ S _ x Θ hWΘ
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) S).injective p
  let φx := ev (JetTheory.Kb p) (fun _ : σ ⊕ ν => n) x
  have hφ : φx dU ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away dU →+* S := IsLocalization.lift (M := Submonoid.powers dU) (g := (φx : _ →+* S))
    fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away dU) a) = φx a := fun a => IsLocalization.lift_eq _ a
  have hψc : ∀ r, ψ (algebraMap (JetTheory.Kb p) (Localization.Away dU) r) = algebraMap (JetTheory.Kb p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (JetTheory.Kb p) (O (JetTheory.Kb p) fun _ : σ ⊕ ν => n), hψ]
    exact φx.commutes r
  let ψa : Localization.Away dU →ₐ[JetTheory.Kb p] S := { ψ with commutes' := hψc }
  have hx : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (ψa : _ →+* S) x₀ l) := by
    intro l
    rw [truncate_eq_iff]
    intro j hj
    have hu : (uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p) l).coeff j = MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [uni, hj]
    show _ = ψa (i₀ ((uni p (fun _ : σ ⊕ ν => n) (JetTheory.Kb p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (ev_X (K := JetTheory.Kb p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g))
      (Pt.map (ψa : _ →+* S) x₀) P = WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ P) :=
    fun P => (map_evalAt_alg ψa c x₀ P).symm
  have htr : ∀ P, WittVector.truncate n (evalAt (fun g => WittVector.map (algebraMap (JetTheory.Kb p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact truncate_evalAt n _ hx P
  have hZS : ∀ i, WittVector.truncate n (Z i) = WittVector.truncate n (WittVector.map (ψa : _ →+* S) (Z₀ i)) := by
    intro i
    have h' : WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ 𝒜.D) * WittVector.map (ψa : _ →+* S) (Z₀ i) =
        WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ ((𝒜.z f i).coeff 0)) := by
      rw [← map_mul, hZ₀ i]
    exact truncate_cancel n hD (htr 𝒜.D) (htr _) ((hZ i).trans (evalRoot_zero _ _ _)) h'
  have hβS : WittVector.truncate n β = WittVector.truncate n (WittVector.map (ψa : _ →+* S) β₀) := by
    have h' : WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ 𝒜.D) * WittVector.map (ψa : _ →+* S) β₀ =
        WittVector.map (ψa : _ →+* S) (evalAt c₀ x₀ ((𝒜.β f).coeff 0)) := by
      rw [← map_mul, hβ₀]
    exact truncate_cancel n hD (htr 𝒜.D) (htr _) (hβ.trans (evalRoot_zero _ _ _)) h'
  have e := congrArg ψa hE
  rw [map_mul, map_pow, ← ev_map (fun _ : σ => n) ψa, ← ev_map (fun _ : ζ => n) ψa] at e
  rw [truncate_eq_iff.1 hβS 0 hn,
    ev_congr (K := JetTheory.Kb p) _ (fun l j hj => truncate_eq_iff.1 (hx (.inl l)) j hj),
    ev_congr (K := JetTheory.Kb p) _ (fun i j hj => truncate_eq_iff.1 (hZS i) j hj)]
  exact e

end AbcNumberFields.V.Cover
