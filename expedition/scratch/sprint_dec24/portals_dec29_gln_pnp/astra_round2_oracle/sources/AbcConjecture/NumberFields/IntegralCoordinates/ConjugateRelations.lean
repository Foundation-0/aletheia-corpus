module
public import AbcConjecture.NumberFields.IntegralCoordinates.ChangeOfTowers
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
namespace ConjugateRelationsWittLinearAux
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField

theorem homog_eval₂ {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (homog Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold homog
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have hprod : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1

theorem exact_eq {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (homog (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (homog (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (homog (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (homog (Δ : A) (k + 1) P) :=
        (homog_eval₂ g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]

variable {p : ℕ} [Fact p.Prime]

theorem isUnit_delta (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (JetTheory.Kb p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (JetTheory.Kb p)).coeff 0 = (Δ : JetTheory.Kb p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (JetTheory.Kb p) p Δ).1 hz)

theorem wittVector_map_algHom_comp_C {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this

theorem trunc_eval₂ {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l

theorem trunc_changeTowers (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (changeTowers p K ι d n c).toRingHom (uni p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) (c q a) *
        uni p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := truncate_map_uni (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* O K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      uni p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold changeTowers
  exact h

end ConjugateRelationsWittLinearAux

open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField ConjugateRelationsWittLinearAux in
theorem conjugate_relations_witt_linear : ConjugateRelationsWittLinear := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT hpΔ hdeg hrel i q j hj
  have hunit := isUnit_delta (p := p) Δ hpΔ
  have hu : WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (JetTheory.Kb p))) *
      (Δ : WittVector p (O (JetTheory.Kb p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := exact_eq θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))).comp (σ q))
    (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) _ hu (hdeg i) (hrel i)
  beta_reduce at hE
  refine WittTaylor.truncate_eq_iff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (JetTheory.Kb p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) (ρ' (i, b))) =
      WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (JetTheory.Kb p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (uni p (fun _ : ι × Fin d => n) (JetTheory.Kb p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine trunc_eval₂ n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, wittVector_map_algHom_comp_C]
  · rw [trunc_changeTowers]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]

end AbcNumberFields
