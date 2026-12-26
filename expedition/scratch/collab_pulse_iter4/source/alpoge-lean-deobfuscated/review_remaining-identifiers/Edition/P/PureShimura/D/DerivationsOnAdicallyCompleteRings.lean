/- Reading edition
Expresses a derivation through partial derivatives along étale coordinates, shows
derivations kill Teichmüller-type elements, proves divisibility by p from vanishing data,
and establishes the derivation descent statement.
-/

import P.PureShimura.F.FrobeniusLiftsAndTeichmullerRigidity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie.R
open FrobeniusChartsAndTransfer.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem hChain4 (h : IsEtaleCoordinates t) (i : EquivariantBasisChanges p ι) (hd : DualCoordinates2 d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : IsTwistedDerivation θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (exists_etale_coord_derivations n R t h).1
  refine sub_eq_zero.1 (eq_zero_of_vanish_on_image i.1 b pm D (fun z => (chain_of_normal h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem derivation_teichmuller_zero (c : fiberTranslationCentralizer p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (isUnit_of_residue_isUnit c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [natCast_eq_zero_of_mem (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem matrixCentralizer {V : ValuationSubring ℂ} (hp : p.Prime) (hWitness : V.valuation p < 1) (v : fiberTranslationCentralizer p V) (g : EtaleCoordsWithDomainQuotient p t) (c : isChartPlace p S) (i : EquivariantBasisChanges p ι)
    (hd : DualCoordinates2 d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := isDomain_quotient_of_padicLift i
  have := residueField_isAlgClosed5 (V := V)
  have := isMaximal_span_prime hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := curve_valuation_ratio_cases (etaleModP_evalHom_iff.1 (show IsEtaleModP p (ev (ι ∘ t)) from comp_eval_eq_eval_comp ι t ▸ (etaleIdentityChart_of_etale h).comp i.intervalProjection2)) (mt mk_eq_zero_iff_dvd.1 z)
  obtain ⟨a, ha⟩ := branchSelector (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (selectByKeyOrder hWitness ▸ natCast_dvd_map _ (mk_eq_zero_iff_dvd.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := mk_eq_mk_iff_dvd_sub.1 ((eval_map_mk f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : fiberTranslationCentralizer p (PowerSeries V) := isAdicComplete_of_addEquiv_pi (.refl _) v
  obtain ⟨θ, t1, t2⟩ := etale_lift_to_powerSeries h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (mvPolynomial_ringHom_ext (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := existsUnique_lift3 c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((hChain4 h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (ringHom_ext_of_surj_mod i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, selectByKeyOrder hWitness, map_zero, zero_mul, ← ev, ← comp_eval_eq_eval_comp, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (mvPolynomial_ringHom_ext (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem approxClosure_isSystem : ConstantsOfCompletion := fun p V n R _ t hp hWitness v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := padicLift_iff.1 c
  have := g.2.2
  have := isDomain_quotient_of_padicLift i
  refine ⟨fun ζ => ?_, fun x x' e r l => (algebraic_subring_hom_rigidity hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => derivation_teichmuller_zero c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (teichmuller_eq_of_residue_eq b (k x) (k x') ((mk (I p A)).comp j) (natCast_eq_zero_of_mem pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := exists_point5 hp hWitness g (r := 1) (mt mk_eq_zero_iff_dvd.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := existsUnique_lift3 c.1 i v pm x
  obtain ⟨hLeft, hRight⟩ := frobenius_rigidity_of_chart hp (comp_eval_eq_eval_comp ι t ▸ (etaleIdentityChart_of_etale g.1).comp i.intervalProjection2) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (monic_X_pow_sub_X l).isPrimitive, matrixCentralizer hp hWitness v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [selectByKeyOrder hWitness, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => derivation_teichmuller_zero c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := hRight _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (natCast_eq_zero_of_mem pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (natCast_eq_zero_of_mem (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := exists_lift_of_etale_adicComplete g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (mvPolynomial_ringHom_ext (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := existsUnique_lift3 c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (ringHom_ext_of_surj_mod i.1 (IsHausdorff.bot _) (natCast_eq_zero_of_mem pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, hLeft A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => teichmuller_eq_of_mod_p_eq a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (teichmuller_eq_of_mod_p_eq c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end PureShimura2.extendLie.R
