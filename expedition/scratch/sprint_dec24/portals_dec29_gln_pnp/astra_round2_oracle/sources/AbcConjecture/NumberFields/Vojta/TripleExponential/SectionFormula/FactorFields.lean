module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
public import AbcConjecture.NumberFields.Vojta.Taylor.RootLift
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.FactorFields
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Taylor AbcNumberFields.V.Four
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcFoundations.JetTheory (Kb)

section General
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalAt c x) = evalAt (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalAt]
  · intro i; cases i <;> simp [evalAt]

theorem map_evalAt (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalAt c x f) = evalAt (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_evalAt]; rfl

theorem map_evalRoot (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalRoot c x Θ a) = evalRoot (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalRoot, Polynomial.hom_eval₂, comp_evalAt]

theorem satisfies_comp {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : Satisfies I c) : Satisfies I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint_comp {Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint 𝓜 c T Θ v) :
    IsPoint 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_evalAt]; exact h1.map φ, by rw [← map_evalRoot, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_evalAt, ← map_evalRoot, ← map_mul, h3 f]

end General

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

theorem eqn_of_truncate_eq {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : Eqn n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem truncate_eq_of_eqn {n : ℕ} {a b : WittVector p R} (h : Eqn n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def factorList (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def monicFactor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (factorList q).get i * Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)

def cofactor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, monicFactor q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem get_dvd (i : Fin (factorList q).length) : (factorList q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem irreducible_get (i : Fin (factorList q).length) :
    Irreducible ((factorList q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem isUnit_leadingCoeff (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit ((factorList q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := get_dvd i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem isUnit_C_inverse (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnit_leadingCoeff hq i).unit ▸
    (isUnit_leadingCoeff hq i).unit⁻¹.isUnit)

theorem monic_monicFactor (hq : q.Monic) (i : Fin (factorList q).length) :
    (monicFactor q i).Monic := by
  have hu := isUnit_leadingCoeff hq i
  unfold monicFactor Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem irreducible_monicFactor (hq : q.Monic) (i : Fin (factorList q).length) :
    Irreducible (monicFactor q i) :=
  (associated_mul_unit_right ((factorList q).get i) _ (isUnit_C_inverse hq i)).irreducible_iff.mp
    (irreducible_get i)

theorem prod_monicFactor (hq : q.Monic) : ∏ i, monicFactor q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monic_monicFactor hq i) hq ?_
  have h1 : Associated (∏ i, monicFactor q i) (∏ i, (factorList q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnit_C_inverse hq i)
  have h2 : ∏ i, (factorList q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, factorList, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem mul_cofactor (hq : q.Monic) (i : Fin (factorList q).length) :
    monicFactor q i * cofactor q i = q := by
  rw [cofactor, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_monicFactor hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem totalDegree_aeval_le {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem totalDegree_evalAt_le {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (evalAt (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : evalAt (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [evalAt, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact totalDegree_aeval_le _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem totalDegree_symm_le {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_symm {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_map_of_retraction {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hback : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hne : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hne
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hback] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hback]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section Jets
variable (k : Type) [Field k] (s n : ℕ)

abbrev JetPoly : Type := O k fun _ : Fin s => n

abbrev JetField : Type := FractionRing (JetPoly k s n)

def levelZeroVar (hn : 0 < n) (l : Fin s) : Var fun _ : Fin s => n := ⟨(l, 0), hn⟩

def levelZero (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] JetPoly k s n :=
  rename (levelZeroVar s n hn)

def dropJets : JetPoly k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : Var (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem dropJets_comp_levelZero (hn : 0 < n) :
    (dropJets k s n).toRingHom.comp (levelZero k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (dropJets k s n).comp (levelZero k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, levelZero, rename_X, dropJets, aeval_X]
      simp [levelZeroVar]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem levelZero_injective (hn : 0 < n) : Function.Injective (levelZero k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [levelZeroVar] using congrArg (fun v : Var (fun _ : Fin s => n) => v.1.1) h

def toJetField (hn : 0 < n) : MvPolynomial (Fin s) k →+* JetField k s n :=
  (algebraMap (JetPoly k s n) (JetField k s n)).comp (levelZero k s n hn).toRingHom

def fieldFactor (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (factorList q).length) : Polynomial (JetField k s n) :=
  (monicFactor q i).map (toJetField k s n hn)

theorem irreducible_fieldFactor {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (factorList q).length) : Irreducible (fieldFactor k s n q hn i) := by
  rw [fieldFactor, toJetField, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monic_monicFactor hq i).map _)).mp
    (irreducible_map_of_retraction _ _ (dropJets_comp_levelZero k s n hn) (monic_monicFactor hq i)
      (irreducible_monicFactor hq i))

end Jets

section LevelZero
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : Model γ s Φ Unit)
  (c : γ → WittVector p (Kb p))

def baseEval : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (Kb p) :=
  evalAt (fun g => C ((c g).coeff 0)) X

def baseDenom : MvPolynomial (Fin s) (Kb p) := baseEval (s := s) c 𝓜.dl

def baseEquation : Polynomial (MvPolynomial (Fin s) (Kb p)) := 𝓜.W.map (baseEval c)

theorem baseEquation_monic : (baseEquation 𝓜 c).Monic := 𝓜.monic.1.map _

theorem comp_const {S : Type} [CommRing S] [Algebra (Kb p) S]
    (ψ : MvPolynomial (Fin s) (Kb p) →ₐ[Kb p] S) :
    (ψ : MvPolynomial (Fin s) (Kb p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (Kb p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem evalAt_base {S : Type} [CommRing S] [Algebra (Kb p) S]
    (ψ : MvPolynomial (Fin s) (Kb p) →ₐ[Kb p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalAt (fun g => algebraMap (Kb p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (baseEval c f) := by
  have h := map_evalAt (ψ : MvPolynomial (Fin s) (Kb p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [comp_const] at h
  rw [baseEval]
  exact h.symm

theorem evalRoot_base {S : Type} [CommRing S] [Algebra (Kb p) S]
    (ψ : MvPolynomial (Fin s) (Kb p) →ₐ[Kb p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalRoot (fun g => algebraMap (Kb p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (baseEval c)).map (ψ : MvPolynomial (Fin s) (Kb p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalRoot, baseEval, comp_evalAt, comp_const]
  rfl

abbrev paramsOver (S : Type) [CommRing S] [Algebra (Kb p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (Kb p) S) (c g)

theorem constantCoeff_params (S : Type) [CommRing S] [Algebra (Kb p) S] :
    WittVector.constantCoeff ∘ paramsOver c S = fun g => algebraMap (Kb p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def levelMap {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S) :
    MvPolynomial (Fin s) (Kb p) →ₐ[Kb p] S :=
  aeval fun l => (T l).coeff 0

theorem coeff_zero_evalAt {S : Type} [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (evalAt (paramsOver c S) T f).coeff 0 = levelMap T (baseEval c f) := by
  have h := map_evalAt WittVector.constantCoeff (paramsOver c S) T f
  rw [constantCoeff_params] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMap T (X l) := by
    funext l; simp [levelMap]
  rw [← WittVector.constantCoeff_apply, h, hx, evalAt_base]

theorem coeff_zero_evalRoot {S : Type} [CommRing S] [Algebra (Kb p) S]
    (T : Pt p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalRoot (paramsOver c S) T θ a).coeff 0 =
      ((a.map (baseEval c)).map (levelMap T : MvPolynomial (Fin s) (Kb p) →+* S)).eval
        (θ.coeff 0) := by
  have h := map_evalRoot WittVector.constantCoeff (paramsOver c S) T θ a
  rw [constantCoeff_params] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => levelMap T (X l) := by
    funext l; simp [levelMap]
  rw [← WittVector.constantCoeff_apply, h, hx, evalRoot_base, WittVector.constantCoeff_apply]

variable {c}

theorem exists_wittPoint {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) {F : Type} [Field F] [Algebra (Kb p) F] (T : Pt p (Fin s) F) (r : F)
    (hd : levelMap T (baseDenom 𝓜 c) ≠ 0)
    (hr : ((baseEquation 𝓜 c).map (levelMap T : MvPolynomial (Fin s) (Kb p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : Pt p Φ F), Θ.coeff 0 = r ∧ WittPoint 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (Kb p) F).injective p
  have hsat : Satisfies I (fun g => algebraMap (Kb p) F ((c g).coeff 0)) :=
    satisfies_comp ((algebraMap (Kb p) F).comp WittVector.constantCoeff) hc
  have hdl0 : IsUnit (evalAt (fun g => algebraMap (Kb p) F ((c g).coeff 0))
      (fun l => levelMap T (X l)) 𝓜.dl) := by
    rw [evalAt_base]; exact hd.isUnit
  have hW0 : evalRoot (fun g => algebraMap (Kb p) F ((c g).coeff 0)) (fun l => levelMap T (X l)) r
      𝓜.W = 0 := by
    rw [evalRoot_base]; exact hr
  have hder := (hM F _ _ r (fun f => ↑hdl0.unit⁻¹ * evalRoot (fun g => algebraMap (Kb p) F
    ((c g).coeff 0)) (fun l => levelMap T (X l)) r (𝓜.el f)) hsat hdl0 hW0
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [evalRoot_base] at hder
  obtain ⟨Θ, hΘ, hΘ0⟩ := RootLift.rootLift p F 1 (𝓜.W.map (evalAt (paramsOver c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalRoot (paramsOver c F) T _ 𝓜.W).coeff 0 = 0
      rw [coeff_zero_evalRoot, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalRoot (paramsOver c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [coeff_zero_evalRoot, WittVector.teichmuller_coeff_zero]
      exact hder)
  have hdl : IsUnit (evalAt (paramsOver c F) T 𝓜.dl) :=
    isUnit_of_isUnit_coeff_zero (by rw [coeff_zero_evalAt]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalRoot (paramsOver c F) T Θ (𝓜.el f),
    (hΘ0 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def cutCoords {F : Type} [CommRing F] (n : ℕ) (T : Pt p (Fin s) F) : Pt p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem exists_cut {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelHolds 𝓜 I)
    (hc : Satisfies I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (Kb p) F]
    {T : Pt p (Fin s) F} {Θ : WittVector p F} {v : Pt p Φ F} (h : WittPoint 𝓜 p c T Θ v) :
    ∃ (Θ' : WittVector p F) (v' : Pt p Φ F), WittPoint 𝓜 p c (cutCoords n T) Θ' v' ∧
      Θ'.coeff 0 = Θ.coeff 0 ∧ ∀ f, Eqn n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (Kb p) F).injective p
  obtain ⟨hdl, hW, hel⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ cutCoords n T = tr ∘ T := funext fun l =>
    truncate_eq_of_eqn fun j hj => by simp [cutCoords, hj]
  have hsat : Satisfies I (paramsOver c F) :=
    satisfies_comp (WittVector.map (algebraMap (Kb p) F)) hc
  have hroot : ∀ θ a, tr (evalRoot (paramsOver c F) (cutCoords n T) θ a) =
      tr (evalRoot (paramsOver c F) T θ a) := fun θ a => by
    rw [map_evalRoot, map_evalRoot, hT]
  have hat : ∀ f, tr (evalAt (paramsOver c F) (cutCoords n T) f) =
      tr (evalAt (paramsOver c F) T f) := fun f => by
    rw [map_evalAt, map_evalAt, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    eqn_of_truncate_eq h 0 hn
  have hder := (hM _ (paramsOver c F) T Θ v hsat hdl hW hel).1
  obtain ⟨Θ', hΘ', hΘ'0⟩ := RootLift.rootLift p F n
    (𝓜.W.map (evalAt (paramsOver c F) (cutCoords n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply eqn_of_truncate_eq
      change tr (evalRoot (paramsOver c F) (cutCoords n T) Θ 𝓜.W) = tr 0
      rw [hroot, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalRoot (paramsOver c F) (cutCoords n T) Θ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [h0 (hroot Θ _)]
      exact hder.map WittVector.constantCoeff)
  have hdl' : IsUnit (evalAt (paramsOver c F) (cutCoords n T) 𝓜.dl) :=
    isUnit_of_isUnit_coeff_zero (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hΘtr : tr Θ' = tr Θ := truncate_eq_of_eqn hΘ'0
  refine ⟨Θ', fun f => ↑hdl'.unit⁻¹ * evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f),
    ⟨hdl', by rw [Polynomial.eval_map] at hΘ'; exact hΘ',
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hΘ'0 0 hn, fun f => ?_⟩
  apply eqn_of_truncate_eq
  apply (hdl.map tr).mul_left_cancel
  have e1 : evalAt (paramsOver c F) (cutCoords n T) 𝓜.dl * (↑hdl'.unit⁻¹ *
      evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f)) =
        evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f)) =
      tr (evalRoot (paramsOver c F) T Θ (𝓜.el f)) := by
    rw [map_evalRoot, map_evalRoot, hT, hΘtr]
  calc tr (evalAt (paramsOver c F) T 𝓜.dl) * tr (↑hdl'.unit⁻¹ *
        evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f)) =
        tr (evalAt (paramsOver c F) (cutCoords n T) 𝓜.dl * (↑hdl'.unit⁻¹ *
          evalRoot (paramsOver c F) (cutCoords n T) Θ' (𝓜.el f))) := by rw [← hat, ← map_mul]
    _ = tr (evalRoot (paramsOver c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (evalAt (paramsOver c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hel f]

end LevelZero

end AbcNumberFields.V.Four.FactorFields
