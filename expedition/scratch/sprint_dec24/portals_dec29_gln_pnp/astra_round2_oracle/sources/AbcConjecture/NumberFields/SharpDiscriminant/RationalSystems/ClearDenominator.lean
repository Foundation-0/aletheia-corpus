module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Defs
public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic
public import AbcConjecture.Preliminaries.WittJets.Truncation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem add_mul_geom_sum_neg {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem mul_invClear {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * invClear n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := add_mul_geom_sum_neg (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem coeff_neg_sub_teichmuller_pow {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WittJetsTheory.RFil.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpow : ∀ m : ℕ, WittJetsTheory.RFil.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WittJetsTheory.RFil.Z.mul ih h1
  exact hpow n j hj

theorem truncate_mul_invClear {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * invClear n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    WittTaylor.truncate_eq_iff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact coeff_neg_sub_teichmuller_pow n D hj
  rw [mul_invClear, map_sub, hz, map_zero, sub_zero]

theorem map_invClear {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (invClear n D) = invClear n (WittVector.map f D) := by
  simp only [invClear, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_invClear {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (invClear n D) = WittVector.truncate m (invClear n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := WittTaylor.truncate_eq_iff.1 h 0 hm
  simp only [invClear, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem isobaric_invClear {S : Type} [CommRing S] {Φ : WittJetsTheory.Fil S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WittJetsTheory.ComponentsInFiltration Φ 1 m D) : WittJetsTheory.ComponentsInFiltration Φ ((n : ℤ) - 1) m (invClear n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WittJetsTheory.ComponentsInFiltration Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WittJetsTheory.ComponentsInFiltration.teich h0
  have hs : WittJetsTheory.ComponentsInFiltration Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.neg
  have hneg : WittJetsTheory.ComponentsInFiltration Φ 0 m (-1 : WittVector p S) := (WittJetsTheory.ComponentsInFiltration.one (Φ := Φ) (m := m)).neg
  refine WittJetsTheory.ComponentsInFiltration.sum fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).of_eq (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def levelWt {ι : Type} (dep : ι → ℕ) (v : Var dep) : ℤ := (p : ℤ) ^ v.1.2

def levelGrading {ι : Type} (dep : ι → ℕ) : WittJetsTheory.Fil (O K dep) where
  F γ := (weightedHomogeneousSubmodule K (levelWt p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (levelWt p dep) (1 : O K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem mem_levelGrading {ι : Type} (dep : ι → ℕ) {P : O K dep} {γ : ℤ} :
    P ∈ (levelGrading p K dep).F γ ↔ IsWeightedHomogeneous (levelWt p dep) P γ := Iff.rfl

theorem smul_mem_levelGrading {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : O K dep}
    (h : P ∈ (levelGrading p K dep).F γ) : c • P ∈ (levelGrading p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (levelWt p dep) γ) c h

theorem weight_levelWt {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    Finsupp.weight (levelWt p dep) a = (levelWeight p a : ℤ) := by
  rw [levelWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [levelWt]

theorem isobaric_universalPoint {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WittJetsTheory.ComponentsInFiltration (levelGrading p K dep) 1 m (uni p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [WittTaylor.uni_coeff_mkVar h, one_mul]
    exact (mem_levelGrading p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (uni p dep K l).coeff j = 0 := by simp [uni, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section Families
variable {S : Type} [CommRing S]

theorem fil_pow_mem (Φ : WittJetsTheory.Fil S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem fil_prod_mem (Φ : WittJetsTheory.Fil S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (fil_pow_mem Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end Families

section Monomials
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem ev_monomial_mem {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WittJetsTheory.Fil S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : Mon dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * levelWeight p a) := by
  have hprod := fil_prod_mem Φ a.support (fun v : Var dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (levelWeight p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [levelWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : Var dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprod

theorem ev_teichmuller_mul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : Mon dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ levelWeight p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittJetsTheory.teich_mul_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [levelWeight, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem deg_one_eq {ι : Type} (a : Mon fun _ : ι => n) :
    deg p 1 a = (levelWeight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [deg, levelWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [dv, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem levelWeight_le_of_deg {ι : Type} (hn : 0 < n) {a : Mon fun _ : ι => n} {k : ℕ} (h : deg p 1 a ≤ k) :
    levelWeight p a ≤ p ^ (n - 1) * k := by
  rw [deg_one_eq] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (levelWeight p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (levelWeight p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (levelWeight p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem mem_dEq_of_levelGrading {ι : Type} {P : Jet K n ι} {W : ℕ}
    (hP : P ∈ (levelGrading p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ dEq p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | deg p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (levelWt p _) a = (W : ℤ) := (mem_levelGrading p K _).1 hP (mem_support_iff.1 ha)
  rw [weight_levelWt] at hw
  have hW : levelWeight p a = W := by exact_mod_cast hw
  show deg p 1 a = _
  rw [deg_one_eq, hW]

theorem cast_weight_mul (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end Monomials

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem clearDen_mem_levelGrading {ζ : Type} (k : ℕ) (R : Jet K n ζ) (hn : 0 < n) (hR : R ∈ weightedDegreeLE p _ K 1 k) :
    clearDen p K n k R ∈ (levelGrading p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | deg p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (uni p (fun _ : Option ζ => n) K (some w) *
      invClear n (uni p (fun _ : Option ζ => n) K none)).coeff j ∈
        (levelGrading p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((isobaric_universalPoint p K (fun _ : Option ζ => n) (some w) j).mul
      (isobaric_invClear n (isobaric_universalPoint p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (uni p (fun _ : Option ζ => n) K none).coeff 0 ∈ (levelGrading p K (fun _ : Option ζ => n)).F 1 := by
    simpa using isobaric_universalPoint p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => smul_mem_levelGrading p K _ _ ?_
  have hL : levelWeight p a ≤ p ^ (n - 1) * k := levelWeight_le_of_deg p hn (hR' ha)
  have hm := ev_monomial_mem p K (levelGrading p K (fun _ : Option ζ => n))
    (fun w => uni p (fun _ : Option ζ => n) K (some w) * invClear n (uni p (fun _ : Option ζ => n) K none)) hz a
  have h := (levelGrading p K (fun _ : Option ζ => n)).mul (fil_pow_mem _ h0 (n * (p ^ (n - 1) * k - levelWeight p a))) hm
  have e : ((n * (p ^ (n - 1) * k - levelWeight p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (levelWeight p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem ev_clearDen {ζ : Type} (k : ℕ) (R : Jet K n ζ) (hn : 0 < n) (hR : R ∈ weightedDegreeLE p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (clearDen p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | deg p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : Jet K n (Option ζ) →+* S)
      (uni p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    truncate_map_uni (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0 : ev K _ x ((uni p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := WittTaylor.truncate_eq_iff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (Pt.map (ev K (fun _ : Option ζ => n) x : Jet K n (Option ζ) →+* S)
      (fun w => uni p (fun _ : Option ζ => n) K (some w) * invClear n (uni p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, map_invClear, map_mul, hu, truncate_invClear hn n (hu none), ← map_mul, hxy,
      show x none * y w * invClear n (x none) = y w * (x none * invClear n (x none)) by ring, map_mul,
      truncate_mul_invClear, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : Mon fun _ : ζ => n, ev K _ x (ev K _ (fun w => uni p (fun _ : Option ζ => n) K (some w) *
      invClear n (uni p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * levelWeight p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [map_ev, ev_congr (z := Pt.map (ev K (fun _ : Option ζ => n) x : Jet K n (Option ζ) →+* S) (fun w => uni p (fun _ : Option ζ => n) K
      (some w) * invClear n (uni p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      ev_teichmuller_mul_monomial, ← pow_mul]
  rw [clearDen, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : levelWeight p a ≤ p ^ (n - 1) * k := levelWeight_le_of_deg p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - levelWeight p a) + n * levelWeight p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem clearDen_ne_zero {ζ : Type} (k : ℕ) (R : Jet K n ζ) (hn : 0 < n) (hR : R ∈ weightedDegreeLE p _ K 1 k) (h0 : R ≠ 0) :
    clearDen p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (Jet K n ζ)) :=
    ((algebraMap (Jet K n ζ) (FractionRing (Jet K n ζ))).comp (algebraMap K (Jet K n ζ))).toAlgebra
  haveI : CharP (FractionRing (Jet K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (Jet K n ζ))).injective p
  let φ : Jet K n ζ →ₐ[K] FractionRing (Jet K n ζ) :=
    { algebraMap (Jet K n ζ) (FractionRing (Jet K n ζ)) with commutes' := fun _ => rfl }
  have h := ev_clearDen p K n k R hn hR (FractionRing (Jet K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : Jet K n ζ →+* FractionRing (Jet K n ζ)) (uni p _ K)))
    (Pt.map (φ : Jet K n ζ →+* FractionRing (Jet K n ζ)) (uni p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← map_ev, ev_uni] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (Jet K n ζ) (FractionRing (Jet K n ζ)) R =
      algebraMap (Jet K n ζ) (FractionRing (Jet K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), AbcNumberFields.SharpDiscriminant.Rat.Clear p K n := by
  intro p _ K _ _ n
  unfold AbcNumberFields.SharpDiscriminant.Rat.Clear
  intro ζ _ k R hn hR
  refine ⟨clearDen p K n k R, ?_, clearDen_ne_zero p K n k R hn hR, ?_⟩
  · have h := mem_dEq_of_levelGrading p K (clearDen_mem_levelGrading p K n k R hn hR)
    rwa [cast_weight_mul p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact ev_clearDen p K n k R hn hR S x y hxy

end AbcNumberFields.SharpDiscriminant.RationalSystems
