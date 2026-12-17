/- Reading edition
Uses Frobenius powers of Witt constant coordinates as weight one generators and combines
weight and degree estimates to construct a weighted lift polynomial for degree one
denominator systems.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.SplitGadget

namespace DegreeOneLift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

def frobeniusCoord (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : UniformCoordPolynomial K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def iteratedFrobeniusConst (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem iteratedFrobeniusConst_apply {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    iteratedFrobeniusConst p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem mem_weightAtMost_of_le8 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : UniformCoordPolynomial K n ι} (h : A ∈ weightAtMost p _ K ω x) (hxy : x ≤ y) :
    A ∈ weightAtMost p _ K ω y := mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

def map_const_bot {ι : Type} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem coeff_zero_wittVariables4 {ι : Type} (hn : 0 < n) (l : ι) :
    (wittVariables p (fun _ : ι => n) K l).coeff 0 = (X (map_const_bot hn l) : UniformCoordPolynomial K n ι) := dif_pos hn

theorem ev_witt_variable_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : CoordinateFamily p ι S) (l : ι) :
    ev K _ x ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [coeff_zero_wittVariables4 hn, ev_X]
  rfl

theorem ev_frobeniusCoord {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p ι S) (l : ι) :
    ev K _ x (frobeniusCoord p K n l) = iteratedFrobeniusConst p n S (x l) := by
  rw [frobeniusCoord, map_pow, ev_witt_variable_coeff_zero hn, iteratedFrobeniusConst_apply]

theorem frobeniusCoord_mem_weightAtMost {ι : Type} (hn : 0 < n) (l : ι) : frobeniusCoord p K n l ∈ weightAtMost p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [frobeniusCoord, coeff_zero_wittVariables4 hn, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [coordWeight, map_const_bot, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

theorem prod_mem_weightAtMost7 {ι α : Type} (s : Finset α) (A : α → UniformCoordPolynomial K n ι) (d : α → ℝ) (h : ∀ a ∈ s, A a ∈ weightAtMost p _ K 1 (d a)) :
    ∏ a ∈ s, A a ∈ weightAtMost p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem aeval_frobeniusCoord_mem_weightAtMost {ι : Type} (hn : 0 < n) {F : MvPolynomial ι ℤ} {c : ℕ} (hF : F.totalDegree ≤ c) :
    aeval (frobeniusCoord p K n) F ∈ weightAtMost p (fun _ : ι => n) K 1 c := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine zsmul_mem (mem_weightAtMost_of_le8 (prod_mem_weightAtMost7 _ _ (fun l => (a l : ℝ) * 1) fun l _ => pow_mem_weight_le (frobeniusCoord_mem_weightAtMost hn l) _) ?_) _
  have := (le_totalDegree ha).trans hF
  simp only [mul_one]
  exact_mod_cast this

theorem ringHom_aeval2 {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A) (F : MvPolynomial ι ℤ) :
    f (aeval x F) = aeval (fun l => f (x l)) F := by
  have : f.comp (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom = (aeval fun l => f (x l) : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp
  exact DFunLike.congr_fun this F

theorem evalWitt_up_eq_aeval {ι S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : ι → WittVector p S) (F : MvPolynomial ι ℤ) :
    evalWittPolynomial p (PrimeCoordinates.PrimeFieldClosure p) x (up p F) = aeval x F := by
  have : (evalWittPolynomial p (PrimeCoordinates.PrimeFieldClosure p) x).comp (MvPolynomial.map (Int.castRingHom _)) =
      (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom :=
    ringHom_ext (fun r => by simp) fun l => by simp [evalWittPolynomial]
  exact DFunLike.congr_fun this F

theorem ev_denominatorFrobeniusPower {α β S : Type} [CommRing S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p (α ⊕ β) S)
    (F : MvPolynomial α ℤ) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ x (denominatorFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := β) (up p F)) = iteratedFrobeniusConst p n S (aeval (x ∘ .inl) F) := by
  rw [denominatorFrobeniusPower, evalWitt_up_eq_aeval, map_pow, iteratedFrobeniusConst_apply]
  congr 1
  have h₁ := ringHom_aeval2 ((ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : α ⊕ β => n) x).toRingHom.comp WittVector.constantCoeff)
    (fun a => wittVariables p (fun _ : α ⊕ β => n) (PrimeCoordinates.PrimeFieldClosure p) (.inl a)) F
  have h₂ := ringHom_aeval2 (WittVector.constantCoeff (p := p) (R := S)) (x ∘ .inl) F
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  congr 2
  funext a
  exact ev_witt_variable_coeff_zero hn x _

theorem mem_weightAtMost_of_exactWeight {ι : Type} {A : UniformCoordPolynomial K n ι} {c : ℝ} (t₀ : ℝ) (h : A ∈ exactWeight p _ K 1 c) :
    A ∈ weightAtMost p _ K (fun _ => t₀) (t₀ * c) := by
  refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
  rw [← mem_exactWeight_iff.1 h a ha]
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

variable {σ ν ζ φ : Type}

def gadgetVarEmbedding (σ ν : Type) (f : Option φ) : Option ζ → GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ :=
  fun o => o.elim (.inl (.inr (.inl f))) fun w => .inr (.inl (f, w))

theorem gadgetVarEmbedding_injective (f : Option φ) : Function.Injective (gadgetVarEmbedding σ ν (ζ := ζ) f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [gadgetVarEmbedding]

def denominatorCofactor [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) : MvPolynomial (GridBoundary σ ν φ) ℤ :=
  rename .inl (hom k D) * (boundaryIndexVar bi σ none *
    (X (.inl none) * (∏ f : φ, X (.inr (.inl (some f)))) * ∏ f : φ, X (.inr (.inr (f, 0)))))

theorem degreeOneDenominator_eq_cofactor_mul [Fintype φ] (k : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) :
    gadgetDenominator k D bi = denominatorCofactor k D bi * X (.inr (.inl none)) := by
  rw [gadgetDenominator, denominatorCofactor, gridBoundaryMonomial, Fintype.prod_option]
  ring

theorem denominatorCofactor_totalDegree_le [Fintype φ] {k : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (h : (hom k D).totalDegree ≤ k) :
    (denominatorCofactor k D bi).totalDegree ≤ k + 2 + 2 * Fintype.card φ := by
  have prod : ∀ g : φ → GridBoundary σ ν φ, (∏ f : φ, (X (g f) : MvPolynomial (GridBoundary σ ν φ) ℤ)).totalDegree ≤ Fintype.card φ :=
    fun g => (totalDegree_finset_prod _ _).trans (by simp)
  have h₀ := (totalDegree_rename_le (Sum.inl : _ → GridBoundary σ ν φ) (hom k D)).trans h
  have h₁ := prod fun f => .inr (.inl (some f))
  have h₂ := prod fun f => .inr (.inr (f, 0))
  refine (totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add h₀ ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_mul _ _).trans
      (Nat.add_le_add (totalDegree_X _).le h₁)) h₂))))).trans (by omega)

theorem trivialAbelianVariety [Fintype φ] [DecidableEq φ] (hH : HomogenizationProperties) {k a : ℕ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} {bi : Option φ → ν} (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) {S : Type} [Field S] [CharP S p] (x : CoordinateFamily p (GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ) S)
    (h0 : (aeval (x ∘ .inl) (gadgetDenominator k D bi)).coeff 0 ≠ 0)
    (hr : ∀ l, aeval (x ∘ .inl) (gadgetDenominator k D bi) * x (.inr l) = aeval (x ∘ .inl) (gadgetRelation k a D b bi l)) :
    ∃ (t : CoordinateFamily p (σ ⊕ ν) S) (y : Option φ → CoordinateFamily p ζ S), (x (.inl (.inl none))).coeff 0 ≠ 0 ∧
      (x (.inl (.inl (some (.inr (bi none)))))).coeff 0 ≠ 0 ∧ (∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0) ∧
      (aeval t D).coeff 0 ≠ 0 ∧ (∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l) ∧
      (∀ f w, x (.inr (.inl (f, w))) = x (.inl (.inr (.inl f))) * y f w ∧ aeval t D * y f w = aeval t (b f w)) ∧
      ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
          x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) * x (.inl (.inr (.inl none))) ^ a ∧
        x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) =
          1 - x (.inl (.inr (.inr (f, 2)))) * x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ a := by
  have ne : ∀ {y : WittVector p S}, y.coeff 0 ≠ 0 → y ≠ 0 := fun h e => h (by rw [e, WittVector.zero_coeff])
  have left : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → y.coeff 0 ≠ 0 := fun h =>
    left_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have right : ∀ {y z : WittVector p S}, (y * z).coeff 0 ≠ 0 → z.coeff 0 ≠ 0 := fun h =>
    right_ne_zero_of_mul (by rwa [WittVector.mul_coeff_zero] at h)
  have split : ∀ f, aeval (x ∘ .inl) (gridBoundaryMonomial σ ν (Finset.univ : Finset φ)) =
      aeval (x ∘ .inl) (gridBoundaryMonomial σ ν (Finset.univ.erase f)) * x (.inl (.inr (.inr (f, 0)))) := fun f => by
    rw [gridBoundaryMonomial, gridBoundaryMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
    simp only [map_mul, aeval_X, Function.comp]
    ring
  simp only [gadgetDenominator, map_mul, aeval_rename, boundaryIndexVar, aeval_X] at h0 hr
  have hm := right (right h0)
  have hm' := hm
  rw [gridBoundaryMonomial, map_mul, map_mul, aeval_X] at hm'
  have hN := left (left hm')
  have hβ := left (right h0)
  have hn : ∀ f, (x (.inl (.inr (.inl f)))).coeff 0 ≠ 0 := fun f => by
    have := right (left hm')
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), map_mul, aeval_X] at this
    exact left this
  obtain ⟨N', hN'⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero _ hN).exists_right_inv
  choose n' hn' using fun f => (WittVector.isUnit_of_coeff_zero_ne_zero _ (hn f)).exists_right_inv
  simp only [Function.comp] at hN' hN hβ
  have ht : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * (N' * x (.inl (.inl (some l)))) := fun l => by
    rw [← mul_assoc, hN', one_mul]
  have hom' : ∀ F : MvPolynomial (σ ⊕ ν) ℤ, F.totalDegree ≤ k → aeval ((x ∘ .inl) ∘ .inl) (hom k F) =
      x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) F :=
    fun F hF => ((hH _ k).1 F hF).2.2 _ _ _ ht
  have hLeft := left h0
  refine ⟨fun l => N' * x (.inl (.inl (some l))), fun f w => n' f * x (.inr (.inl (f, w))), hN, hβ, hn,
    right (hom' D hD ▸ hLeft), ht, fun f w => ⟨by rw [← mul_assoc, hn', one_mul], ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · have h := hr (.inl (f, w))
    simp only [gadgetRelation, map_mul, aeval_rename, boundaryIndexVar, aeval_X, hom' D hD, hom' _ (hb f w), Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k (ne hN)) (mul_ne_zero (ne hβ) (ne hm))) ?_
    simp only [Function.comp]
    linear_combination n' f * h + x (.inl (.inl none)) ^ k * aeval (fun l => N' * x (.inl (.inl (some l)))) (b f w) *
      x (.inl (.inl (some (.inr (bi none))))) * aeval (x ∘ .inl) (gridBoundaryMonomial σ ν (Finset.univ : Finset φ)) * hn' f
  · have h := hr (.inr (f, 0))
    simp only [gadgetRelation, map_mul, map_pow, aeval_rename, boundaryIndexVar, aeval_X, if_true, split f, Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (ne hLeft) (ne (left (split f ▸ hm)))) ?_
    linear_combination h
  · have h := hr (.inr (f, 1))
    simp only [gadgetRelation, map_mul, map_pow, map_sub, map_one, aeval_rename, boundaryIndexVar, aeval_X, one_ne_zero, if_false, split f,
      Function.comp] at h
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne hLeft) (ne (left (split f ▸ hm)))) (ne hβ)) ?_
    linear_combination h

def bound (c n k : ℕ) : ℕ := n * k * (k + 3 + 2 * c) + 2

theorem exists_weighted_lift_polynomial (hT : QuantitativeInputs) (hH : HomogenizationProperties) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] {k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (Q₀ : UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n σ) (R : Option φ → UniformCoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) n ζ) (hD : D.totalDegree ≤ k)
    (hb : ∀ f w, (b f w).totalDegree ≤ k) (hQ : Q₀ ≠ 0) (hQ0Mem : Q₀ ∈ weightAtMost p _ _ 1 k)
    (hR : ∀ f, R f ∈ weightAtMost p _ _ 1 k ∧ wittCertificateIdentity p n D (b f) (bi f) Q₀ (R f)) :
    ∃ P, WittPolynomialConditions p (PrimeCoordinates.PrimeFieldClosure p) n (up p (gadgetDenominator k D bi)) (fun l => up p (gadgetRelation k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) (bound (Fintype.card φ) n k) P ∧
      ∀ (τ : GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ weightAtMost p _ _ τ (t₀ * (n * k : ℕ)) := by
  obtain ⟨-, -, -, hDeg, hRegularBound⟩ := hT p (PrimeCoordinates.PrimeFieldClosure p) n
  choose R' hDiff12Eq01 _ hR' using fun f => hRegularBound k (R f) hn (hR f).1
  obtain ⟨Q', hQDeg, hQBound, hQ'⟩ := hRegularBound k Q₀ hn hQ0Mem
  obtain ⟨a, ha⟩ : ∃ a, n * k = a + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hn hk).ne'
  have mem_periods_of_map := fun f : Option φ => hDeg (gadgetVarEmbedding σ ν (ζ := ζ) f) (gadgetVarEmbedding_injective f)
  have inj : Function.Injective fun s : Option σ => (.inl (.inl (s.map .inl)) : GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ) := by
    rintro (_ | s) (_ | s') h <;> simp_all
  have hPullWeight2 : ∀ f, pull p _ n (gadgetVarEmbedding σ ν f) (R' f) ∈ weightAtMost p _ (PrimeCoordinates.PrimeFieldClosure p) 1 (n * k : ℕ) := fun f =>
    (mem_periods_of_map f).1 1 _ _ (mem_weightAtMost_iff.2 fun c hc => (mem_exactWeight_iff.1 (hDiff12Eq01 f) c hc).le)
  have hBoundGe : n * k + 2 ≤ bound (Fintype.card φ) n k := by
    rw [bound]
    nlinarith [Nat.zero_le (n * k * (k + 2 + 2 * Fintype.card φ))]
  have val : ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] [CharP S p] (x : CoordinateFamily p (GridBoundary σ ν φ ⊕ DependsOnAtMost ζ φ) S),
      (evalWittPolynomial p (PrimeCoordinates.PrimeFieldClosure p) (x ∘ .inl) (up p (gadgetDenominator k D bi))).coeff 0 ≠ 0 →
      (∀ l, evalWittPolynomial p (PrimeCoordinates.PrimeFieldClosure p) (x ∘ .inl) (up p (gadgetDenominator k D bi)) * x (.inr l) =
        evalWittPolynomial p (PrimeCoordinates.PrimeFieldClosure p) (x ∘ .inl) (up p (gadgetRelation k (n * k) D b bi l))) →
      ∃ (q : S) (r : Option φ → S), iteratedFrobeniusConst p n S (x (.inl (.inl (some (.inr (bi none)))))) ≠ 0 ∧
        ev _ _ x (pull p _ n (fun s : Option σ => .inl (.inl (s.map .inl))) Q') =
          iteratedFrobeniusConst p n S (x (.inl (.inl none))) ^ (n * k) * q ∧
        (∀ f, ev _ _ x (pull p _ n (gadgetVarEmbedding σ ν f) (R' f)) = iteratedFrobeniusConst p n S (x (.inl (.inr (.inl f)))) ^ (n * k) * r f ∧
          iteratedFrobeniusConst p n S (x (.inl (.inl none))) * q = iteratedFrobeniusConst p n S (x (.inl (.inl (some (.inr (bi f)))))) * r f) ∧
        ∀ f, x (.inr (.inr (f, 0))) * x (.inl (.inr (.inr (f, 0)))) * x (.inl (.inl (some (.inr (bi none))))) =
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inl (some (.inr (bi (some f)))))) *
              x (.inl (.inr (.inl none))) ^ (n * k) ∧
          x (.inr (.inr (f, 1))) * x (.inl (.inr (.inr (f, 0)))) = 1 - x (.inl (.inr (.inr (f, 2)))) *
            x (.inl (.inr (.inr (f, 1)))) * x (.inl (.inr (.inl (some f)))) ^ (n * k) := by
    intro S _ _ _ x h0 hr
    simp only [evalWitt_up_eq_aeval] at h0 hr
    obtain ⟨t, y, hN, hβ, hn', hTSpec, ht, hy, hLinearCoeff2⟩ := trivialAbelianVariety hH hD hb x h0 hr
    refine ⟨ev _ _ (fun l => t (.inl l)) Q₀, fun f => ev _ _ (y f) (R f), pow_ne_zero _ hβ, ?_, fun f => ⟨?_, ?_⟩, hLinearCoeff2⟩
    · rw [(hDeg _ inj).2.2.1]
      exact hQ' S _ _ hN fun w => ht (.inl w)
    · rw [(mem_periods_of_map f).2.2.1]
      exact hR' f S _ _ (hn' f) fun w => (hy f w).1
    · rw [(hR f).2 S t (y f) (Ne.isUnit hTSpec) fun w j _ => congrArg (·.coeff j) (hy f w).2, ht, map_mul, mul_assoc]
      rfl
  refine ⟨pull p _ n (gadgetVarEmbedding σ ν none) (R' none), ⟨mem_weightAtMost_of_le8 (hPullWeight2 none) (Nat.cast_le.2 (by omega)), fun f => ?_, ?_⟩,
    fun τ t₀ h₁ h₂ => (mem_periods_of_map none).1 τ _ _ ?_⟩
  · refine ⟨frobeniusCoord p _ n (.inl (.inr (.inr (f, 2)))) * frobeniusCoord p _ n (.inr (.inr (f, 0))) *
      pull p _ n (gadgetVarEmbedding σ ν (some f)) (R' (some f)) +
        frobeniusCoord p _ n (.inr (.inr (f, 1))) * pull p _ n (gadgetVarEmbedding σ ν none) (R' none), ?_, ?_⟩
    · have hBoundReal : ((n * k : ℕ) : ℝ) + 2 ≤ bound (Fintype.card φ) n k := by exact_mod_cast hBoundGe
      exact add_mem (mem_weightAtMost_of_le8 (mul_mem_weightAtMost (mul_mem_weightAtMost (frobeniusCoord_mem_weightAtMost hn _) (frobeniusCoord_mem_weightAtMost         hn _)) (hPullWeight2 _)) (by linarith))
        (mem_weightAtMost_of_le8 (mul_mem_weightAtMost (frobeniusCoord_mem_weightAtMost hn _) (hPullWeight2 _)) (by linarith))
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
      obtain ⟨q, r, hβ, -, hr', hLinearCoeff2⟩ := val S x h0 hr
      have hA := congrArg (iteratedFrobeniusConst p n S) (hLinearCoeff2 f).1
      have hμ := congrArg (iteratedFrobeniusConst p n S) (hLinearCoeff2 f).2
      simp only [map_mul, map_pow, map_sub, map_one] at hA hμ
      have hu : ev _ _ x (leftVariableFrobeniusPower p (PrimeCoordinates.PrimeFieldClosure p) n (β := DependsOnAtMost ζ φ) (.inr (.inr (f, 0)) : GridBoundary σ ν φ)) = _ :=
        ev_frobeniusCoord hn x (.inl (.inr (.inr (f, 0))))
      simp only [map_mul, map_sub, map_add, ev_frobeniusCoord hn, hu, (hr' none).1, (hr' (some f)).1]
      refine mul_left_cancel₀ hβ ?_
      linear_combination (-(iteratedFrobeniusConst p n S (x (.inl (.inr (.inr (f, 2))))) *
          iteratedFrobeniusConst p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) * r (some f))) * hA -
        (iteratedFrobeniusConst p n S (x (.inl (.inl (some (.inr (bi none)))))) * iteratedFrobeniusConst p n S (x (.inl (.inr (.inl none)))) ^ (n * k) *
          r none) * hμ +
        (iteratedFrobeniusConst p n S (x (.inl (.inr (.inr (f, 2))))) * iteratedFrobeniusConst p n S (x (.inl (.inr (.inr (f, 1))))) *
          iteratedFrobeniusConst p n S (x (.inl (.inr (.inl (some f))))) ^ (n * k) *
          iteratedFrobeniusConst p n S (x (.inl (.inr (.inl none)))) ^ (n * k)) * ((hr' (some f)).2 - (hr' none).2)
  · refine ⟨Q', (n * k : ℕ), aeval (frobeniusCoord p _ n) (denominatorCofactor k D bi) ^ (n * k) * frobeniusCoord p _ n (.inl none) ^ a *
      frobeniusCoord p _ n (.inl (some (.inr (bi none)))), n * k, by omega, hQBound hQ, hQDeg, Nat.cast_le.2 (by omega), ?_, ?_⟩
    · refine mem_weightAtMost_of_le8 (mul_mem_weightAtMost (mul_mem_weightAtMost (pow_mem_weight_le (aeval_frobeniusCoord_mem_weightAtMost hn (denominatorCofactor_totalDegree_le bi ((hH _ k).1 D hD).1)) _)
        (pow_mem_weight_le (frobeniusCoord_mem_weightAtMost hn _) _)) (frobeniusCoord_mem_weightAtMost hn _)) ?_
      have : n * k * (k + 2 + 2 * Fintype.card φ) + a * 1 + 1 ≤ bound (Fintype.card φ) n k := by
        rw [bound]
        nlinarith
      exact_mod_cast this
    · intro S _ _ x h0 hr
      have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
      obtain ⟨q, r, -, hq, hr', -⟩ := val S x h0 hr
      have hc : ev (PrimeCoordinates.PrimeFieldClosure p) _ (x ∘ .inl) (aeval (frobeniusCoord p (PrimeCoordinates.PrimeFieldClosure p) n) (denominatorCofactor k D bi)) =
          iteratedFrobeniusConst p n S (aeval (x ∘ .inl) (denominatorCofactor k D bi)) := by
        rw [ringHom_aeval2 (iteratedFrobeniusConst p n S)]
        refine (ringHom_aeval2 (ev (PrimeCoordinates.PrimeFieldClosure p) _ (x ∘ .inl)).toRingHom _ _).trans ?_
        congr 2
        funext l
        exact ev_frobeniusCoord hn _ l
      rw [map_sub, map_mul, map_mul, map_pow, ev_denominatorFrobeniusPower hn, hq, (hr' none).1, (hDeg _ Sum.inl_injective).2.2.1, map_mul,
        map_mul, map_pow, map_pow, hc, ev_frobeniusCoord hn, ev_frobeniusCoord hn, degreeOneDenominator_eq_cofactor_mul, map_mul, map_mul, aeval_X, mul_pow, ha]
      simp only [Function.comp]
      linear_combination (iteratedFrobeniusConst p n S (aeval (x ∘ .inl) (denominatorCofactor k D bi)) ^ (a + 1) *
        iteratedFrobeniusConst p n S (x (.inl (.inr (.inl none)))) ^ (a + 1) * iteratedFrobeniusConst p n S (x (.inl (.inl none))) ^ a) * (hr' none).2
  · have : τ ∘ gadgetVarEmbedding σ ν none = fun _ => t₀ := by
      funext o
      cases o with
      | none => exact h₁
      | some w => exact h₂ w
    rw [this]
    exact mem_weightAtMost_of_exactWeight t₀ (hDiff12Eq01 none)

end DegreeOneLift

theorem degree_one_lift_statement : GadgetPolynomialExists := fun hT hH _ _ _ φ _ _ _ _ _ n k hn hk =>
  ⟨DegreeOneLift.bound (Fintype.card φ) n k, fun _ _ D b bi Q₀ R => DegreeOneLift.exists_weighted_lift_polynomial hT hH hn hk D b bi Q₀ R⟩

end ArithmeticCore.UniformSelection.HasSmallRelation3
