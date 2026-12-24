/- Reading edition
Defines weighted lifting data and quotient representations, then establishes Frobenius
coordinate bounds, homogenization identities and evaluation rules for Witt vector charts.
-/

import P.Vojta.P.PeriodRepresentationModelData
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.WittPolynomialInputs
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) :
    MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def IsLiftData (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (WittCoordinatePolynomial K n (α ⊕ β)), 𝒳 ≤ weightAtMost p _ K 1 k ∧ 𝒳 ≤ weightAtMost p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k,
        denominatorFrobeniusPower p K n den ^ E * (Q - leftVariableFrobeniusPower p K n u ^ a * B) ∈
      relationSpace p K n k (rel p K n den num) * weightAtMost p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      denominatorFrobeniusPower p K n den ^ E * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ relationSpace p K n k (rel p K n den num)) * weightAtMost p _ K 1 k

def WeightedCopyFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type}
    (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ)
    (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → WittCoordinatePolynomial K n (α ⊕ β)) (A : Fin m → WittCoordinatePolynomial K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weightAtMost p _ K τ γ ∧ P i ∈ weightAtMost p _ K 1 k ∧ R i ∈ weightAtMost p _ K 1 k ∧ A i ∈ weightAtMost p _ K 1 k ∧
      VanishesOnGraph p K n den num (P i - leftVariableFrobeniusPower p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    VanishesOnGraph p K n den num (denominatorFrobeniusPower p K n den * wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure BoundedRationalSpecialization {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F)
    (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : onePlusLogAbsDiscriminant F ≤ ρ * J
  small : ∀ g, logHouse (c g) ≤ ρ * J
  size : ∀ l, logHouse (z l) ≤ τ l * J ∧ τ l ≤ k
  denNe : evalParamsVars c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalParamsVars c (z ∘ .inl) den * z (.inr l) = evalParamsVars c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ integerLogHeight M ≤ k * J

def hasSmallHomogeneousRelation {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, logHouse (H.coeff a) ≤ r) ∧ eval y H = 0

def RationalSpecializationLiftCriterion : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    BoundedRationalSpecialization den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        a * integerLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p),
      denominatorFrobeniusPower p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      IsLiftData p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    hasSmallHomogeneousRelation κ (r * J) fun i => z (.inl (e i))

def SmallHeightExistence : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ logHouse (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def HouseBoundsStatement : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ onePlusLogAbsDiscriminant F ∧ ∀ x y : 𝓞 F,
  logHouse (x * y) ≤ logHouse x + logHouse y ∧ logHouse (x + y) ≤ max (logHouse x) (logHouse y) + 1 ∧ logHouse (-x) = logHouse x ∧ 0 ≤ logHouse x ∧
  (y ≠ 0 → logHouse x ≤ logHouse (x * y) + ((finrank ℚ F : ℝ) - 1) * logHouse y) ∧ ht (x : F) ≤ logHouse x ∧
  integerLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * logHouse x ∧
  (x ≠ 0 → integerLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (logHouse x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ,
      logHouse (n : 𝓞 F) = integerLogHeight n

abbrev AuxiliaryRelationVar (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def clearedSubstitution {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (AuxiliaryRelationVar α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev GridBoundary (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev ExceptionalFamily (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def GridBoundary.boundaryFactor {ι φ : Type} (f : φ) (s : Bool) : GridBoundary ι φ :=
  .inr (.inl (f, if s then 1 else 0))
def GridBoundary.coordIndex4 {σ ν φ : Type} (o : Option σ) : GridBoundary (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def gridCofactorSum {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : GridBoundary ι φ → R) (D : R)
    (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (GridBoundary.boundaryFactor f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def QuotientRepresentation {γ ι ζ φ : Type} [Fintype φ] (𝒜 : PeriodRepresentation γ ι ζ φ) (A e : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ)
    (num : ExceptionalFamily ζ φ → MvPolynomial (Option γ ⊕ GridBoundary ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : GridBoundary ι φ → R),
    (IsUnit (evalParamsVars c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalCoeffPoly c t Θ 𝒜.W = 0 →
      let D := evalParamsVars c t 𝒜.D
      let β := fun f => evalCoeffPoly c t Θ (𝒜.β f)
      (IsUnit (evalParamsVars c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧
          (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (GridBoundary.boundaryFactor f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (gridCofactorSum A x D β 2 true)) ∧
      evalParamsVars c' x den * x (.inl none) ^ e * ∏ f, β f =
        evalParamsVars c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * gridCofactorSum A x D β 2 true ∧
      (IsUnit (evalParamsVars c' x den) → ∀ w : ExceptionalFamily ζ φ → R,
          (∀ l, evalParamsVars c' x den * w l = evalParamsVars c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (GridBoundary.boundaryFactor f s) * evalCoeffPoly c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * gridCofactorSum A x D β 2 true =
          x (.inr (.inr 0)) * (gridCofactorSum A x D β 3 false + w none * gridCofactorSum A x D β 2 true))

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds

end

end

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.V

variable {p : ℕ} [Fact p.Prime]

def frobeniusMap (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] :
    WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem coeff_map_frobenius {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobeniusMap p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def coordVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : WittCoordinatePolynomial K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def zeroCoordIndex5 {ι : Type} (hn : 0 < n) (l : ι) : CoordIndex fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem witt_variables_coeff_zero12 {ι : Type} (hn : 0 < n) (l : ι) :
    (wittVariables p (fun _ : ι => n) K l).coeff 0 = X (zeroCoordIndex5 hn l) := by
  simp [wittVariables, hn, zeroCoordIndex5]

omit [Fact p.Prime] in
theorem ev_witt_variables_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : CoordinateFamily p ι S)
    (l : ι) :
    ev K _ x ((wittVariables p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [witt_variables_coeff_zero12 hn]
  exact ev_X (K := K) x _

theorem ev_coord_var_eq_frobenius_map {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p ι S)
    (l : ι) :
    ev K _ x (coordVar p K n l) = frobeniusMap p n S (x l) := by
  rw [coordVar, map_pow, ev_witt_variables_coeff_zero hn, coeff_map_frobenius]

theorem coord_var_mem_weight_at_most {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    coordVar p K n l ∈ weightAtMost p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [coordVar, witt_variables_coeff_zero12 hn, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [coordWeight, zeroCoordIndex5, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem coord_var_mem_weight_at_most_one2 {ι : Type} (hn : 0 < n) (l : ι) :
    coordVar p K n l ∈ weightAtMost p (fun _ : ι => n) K 1 1 :=
  coord_var_mem_weight_at_most hn 1 l

theorem mem_weight_at_most_of_le16 {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : WittCoordinatePolynomial K n ι} (h : A ∈ weightAtMost p _ K ω a)
    (hab : a ≤ b) :
    A ∈ weightAtMost p _ K ω b :=
  mem_weightAtMost_iff.2 fun c hc => (mem_weightAtMost_iff.1 h c hc).trans hab

theorem mem_weight_at_most_of_exact_weight3 {ι : Type} {ω : ι → ℝ} {A : WittCoordinatePolynomial K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ exactWeight p _ K 1 c) : A ∈ weightAtMost p _ K ω (t₀ * c) := by
  refine WeightBounds.relax_weight_bound (ω' := fun _ => t₀) hω le_rfl (mem_weightAtMost_iff.2 fun a ha => le_of_eq ?_)
  rw [← mem_exactWeight_iff.1 h a ha]
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prod_mem_weight_at_most_sum11 {ι α : Type} (s : Finset α) (A : α → WittCoordinatePolynomial K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weightAtMost p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weightAtMost p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ev_eval_witt_polynomial_coeff_zero {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι)
    (x : CoordinateFamily p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((evalWittPolynomial p K (fun a => wittVariables p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (evalWittPolynomial p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (evalWittPolynomial p K (fun a => wittVariables p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (evalWittPolynomial p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [evalWittPolynomial, WittVector.map_coeff]
    · simp [evalWittPolynomial, ev_witt_variables_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem eval_witt_polynomial_specialize {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    evalWittPolynomial p K x (specialize c F) = evalParamsVars
        (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (evalWittPolynomial p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evalParamsVars (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [evalWittPolynomial, evalParamsVars]
  exact DFunLike.congr_fun h F

theorem ev_frobeniusLift_eq {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : CoordinateFamily p ι S)
    (h : MvPolynomial ι K) : ev K _ x (wittFrobeniusSubstitution p (fun _ : ι => n) K h) =
        aeval (fun l => frobeniusMap p n S (x l)) h := by
  have : (ev K _ x).comp (wittFrobeniusSubstitution p (fun _ : ι => n) K) = aeval fun l => frobeniusMap p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, aeval_X]
    show ev K _ x (coordVar p K n l) = _
    exact ev_coord_var_eq_frobenius_map hn x l
  exact DFunLike.congr_fun this h

theorem coeff_zero_frobenius_pow_mem_weight_at_most [CharP K p] {α : Type} (hn : 0 < n)
    (F : MvPolynomial α (WittVector p K)) :
    (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weightAtMost p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (evalWittPolynomial p K (fun a => wittVariables p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((frobeniusMap p n (WittCoordinatePolynomial K n α)).comp (WittVector.map (algebraMap K (WittCoordinatePolynomial K n α))))
        (fun a => coordVar p K n a) F := by
    rw [← coeff_map_frobenius, evalWittPolynomial, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((frobeniusMap p n (WittCoordinatePolynomial K n α)).comp (WittVector.map (algebraMap K (WittCoordinatePolynomial K n α))))
      (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [coeff_map_frobenius, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le16 (prod_mem_weight_at_most_sum11 _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => pow_mem_weight_le (coord_var_mem_weight_at_most_one2 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def homogenizeToDegree8 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degree_le_of_mem_support2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e)
    {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem homogenize_to_degree_is_homogeneous2 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (homogenizeToDegree8 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_of_mem_support2 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize_to_degree2 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (homogenizeToDegree8 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenizeToDegree8, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_of_mem_support2 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ),
        Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) *
        ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenize_to_degree_ne_zero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    homogenizeToDegree8 e h ≠ 0 := by
  intro H
  have := aeval_homogenize_to_degree2 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X
      (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem jet_relation_of_vanishes_on_graph {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : WittCoordinatePolynomial K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : CoordinateFamily p (α ⊕ β) S),
      (evalWittPolynomial p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, evalWittPolynomial p K (x ∘ Sum.inl) den * x (.inr l) = evalWittPolynomial p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    VanishesOnGraph p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hEvalMapInl : ∀ F, evalWittPolynomial p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (evalWittPolynomial p K (x ∘ Sum.inl) F) := by
    intro F
    have : evalWittPolynomial p K (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (evalWittPolynomial p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [evalWittPolynomial, WittVector.map_coeff]
      · simp [evalWittPolynomial, CoordinateFamily.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (CoordinateFamily.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hEvalMapInl, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hEvalMapInl, hEvalMapInl, ← hrel l, map_mul]; rfl)
  rw [← ev_map_eq] at key
  exact hj (by rw [key, map_zero])

theorem mul_mul_cancel_of_mul_eq_one {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) :
    u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero_of_is_unit {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) :
    y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem grid_boundary_coord_index_injective {σ ν φ : Type} :
    Function.Injective (GridBoundary.coordIndex4 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [GridBoundary.coordIndex4]

def gridBlockIndex {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → GridBoundary ι φ ⊕ ExceptionalFamily ζ φ
  | none => .inl (GridBoundary.boundaryFactor f s)
  | some i => .inr (some (f, s, i))

theorem grid_block_index_injective {ι ζ φ : Type} (s : Bool) (f : φ) :
    Function.Injective (gridBlockIndex (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [gridBlockIndex]

section Approximation3
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def gridWeightedSum (j : Fin 4) (s : Bool) (R' : φ → WittCoordinatePolynomial K n (Option ζ)) :
    WittCoordinatePolynomial K n (GridBoundary ι φ ⊕ ExceptionalFamily ζ φ) :=
  ∑ f, coordVar p K n (.inl (.inr (.inl (f, j)))) * pull p K n (gridBlockIndex s f) (R' f)

def scaledGridSum (R' : φ → WittCoordinatePolynomial K n (Option ζ)) : WittCoordinatePolynomial K n (GridBoundary ι φ ⊕ ExceptionalFamily ζ φ) :=
  coordVar p K n (.inl (.inr (.inr 1))) * gridWeightedSum p K n 2 true R'

def gridSumCombination (R' : φ → WittCoordinatePolynomial K n (Option ζ)) : WittCoordinatePolynomial K n (GridBoundary ι φ ⊕ ExceptionalFamily ζ φ) :=
  gridWeightedSum p K n 3 false R' + coordVar p K n (.inr none) * gridWeightedSum p K n 2 true R'

def cofactorFrobeniusMulPull {γ σ ν : Type} (c' : Option γ → WittVector p K)
    (cof : MvPolynomial (Option γ ⊕ GridBoundary (σ ⊕ ν) φ) ℤ)
    (A' : WittCoordinatePolynomial K n (Option σ)) : WittCoordinatePolynomial K n (GridBoundary (σ ⊕ ν) φ) :=
  (evalWittPolynomial p K (fun a => wittVariables p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n GridBoundary.coordIndex4 A'
end Approximation3

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds.periodWeightedCopyConstruction

namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.V periodWeightedCopyConstruction

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds

end

end

section

noncomputable section
namespace ArithmeticCore.V.QuotientAndDeterminantSizeBounds
open MvPolynomial

namespace QuotientConstruction

theorem eval_params_vars_X {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    evalParamsVars c x (X v) = Sum.elim c x v := by
  simp [evalParamsVars]

theorem eval_coeff_poly_of_linear_root {γ ι ζ φ : Type} (𝒜 : PeriodRepresentation γ ι ζ φ)
    (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : evalCoeffPoly c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c t Θ q = evalParamsVars c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = evalParamsVars c t (-𝒜.W.coeff 0) := by
    rw [evalCoeffPoly, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, evalCoeffPoly, Polynomial.eval₂_at_apply]

theorem mul_eq_iff_of_unit_cross_mul {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u)
    (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem mul_eq_iff_of_unit_cross_sub {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d)
    (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [mul_eq_iff_of_unit_cross_mul hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end QuotientConstruction

end ArithmeticCore.V.QuotientAndDeterminantSizeBounds

end

end
