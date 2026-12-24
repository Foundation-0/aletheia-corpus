/- Reading edition
Proves compatibility of injective Witt reindexing with weights and derivatives, defines
denominator-cleared Taylor operators and combines their required properties into a
polynomial map construction.
-/

import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.Arithmetic.W.WittInverseNumeratorSeries
import P.Arithmetic.P.PolynomialBoundsAndJacobianModels

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

def coordMap6 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : CoordIndex fun _ : σ => n) : CoordIndex fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem coordMap_injective2 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (coordMap6 n e) := by
  intro v w h
  have h₁ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : CoordIndex fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem indexWeight_mapDomain2 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : WittMultiIndex fun _ : σ => n) :
    indexWeight p ω (Finsupp.mapDomain (coordMap6 n e) a) = indexWeight p (ω ∘ e) a := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (h := fun (i : CoordIndex fun _ : ι => n) (c : ℕ) =>
      c • (ω i.1.1 * coordWeight p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem exists_of_mem_support_rename {R : Type} [CommRing R] {σ ι : Type} {n : ℕ} {e : σ → ι}
    (he : Function.Injective e) {A : MvPolynomial (CoordIndex fun _ : σ => n) R} {b : WittMultiIndex fun _ : ι => n}
    (hb : b ∈ (rename (coordMap6 n e) A).support) : ∃ a ∈ A.support, b =
        Finsupp.mapDomain (coordMap6 n e) a := by
  classical
  rw [support_rename_of_injective (coordMap_injective2 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem rename_mem_weightAtMost2 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : WittCoordinatePolynomial K n σ}
    (hA : A ∈ weightAtMost p _ K (ω ∘ e) γ) : rename (coordMap6 n e) A ∈ weightAtMost p _ K ω γ := by
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [indexWeight_mapDomain2]
  exact mem_weightAtMost_iff.1 hA a ha

theorem rename_mem_weightAtLeast {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ) {A : WittCoordinatePolynomial K n σ}
    (hA : A ∈ weightAtLeast p _ K (ω ∘ e) γ) : rename (coordMap6 n e) A ∈ weightAtLeast p _ K ω γ := by
  refine mem_weightAtLeast_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := exists_of_mem_support_rename he hb
  rw [indexWeight_mapDomain2]
  exact mem_weightAtLeast_iff.1 hA a ha

omit [Fact p.Prime] in
theorem rename_coeff_wittVariables {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (coordMap6 n e) ((wittVariables p (fun _ : σ => n) R s).coeff j) =
        (wittVariables p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem map_coeff_wittVariables {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ) (j : ℕ) :
    MvPolynomial.map g ((wittVariables p (fun _ : σ => n) R s).coeff j) =
        (wittVariables p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem pull_eq_rename (e : σ → ι) : pull p K n e = rename (coordMap6 n e) := by
  refine algHom_ext fun v => ?_
  have hIdxLt : v.1.2 < n := v.2
  simp only [pull, ev, aeval_X, rename_X]
  simp only [wittVariables, WittVector.coeff_mk, hIdxLt, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem ev_rename_fst {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : CoordinateFamily p ι S) (A : WittCoordinatePolynomial K n σ) :
    ev K _ x (rename (coordMap6 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

theorem pull_ev {κ : Type} (e : σ → ι) (r : CoordinateFamily p κ (WittCoordinatePolynomial K n σ)) (F : WittCoordinatePolynomial K n κ) :
    pull p K n e (ev K _ r F) = ev K _ (fun i =>
        WittVector.map (pull p K n e).toRingHom (r i)) F := by
  have key : (pull p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i => WittVector.map (pull p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

def renameCoeffs (e : σ → ι) : CoordPolynomial (WittCoordinatePolynomial K n σ) (fun _ : σ => n) →+* CoordPolynomial (WittCoordinatePolynomial K n ι) (fun _ : ι => n) :=
  (rename (R := WittCoordinatePolynomial K n ι) (coordMap6 n e)).toRingHom.comp
      (MvPolynomial.map (rename (R := K) (coordMap6 n e)).toRingHom)

theorem additionPullback_rename (e : σ → ι) (A : WittCoordinatePolynomial K n σ) :
    wittAdditionPullback p _ K (rename (coordMap6 n e) A) = renameCoeffs K e (wittAdditionPullback p _ K A) := by
  have h₁ : ∀ s : σ, WittVector.map (renameCoeffs K e)
      (CoordinateFamily.map (C : WittCoordinatePolynomial K n σ →+* CoordPolynomial (WittCoordinatePolynomial K n σ) (fun _ : σ => n))
      (wittVariables p (fun _ : σ => n) K) s) = CoordinateFamily.map (C : WittCoordinatePolynomial K n ι →+* CoordPolynomial (WittCoordinatePolynomial K n ι) (fun _ : ι => n))
      (wittVariables p (fun _ : ι => n) K) (e s) := by
    intro s
    ext j
    simp only [CoordinateFamily.map, WittVector.map_coeff, renameCoeffs, RingHom.comp_apply,
        AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_C, rename_C, rename_coeff_wittVariables]
  have h₂ : ∀ s : σ, WittVector.map (renameCoeffs K e) (wittVariables p (fun _ : σ => n) (WittCoordinatePolynomial K n σ) s) =
      wittVariables p (fun _ : ι => n) (WittCoordinatePolynomial K n ι) (e s) := by
    intro s
    ext j
    simp only [WittVector.map_coeff, renameCoeffs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
    rw [map_coeff_wittVariables, rename_coeff_wittVariables]
  have key : (wittAdditionPullback p (fun _ : ι => n) K).toRingHom.comp (rename (coordMap6 n e)).toRingHom =
      (renameCoeffs K e).comp (wittAdditionPullback p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [renameCoeffs, wittAdditionPullback, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, wittAdditionPullback, ev,
          aeval_X]
      rw [← WittVector.map_coeff (renameCoeffs K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem pull_derivative {e : σ → ι} (he : Function.Injective e) (I : WittMultiIndex fun _ : σ => n) (A : WittCoordinatePolynomial K n σ) :
    pull p K n e (D p K I A) = D p K (Finsupp.mapDomain (coordMap6 n e) I) (pull p K n e A) := by
  rw [pull_eq_rename]
  show rename (coordMap6 n e) ((wittAdditionPullback p _ K A).coeff I) = (wittAdditionPullback p _ K (rename (coordMap6 n e) A)).coeff _
  rw [additionPullback_rename]
  simp only [renameCoeffs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (coordMap_injective2 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem pull_frobeniusLift [Fintype σ] [Fintype ι] (e : σ → ι) (h : MvPolynomial σ K) :
    pull p K n e (wittFrobeniusSubstitution p _ K h) = wittFrobeniusSubstitution p _ K (rename e h) := by
  rw [pull_eq_rename]
  have key : (rename (coordMap6 n e)).comp (wittFrobeniusSubstitution p (fun _ : σ => n) K) =
      (wittFrobeniusSubstitution p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, rename_X, map_pow, rename_coeff_wittVariables]
  exact DFunLike.congr_fun key h

theorem map_relationSpace_le {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : CoordinateFamily p κ (WittCoordinatePolynomial K n σ))
    (r' : CoordinateFamily p κ' (WittCoordinatePolynomial K n ι)) (k : ℕ) (hOneLeE4 : Function.Injective e')
    (hr : ∀ i, ArithmeticCore.UniformSelection.Core.WittCoeffAgreement2 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) :
    (ArithmeticCore.relationSpace p K n k r).map (pull p K n e).toLinearMap ≤ ArithmeticCore.relationSpace p K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  have hF' := Submodule.mem_inf.1 hF
  refine ⟨rename (coordMap6 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact rename_mem_weightAtLeast p K hOneLeE4 1 1 (by rw [Pi.one_comp]; exact hF'.1)
  · exact rename_mem_weightAtMost2 p K hOneLeE4 1 k (by rw [Pi.one_comp]; exact hF'.2)
  · simp only [AlgHom.toLinearMap_apply]
    rw [ev_rename_fst, pull_ev]
    simp only [ev]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

end ArithmeticCore.UniformSelection.IsSplitGadget

theorem ArithmeticCore.UniformSelection.IsSplitGadget.split_gadget_property_all_levels : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    ArithmeticCore.UniformSelection.WittPolynomialInputs.HasInjectivePullbackProperties p K n := by
  intro p _ K _ _ n σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (coordMap6 n e) I, ?_, fun A =>
      pull_derivative p K he I A⟩,
    fun S _ _ x A => by rw [pull_eq_rename]; exact ev_rename_fst p K e x A, fun h => pull_frobeniusLift p K e h,
    fun e' r r' k hOneLeE4 hr => map_relationSpace_le p K e e' r r' k hOneLeE4 hr⟩
  · rw [pull_eq_rename]
    exact rename_mem_weightAtMost2 p K he τ γ hA
  · rw [indexWeight_mapDomain2, Pi.one_comp]

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

def wittWeightedDegree (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ :=
  Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) I

def indicesWeightAtMost (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (WittMultiIndex dep) :=
  (finite_index_weight_le (p := p) (dep := dep) b).toFinset

def indicesWeightBelow (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (WittMultiIndex dep) :=
  (indicesWeightAtMost p dep t).filter fun I => indexWeight p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def clearWittDenominator {ζ : Type} (k : ℕ) (R : WittCoordinatePolynomial K n ζ) : WittCoordinatePolynomial K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((wittVariables p (fun _ : Option ζ => n) K none).coeff
      0 ^ (n * (p ^ (n - 1) * k - wittWeightedDegree p a)) *
    ev K _ (fun w => wittVariables p (fun _ : Option ζ => n) K (some w) * wittInverseNumerator n
        (wittVariables p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

end

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def positiveFilteredSpan {ι κ : Type} (w : ℝ) (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) : Submodule K (WittCoordinatePolynomial K n ι) :=
  (exactWeight p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def evaluatedDenominator : WittVector p (WittCoordinatePolynomial K n (α ⊕ β)) := evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) den

def graphSubstitution2 : CoordinateFamily p (α ⊕ β) (WittCoordinatePolynomial K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -wittInverseNumerator n (evaluatedDenominator p K n den)

def taylorOperator2 [Finite α] [Finite β] (t : ℕ) : WittCoordinatePolynomial K n (α ⊕ β) →ₗ[K] WittCoordinatePolynomial K n (α ⊕ β) :=
  ∑ I ∈ indicesWeightBelow p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((evaluatedDenominator p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - wittWeightedDegree p I)) *
      ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

def HasTruncatedInverseIdentity : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ)
    (D : WittVector p S),
  WittCoeffAgreement2 n (D * wittInverseNumerator n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def HasInverseNumeratorWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (WittCoordinatePolynomial K n ι)),
  (∀ j < n, D.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittInverseNumerator n D).coeff j ∈ weightAtMost p _ K ω
      (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittInverseNumerator n D).coeff j ∈ weightAtMost p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def RelationCoeffWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ)
  (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      ∀ j < n,
    (evaluatedDenominator p K n (β := β) den).coeff j ∈ weightAtMost p _ K τ
        (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weightAtMost p _ K τ
        (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def HasWittProductCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (ι κ : Type) (r : CoordinateFamily p κ (WittCoordinatePolynomial K n ι)) (i : κ)
  (Z : WittVector p (WittCoordinatePolynomial K n ι)) (ω : ι → ℝ) (γ : ℝ),
      (∀ j < n, Z.coeff j ∈ weightAtMost p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ positiveFilteredSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weightAtMost p _ K ω
      (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def HasQuotientCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (graphSubstitution2 p K n den num (.inr l)).coeff j ∈
      positiveFilteredSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weightAtMost p _ K 1
          (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def QuotientCoeffBoundOfWeightBounds : Prop := HasInverseNumeratorWeightBounds → RelationCoeffWeightBound → HasWittProductCoeffBound → HasQuotientCoeffBound

def HasClearedTaylorVanishing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ)
  (A : WittCoordinatePolynomial K n (α ⊕ β)),
  0 < n → denominatorFrobeniusPower p K n (β := β) den ≠ 0 → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
  ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - wittWeightedDegree p I)) * ev K _ (graphSubstitution2 p K n den num)
        (monomial I 1)) = 0

def TaylorVanishingOfInverseIdentity : Prop := HasTruncatedInverseIdentity → HasClearedTaylorVanishing

def HasTaylorPullbackLinearity : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ)
  (N : WittCoordinatePolynomial K n α) (A : WittCoordinatePolynomial K n (α ⊕ β)),
  taylorOperator2 p K n den num t (pull p K n .inl N * A) =
      pull p K n .inl N * taylorOperator2 p K n den num t A

def HasTaylorValueAtOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ),
      0 < n → 0 < t →
  taylorOperator2 p K n den num t 1 = denominatorFrobeniusPower p K n (β := β) den ^ (n * t)

def TaylorOperatorWeightBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : WittCoordinatePolynomial K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
      A ∈ weightAtMost p _ K τ γ →
    taylorOperator2 p K n den num t A ∈ weightAtMost p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def TaylorOperatorReduction : Prop := HasInverseNumeratorWeightBounds → RelationCoeffWeightBound → TaylorOperatorWeightBound

def HasTaylorThickeningBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ),
      0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → denominatorFrobeniusPower p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : WittCoordinatePolynomial K n (α ⊕ β)), t ≤ b → A ∈ weightAtMost p _ K 1 b → VanishesOnGraph p K n den num A →
    denominatorFrobeniusPower p K n (β := β) den ^ (n * (b - t)) * taylorOperator2 p K n den num t A ∈
      squareThickening p K n t b (rel p K n den num) * weightAtMost p _ K 1 (b + n * c * b : ℕ)

def TaylorThickeningOfCoeffBounds : Prop := HasClearedTaylorVanishing → HasQuotientCoeffBound → RelationCoeffWeightBound → HasTaylorThickeningBound

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

theorem polynomial_map_of_taylor_properties (hE : HasTruncatedInverseIdentity) (hD : HasInverseNumeratorWeightBounds) (hR : RelationCoeffWeightBound)
    (hW : HasWittProductCoeffBound)
    (hC : QuotientCoeffBoundOfWeightBounds) (hT : TaylorVanishingOfInverseIdentity) (hP : HasTaylorPullbackLinearity) (h1 : HasTaylorValueAtOne)
    (hApproximation12 : TaylorOperatorReduction) (hRT : TaylorThickeningOfCoeffBounds) :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), DenominatorClearingOperator p K n den num := by
  intro p _ K _ _ n α β _ _ den num c t hn ht hden hnum hC2
  exact ⟨taylorOperator2 p K n den num t, fun N A => hP p K n α β den num t N A,
      h1 p K n α β den num t hn ht,
    fun τ t₀ γ A h0 hτ hA => hApproximation12 hD hR p K n α β den num c t hn hden hnum τ t₀ γ A h0 hτ hA,
    fun b A hb hA hV => hRT (hT hE) (hC hD hR hW) hR p K n α β den num c t hn ht hden hnum hC2 b A
        hb hA hV⟩

theorem assemble_quantitative_inputs
    (hR : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α]
        [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)), DenominatorClearingOperator p K n den num)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasRelationDerivativeBound p K n)
    (hB : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasPowerDerivativeBounds p K n)
    (hP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HasInjectivePullbackProperties p K n)
    (hC : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), HomogenizationProperty p K n) : QuantitativeInputs :=
  fun p _ K _ _ n => ⟨fun α β _ _ den num => hR p K n α β den num, hT p K n, hB p K n, hP p K n,
      hC p K n⟩

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.WittPolynomialInputs ArithmeticCore.UniformSelection.Core

theorem quotient_coeff_bound_of_weight_bounds : QuotientCoeffBoundOfWeightBounds := by
  intro hInv hAuxInput hAuxBound p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (evaluatedDenominator p K n (β := β) den).coeff j ∈
      weightAtMost p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (hAuxInput p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hInvSpecialized := fun j hj => (hInv p K n (α ⊕ β) 1 c (evaluatedDenominator p K n (β := β) den) hD j hj).2
  exact hAuxBound p K n (α ⊕ β) β (rel p K n den num) l (-wittInverseNumerator n (evaluatedDenominator p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hInvSpecialized j hj

end ArithmeticCore.UniformSelection.IsSplitGadget

end

end
