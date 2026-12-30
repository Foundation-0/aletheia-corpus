module

public import AbcConjecture.Foundations.WittJets.LengthDimension.BlockMonomialAction
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ShiftOperators
open MvPolynomial

theorem exists_aeval {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A) (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range ν)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  let A' : Type := Algebra.adjoin K (Set.range ν)
  let _ : CommRing A' := { (inferInstance : Ring A') with mul_comm := hcomm.is_comm.comm }
  let f : A' →ₐ[K] A := (Algebra.adjoin K (Set.range ν)).val
  refine ⟨f.comp (aeval fun a => (⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A')), fun a => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl

theorem exists_basis {K V σ : Type} [Field K] [AddCommGroup V] [Module K V] (π : MvPolynomial σ K →ₗ[K] V)
    (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π) (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have span : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) = restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) :=
    (basisMonomials σ K).linearIndependent.comp (fun a : s => a.1) Subtype.val_injective
  have dis : Disjoint (restrictSupport K s) (restrictSupport K sᶜ) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hx' ha (hx ha)
  have cod : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, Set.union_compl_self, restrictSupport_univ]
  refine ⟨Module.Basis.mk (li.map (f := π) (by rwa [span, ker])) ?_, fun a => Module.Basis.mk_apply _ _ a⟩
  rw [Set.range_comp, ← Submodule.map_span, span, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← cod,
    Submodule.map_sup, ← ker]
  exact sup_le le_rfl (fun _ ⟨x, hx, e⟩ => by rw [← e, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WittPolynomials.Mon dep →₀ E}

theorem commute_of_mem (h : WittPolynomials.IsRep p K t) {Q Q' : (ι → ℕ) → Prop} {x y : E} (hx : x ∈ WittPolynomials.piece p K t Q)
    (hy : y ∈ WittPolynomials.piece p K t Q') : Commute x y := by
  refine Commute.span_right ?_ y hy
  rintro _ ⟨J, -, rfl⟩
  refine Commute.span_left ?_ x hx
  rintro _ ⟨I, -, rfl⟩
  exact h.commute I J

omit [DecidableEq ι] [Infinite K] in
theorem map_monomial (μ : WittPolynomials.O K dep →ₐ[K] E) (a : WittPolynomials.Mon dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)

omit [Fact p.Prime] in
theorem blockDegree_eq_sum (ω : ι → ℝ) (a : WittPolynomials.Mon dep) : WittPolynomials.generatorDegree₂ p ω a = ∑ l, ω l * WittPolynomials.generatorDegree₂ p (WittPolynomials.towerIndicator {l}) a := by
  simp only [WittPolynomials.generatorDegree₂, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [WittPolynomials.towerIndicator, hl.symm]) (by simp)]
  simp only [WittPolynomials.towerIndicator, Finset.mem_singleton, ite_true, nsmul_eq_mul]
  ring

omit [Fact p.Prime] in
theorem bdeg_eq_of_bdeg_indicator_eq {s a : WittPolynomials.Mon dep} (h : ∀ l, WittPolynomials.generatorDegree₂ p (WittPolynomials.towerIndicator {l}) s = WittPolynomials.generatorDegree₂ p (WittPolynomials.towerIndicator {l}) a) (ω : ι → ℝ) :
    WittPolynomials.generatorDegree₂ p ω s = WittPolynomials.generatorDegree₂ p ω a := by
  simp only [blockDegree_eq_sum ω, h]

end AbcFoundations.WittJets.AutomorphicFormDictionary.ShiftOperators
