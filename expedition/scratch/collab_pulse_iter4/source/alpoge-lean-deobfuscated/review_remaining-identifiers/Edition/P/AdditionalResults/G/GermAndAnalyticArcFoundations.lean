/- Reading edition
Establishes basic facts about ultrafilter germs and real-analytic arcs on (0,1), including
algebraic closedness, polynomial transfer, countable zeros, integral domain structure, and
a derivation extended to the fraction field.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.GermAnalyticFoundations

open Filter Polynomial Set Topology

noncomputable section

theorem germ_exists_rep {β : Type} (g : Germs β) : ∃ f : ℕ → β, (f : Germs β) = g :=
  Filter.Germ.inductionOn g fun f => ⟨f, rfl⟩

theorem germ_coe_eq_zero_iff {β : Type} [Zero β] (f : ℕ → β) :
    (f : Germs β) = 0 ↔ ∀ᶠ m in hyp, f m = 0 := by
  show (f : Germs β) = ((0 : ℕ → β) : Germs β) ↔ _
  exact Filter.Germ.coe_eq

theorem germMap_coe {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (g : ℕ → A) :
    germMap f (g : Germs A) = ((fun m => f (g m) : ℕ → B) : Germs B) := rfl

theorem germMap_injective_holds : ModularFiniteness.Z.GermMapInjective := ModularFiniteness.Z.germMap_injective

theorem germ_algClosed_holds : ModularFiniteness.Z.closureStep := by
  intro C _ _
  refine IsAlgClosed.of_exists_root _ fun p hMonic hirr => ?_
  have hDegPos : 0 < p.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirr)
  choose rep hrep using fun g : Germs C => germ_exists_rep g
  let q : ℕ → C[X] := fun m =>
    X ^ p.natDegree + ∑ i : Fin p.natDegree, Polynomial.C (rep (p.coeff i) m) * X ^ (i : ℕ)
  have hDegNe : ∀ m, (q m).degree ≠ 0 := by
    intro m
    have h1 : (q m).degree = (p.natDegree : WithBot ℕ) := by
      simp only [q]
      rw [Polynomial.degree_add_eq_left_of_degree_lt
        (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt _),
        Polynomial.degree_X_pow]
    rw [h1]
    exact_mod_cast hDegPos.ne'
  choose r hr using fun m => IsAlgClosed.exists_root (q m) (hDegNe m)
  have hSumZero10 : (r ^ p.natDegree + ∑ i : Fin p.natDegree, rep (p.coeff i) * r ^ (i : ℕ) : ℕ → C) = 0 := by
    funext m
    have := hr m
    simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at this
    simpa [Finset.sum_apply] using this
  have hg := congrArg (Filter.Germ.coeRingHom hyp) hSumZero10
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, Filter.Germ.coe_coeRingHom] at hg
  simp only [hrep] at hg
  refine ⟨(r : Germs C), ?_⟩
  conv_lhs => rw [hMonic.as_sum]
  rw [Finset.sum_range]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  exact hg

theorem germ_constants_holds : ModularFiniteness.Z.GermDerivationConstants := by
  intro C F _ _ _ D hD f hf
  obtain ⟨g, rfl⟩ := germ_exists_rep f
  classical
  have hEventually33 : ∀ᶠ m in hyp, D (g m) = 0 := by
    have : ((D ∘ g : ℕ → F) : Germs F) = 0 := by rw [← Filter.Germ.map_coe]; exact hf
    exact (germ_coe_eq_zero_iff _).1 this
  refine ⟨((fun m => if h : D (g m) = 0 then Classical.choose (hD _ h) else 0 : ℕ → C) : Germs C), ?_⟩
  rw [germMap_coe]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [hEventually33] with m hm
  simp only [dif_pos hm]
  exact Classical.choose_spec (hD _ hm)

theorem germ_derivation_exists_holds : ModularFiniteness.Z.GermDerivationExists := by
  intro C F _ _ _ D
  letI : Algebra (Germs C) (Germs F) := (germMap (algebraMap C F)).toAlgebra
  refine ⟨{ toFun := Filter.Germ.map D
            map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
              congrArg Filter.Germ.ofFun (funext fun m => D.map_add (u m) (v m))
            map_smul' := fun c u => Filter.Germ.inductionOn₂ c u fun c u =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (algebraMap C F (c m) * u m) = c m • D (u m)
                rw [Algebra.smul_def, D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul])
            map_one_eq_zero' := congrArg Filter.Germ.ofFun (funext fun _ => D.map_one_eq_zero)
            leibniz' := fun a b => Filter.Germ.inductionOn₂ a b fun a b =>
              congrArg Filter.Germ.ofFun (funext fun m => by
                show D (a m * b m) = a m * D (b m) + b m * D (a m)
                rw [D.leibniz, smul_eq_mul, smul_eq_mul]) }, fun f => rfl⟩

theorem sum_monomial_eq_zero_iff {R σ : Type} [CommSemiring R] (S : Finset (σ →₀ ℕ))
    (a : (σ →₀ ℕ) → R) :
    (∑ s ∈ S, MvPolynomial.monomial s (a s)) = 0 ↔ ∀ s ∈ S, a s = 0 := by
  classical
  constructor
  · intro h s hs
    have := congrArg (fun p : MvPolynomial _ _ => p.coeff s) h
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hs] using this
  · intro h
    exact Finset.sum_eq_zero fun s hs => by rw [h s hs, map_zero]

theorem eval_sum_monomial_germ {C F σ : Type} [Field C] [Field F] [Algebra C F] (S : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → ℕ → C) (y : ℕ → σ → F) :
    MvPolynomial.eval₂ (germMap (algebraMap C F)) (fun i => (Filter.Germ.ofFun (fun m => y m i) : Germs F))
      (∑ s ∈ S, MvPolynomial.monomial s (Filter.Germ.ofFun (c s) : Germs C)) =
    Filter.Germ.ofFun (fun m =>
      MvPolynomial.eval₂ (algebraMap C F) (y m) (∑ s ∈ S, MvPolynomial.monomial s (c s m))) := by
  have hSumZero10 : (fun m => MvPolynomial.eval₂ (algebraMap C F) (y m)
      (∑ s ∈ S, MvPolynomial.monomial s (c s m))) =
      ∑ s ∈ S, (fun m => algebraMap C F (c s m)) * s.prod (fun n e => (fun m => y m n) ^ e) := by
    funext m
    simp [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, Finset.sum_apply, Finsupp.prod,
      Finset.prod_apply]
  rw [hSumZero10]
  show _ = Filter.Germ.coeRingHom hyp _
  simp only [map_sum, map_mul, map_finsuppProd, map_pow, Filter.Germ.coe_coeRingHom,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, germMap_coe]

theorem germ_poly_transfer_holds : ModularFiniteness.Z.GermPolynomialTransfer := by
  intro C F _ _ _ σ _ S c y
  constructor
  · rw [Ne, sum_monomial_eq_zero_iff]
    simp only [germ_coe_eq_zero_iff]
    rw [← Filter.eventually_all_finset, ← (Filter.hyperfilter ℕ).eventually_not]
    simp only [Ne, sum_monomial_eq_zero_iff]
  · rw [eval_sum_monomial_germ, germ_coe_eq_zero_iff]

theorem ultrafilter_finite_const_holds : ModularFiniteness.Z.UltrafilterFiniteRangeConst := by
  intro β _ f
  by_contra h
  have h1 := not_exists.1 h
  have h2 : ∀ b : β, ∀ᶠ m in hyp, f m ≠ b := fun b => (Filter.hyperfilter ℕ).eventually_not.2 (h1 b)
  have h3 : ∀ᶠ m in hyp, ∀ b : β, f m ≠ b := Filter.eventually_all.2 h2
  obtain ⟨m, hm⟩ := h3.exists
  exact hm (f m) rfl

theorem mem_analytic_iff {f : OpenUnitInterval → ℂ} :
    f ∈ EntrywiseAnalyticAt ↔ ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t := Iff.rfl

def cellsFromWires : OpenUnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem ne_zero_iff_exists2 (f : EntrywiseAnalyticAt) : f ≠ 0 ↔ ∃ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t ≠ 0 := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (Subtype.ext (funext h'))
  · rintro ⟨t, ht⟩ rfl
    exact ht rfl

theorem analytic_eventually_ne_zero {F : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1)) (h : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ∀ᶠ z in 𝓝[≠] p, F z ≠ 0 := by
  rcases (hF p hp).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    obtain ⟨t, ht, hNotZero⟩ := h
    exact hNotZero (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hp h0 ht)
  · exact h0

theorem exists_nonzero_rep {f : EntrywiseAnalyticAt} (hf : f ≠ 0) {F : ℝ → ℂ} (hFEq12 : ∀ t : OpenUnitInterval, (f : OpenUnitInterval → ℂ) t = F t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
  obtain ⟨t, ht⟩ := (ne_zero_iff_exists2 f).1 hf
  exact ⟨t, t.2, by rwa [← hFEq12]⟩

theorem analytic_domain_holds : ModularFiniteness.Z.AnalyticAlgebraIsDomain := by
  letI : Nontrivial EntrywiseAnalyticAt := ⟨⟨0, 1, fun h => by
      have := congrArg (fun f : EntrywiseAnalyticAt => (f : OpenUnitInterval → ℂ) cellsFromWires) h
      simp at this⟩⟩
  letI : NoZeroDivisors EntrywiseAnalyticAt := ⟨fun {f g} hfg => by
      by_contra hNonzero
      push Not at hNonzero
      obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 f.2
      obtain ⟨G, hG, hGEq19⟩ := mem_analytic_iff.1 g.2
      have e1 := analytic_eventually_ne_zero hF (exists_nonzero_rep hNonzero.1 hFEq12) cellsFromWires.2
      have e2 := analytic_eventually_ne_zero hG (exists_nonzero_rep hNonzero.2 hGEq19) cellsFromWires.2
      have hNearIoo : ∀ᶠ z in 𝓝[≠] (cellsFromWires : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds cellsFromWires.2)
      obtain ⟨z, hZMem, hz2, hz3⟩ := (e1.and (e2.and hNearIoo)).exists
      have := congrArg (fun h : EntrywiseAnalyticAt => (h : OpenUnitInterval → ℂ) ⟨z, hz3⟩) hfg
      simp only [Subalgebra.coe_mul, Pi.mul_apply, hFEq12, hGEq19, ZeroMemClass.coe_zero, Pi.zero_apply,
        mul_eq_zero] at this
      rcases this with h | h
      exacts [hZMem h, hz2 h]⟩
  exact NoZeroDivisors.to_isDomain _

theorem analytic_zeros_countable_holds : ModularFiniteness.Z.countableZeros := by
  intro f hf hNonzero
  obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 hf
  have hF' : ∃ t ∈ Ioo (0 : ℝ) 1, F t ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext fun t => by rw [hFEq12]; exact h t t.2)
  let Z : Set ℝ := {x | x ∈ Ioo (0 : ℝ) 1 ∧ F x = 0}
  have hDiscrete : DiscreteTopology Z := by
    rw [discreteTopology_subtype_iff]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    exact (analytic_eventually_ne_zero hF hF' hx.1).mono fun z hz hzMem => hz hzMem.2
  have hZc : Z.Countable := Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (hZc.preimage Subtype.val_injective).mono ?_
  intro t ht
  exact ⟨t.2, by rw [← hFEq12]; exact ht⟩

theorem nonconst_transcendental_holds : ModularFiniteness.Z.NonconstantAnalyticTranscendental := by
  haveI : IsDomain EntrywiseAnalyticAt := analytic_domain_holds
  rintro f ⟨s, t, hst⟩ ⟨p, hp0, hpf⟩
  have hsplit := IsAlgClosed.splits p
  rw [hsplit.eq_prod_roots] at hpf
  simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def,
    map_sub, Polynomial.aeval_X] at hpf
  rcases mul_eq_zero.1 hpf with h | h
  · exact hp0 (Polynomial.leadingCoeff_eq_zero.1 ((map_eq_zero_iff _ (algebraMap ℂ EntrywiseAnalyticAt).injective).1 h))
  · obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have hFEq : f = algebraMap ℂ EntrywiseAnalyticAt a := sub_eq_zero.1 ha
    apply hst
    rw [hFEq]
    simp

section IsSpanQuotient

variable {R A K : Type} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra R K] [IsScalarTower R A K]

def quotientDeriv (K : Type) [Field K] [Algebra A K] (d : Derivation R A A) (a b : A) : K :=
  (algebraMap A K (d a) * algebraMap A K b - algebraMap A K a * algebraMap A K (d b)) /
    algebraMap A K b ^ 2

omit [Algebra R K] [IsScalarTower R A K] in
theorem algebraMap_ne_zero5 {b : A} (hb : b ≠ 0) : algebraMap A K b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hb

omit [Algebra R K] [IsScalarTower R A K] in
theorem quotientDeriv_well_defined (d : Derivation R A A) {u : K} {a b a' b' : A} (hb : b ≠ 0) (hb' : b' ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) (h' : u * algebraMap A K b' = algebraMap A K a') :
    quotientDeriv K d a b = quotientDeriv K d a' b' := by
  have hB := algebraMap_ne_zero5 (K := K) hb
  have hB' := algebraMap_ne_zero5 (K := K) hb'
  have hab : a * b' = a' * b := IsFractionRing.injective A K (by
    rw [map_mul, map_mul, ← h, ← h']; ring)
  have hd := congrArg (algebraMap A K) (congrArg d hab)
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at hd
  unfold quotientDeriv
  rw [div_eq_div_iff (pow_ne_zero 2 hB) (pow_ne_zero 2 hB')]
  rw [← h, ← h'] at hd ⊢
  linear_combination (algebraMap A K b * algebraMap A K b') * hd

def fractionDeriv (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (d : Derivation R A A) (u : K) : K :=
  quotientDeriv K d (IsLocalization.surj (nonZeroDivisors A) u).choose.1
    ((IsLocalization.surj (nonZeroDivisors A) u).choose.2 : A)

omit [Algebra R K] [IsScalarTower R A K] in
theorem fractionDeriv_eq (d : Derivation R A A) {u : K} {a b : A} (hb : b ≠ 0)
    (h : u * algebraMap A K b = algebraMap A K a) : fractionDeriv K d u = quotientDeriv K d a b :=
  quotientDeriv_well_defined d (nonZeroDivisors.ne_zero (IsLocalization.surj (nonZeroDivisors A) u).choose.2.2) hb
    (IsLocalization.surj (nonZeroDivisors A) u).choose_spec h

theorem exists_fraction_derivation (d : Derivation R A A) :
    ∃ D : Derivation R K K, (∀ a : A, D (algebraMap A K a) = algebraMap A K (d a)) ∧
      ∀ (u : K) (a b : A), b ≠ 0 → u * algebraMap A K b = algebraMap A K a → D u = quotientDeriv K d a b := by
  refine ⟨{ toFun := fractionDeriv K d
            map_add' := ?_
            map_smul' := ?_
            map_one_eq_zero' := ?_
            leibniz' := ?_ }, ?_, fun u a b hb h => fractionDeriv_eq d hb h⟩
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hWitness⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMap_ne_zero5 (K := K) hb
    have hB' := algebraMap_ne_zero5 (K := K) hb'
    have huv : (u + v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * b' + a' * b) := by
      simp only [map_mul, map_add]; rw [← hu, ← hWitness]; ring
    show fractionDeriv K d (u + v) = fractionDeriv K d u + fractionDeriv K d v
    rw [fractionDeriv_eq d (mul_ne_zero hb hb') huv, fractionDeriv_eq d hb hu, fractionDeriv_eq d hb' hWitness]
    unfold quotientDeriv
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro r u
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    have hb := nonZeroDivisors.ne_zero b.2
    have hB := algebraMap_ne_zero5 (K := K) hb
    have hMulEq : (r • u) * algebraMap A K (b : A) = algebraMap A K (algebraMap R A r * a) := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A K, map_mul, ← hu]; ring
    show fractionDeriv K d (r • u) = (RingHom.id R r) • fractionDeriv K d u
    rw [fractionDeriv_eq d hb hMulEq, fractionDeriv_eq d hb hu, RingHom.id_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply R A K]
    have hdr : d (algebraMap R A r * a) = algebraMap R A r * d a := by
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    unfold quotientDeriv
    rw [hdr]
    simp only [map_mul]
    field_simp
  · show fractionDeriv K d 1 = 0
    rw [fractionDeriv_eq d one_ne_zero (by simp : (1 : K) * algebraMap A K 1 = algebraMap A K 1)]
    simp [quotientDeriv]
  · intro u v
    obtain ⟨⟨a, b⟩, hu⟩ := IsLocalization.surj (nonZeroDivisors A) u
    obtain ⟨⟨a', b'⟩, hWitness⟩ := IsLocalization.surj (nonZeroDivisors A) v
    have hb := nonZeroDivisors.ne_zero b.2
    have hb' := nonZeroDivisors.ne_zero b'.2
    have hB := algebraMap_ne_zero5 (K := K) hb
    have hB' := algebraMap_ne_zero5 (K := K) hb'
    have huv : (u * v) * algebraMap A K ((b : A) * b') = algebraMap A K (a * a') := by
      rw [map_mul, map_mul, ← hu, ← hWitness]; ring
    show fractionDeriv K d (u * v) = u • fractionDeriv K d v + v • fractionDeriv K d u
    rw [fractionDeriv_eq d (mul_ne_zero hb hb') huv, fractionDeriv_eq d hb hu, fractionDeriv_eq d hb' hWitness,
      smul_eq_mul, smul_eq_mul, eq_div_of_mul_eq hB hu, eq_div_of_mul_eq hB' hWitness]
    unfold quotientDeriv
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul]
    field_simp
    ring
  · intro a
    show fractionDeriv K d _ = _
    rw [fractionDeriv_eq d one_ne_zero (by simp : algebraMap A K a * algebraMap A K 1 = algebraMap A K a)]
    simp [quotientDeriv]

end IsSpanQuotient

theorem extendByZero_eventuallyEq {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hFEq12 : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    extendByZero14 f =ᶠ[𝓝 (t : ℝ)] F := by
  filter_upwards [isOpen_Ioo.mem_nhds t.2] with x hx
  simp only [extendByZero14, dif_pos hx]
  exact hFEq12 ⟨x, hx⟩

theorem derivative_eq_deriv {f : OpenUnitInterval → ℂ} {F : ℝ → ℂ} (hFEq12 : ∀ t : OpenUnitInterval, f t = F t) (t : OpenUnitInterval) :
    intervalDeriv f t = deriv F t := (extendByZero_eventuallyEq hFEq12 t).deriv_eq

theorem arcDeriv_mem {f : OpenUnitInterval → ℂ} (hf : f ∈ EntrywiseAnalyticAt) : intervalDeriv f ∈ EntrywiseAnalyticAt := by
  obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 hf
  exact mem_analytic_iff.2 ⟨deriv F, hF.deriv, derivative_eq_deriv hFEq12⟩

def dimension_formula : Derivation ℂ EntrywiseAnalyticAt EntrywiseAnalyticAt where
  toFun f := ⟨intervalDeriv f, arcDeriv_mem f.2⟩
  map_add' f g := by
    obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 f.2
    obtain ⟨G, hG, hGEq19⟩ := mem_analytic_iff.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f + g : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = (F + G) t := fun t => by simp [hFEq12, hGEq19]
    apply Subtype.ext
    funext t
    show intervalDeriv ((f + g : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = intervalDeriv f t + intervalDeriv g t
    rw [derivative_eq_deriv hfg, derivative_eq_deriv hFEq12, derivative_eq_deriv hGEq19,
      deriv_add (hF t t.2).differentiableAt (hG t t.2).differentiableAt]
  map_smul' c f := by
    obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 f.2
    have hcf : ∀ t : OpenUnitInterval, ((c • f : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = (fun x => c * F x) t := fun t => by
      simp [hFEq12]
    apply Subtype.ext
    funext t
    show intervalDeriv ((c • f : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = c * intervalDeriv f t
    rw [derivative_eq_deriv (F := fun x => c * F x) hcf, derivative_eq_deriv hFEq12, deriv_const_mul c (hF t t.2).differentiableAt]
  map_one_eq_zero' := by
    have h1 : ∀ t : OpenUnitInterval, ((1 : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = (fun _ : ℝ => (1 : ℂ)) t := fun t => rfl
    apply Subtype.ext
    funext t
    show intervalDeriv ((1 : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = 0
    rw [derivative_eq_deriv (F := fun _ : ℝ => (1 : ℂ)) h1, deriv_const]
  leibniz' f g := by
    obtain ⟨F, hF, hFEq12⟩ := mem_analytic_iff.1 f.2
    obtain ⟨G, hG, hGEq19⟩ := mem_analytic_iff.1 g.2
    have hfg : ∀ t : OpenUnitInterval, ((f * g : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = (F * G) t := fun t => by simp [hFEq12, hGEq19]
    apply Subtype.ext
    funext t
    show intervalDeriv ((f * g : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) t = (f : OpenUnitInterval → ℂ) t * intervalDeriv g t + (g : OpenUnitInterval → ℂ) t * intervalDeriv f t
    rw [derivative_eq_deriv hfg, derivative_eq_deriv hFEq12, derivative_eq_deriv hGEq19,
      deriv_mul (hF t t.2).differentiableAt (hG t t.2).differentiableAt, hFEq12, hGEq19]
    ring

theorem arcDerivation_apply (f : EntrywiseAnalyticAt) : ((dimension_formula f : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) = intervalDeriv f := rfl

theorem eq_const_mul_of_wronskian {F G : ℝ → ℂ} (hF : AnalyticOnNhd ℝ F (Ioo 0 1))
    (hG : AnalyticOnNhd ℝ G (Ioo 0 1)) (hGNeZero2 : ∃ t ∈ Ioo (0 : ℝ) 1, G t ≠ 0)
    (hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv F t * G t = F t * deriv G t) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1, F t = c * G t := by
  obtain ⟨t0, hTZeroMem, hGNe⟩ := hGNeZero2
  have hEventually33 : ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 ∧ G t ≠ 0 :=
    (show ∀ᶠ t in 𝓝 t0, t ∈ Ioo (0 : ℝ) 1 from isOpen_Ioo.mem_nhds hTZeroMem).and ((hG t0 hTZeroMem).continuousAt.eventually_ne hGNe)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEventually33
  have heq : EqOn (F / G) (fun _ => F t0 / G t0) (Metric.ball t0 ε) := by
    apply IsOpen.eqOn_of_deriv_eq Metric.isOpen_ball (convex_ball t0 ε).isPreconnected
    · intro t ht
      exact ((hF t (hball t ht).1).differentiableAt.div (hG t (hball t ht).1).differentiableAt
        (hball t ht).2).differentiableWithinAt
    · exact differentiableOn_const _
    · intro t ht
      obtain ⟨h1, h2⟩ := hball t ht
      have hd := ((hF t h1).differentiableAt.hasDerivAt).div ((hG t h1).differentiableAt.hasDerivAt) h2
      rw [hd.deriv, deriv_const, hW t h1, sub_self, zero_div]
    · exact Metric.mem_ball_self hε
    · rfl
  have hH : AnalyticOnNhd ℝ (fun t => F t - F t0 / G t0 * G t) (Ioo 0 1) :=
    hF.sub (analyticOnNhd_const.mul hG)
  have hz : (fun t => F t - F t0 / G t0 * G t) =ᶠ[𝓝 t0] 0 := by
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have h1 := heq ht
    have h2 := (hball t ht).2
    simp only [Pi.div_apply] at h1
    rw [div_eq_iff h2] at h1
    simp [← h1]
  refine ⟨F t0 / G t0, fun t ht => ?_⟩
  have := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo hTZeroMem hz ht
  simpa [sub_eq_zero] using this

theorem analytic_fraction_derivation_holds : ModularFiniteness.Z.AnalyticFractionDerivation := by
  intro inst
  obtain ⟨D, hD1, hDSpec⟩ := exists_fraction_derivation (R := ℂ) (A := EntrywiseAnalyticAt) (K := FractionRing EntrywiseAnalyticAt) dimension_formula
  refine ⟨D, fun f => ⟨dimension_formula f, rfl, hD1 f⟩, ?_⟩
  intro u hu
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors EntrywiseAnalyticAt) u
  have hb : (b : EntrywiseAnalyticAt) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hB := algebraMap_ne_zero5 (K := FractionRing EntrywiseAnalyticAt) hb
  rw [hDSpec u a b hb hab] at hu
  have hw : dimension_formula a * (b : EntrywiseAnalyticAt) = a * dimension_formula b := by
    unfold quotientDeriv at hu
    rw [div_eq_zero_iff, sub_eq_zero] at hu
    rcases hu with hu | hu
    · exact IsFractionRing.injective EntrywiseAnalyticAt (FractionRing EntrywiseAnalyticAt) (by rw [map_mul, map_mul]; exact hu)
    · exact absurd ((pow_eq_zero_iff two_ne_zero).1 hu) hB
  obtain ⟨A', hA', hAEq⟩ := mem_analytic_iff.1 a.2
  obtain ⟨B', hB', hBEq⟩ := mem_analytic_iff.1 (b : EntrywiseAnalyticAt).2
  have hW : ∀ t ∈ Ioo (0 : ℝ) 1, deriv A' t * B' t = A' t * deriv B' t := by
    intro t ht
    have := congrArg (fun g : EntrywiseAnalyticAt => (g : OpenUnitInterval → ℂ) ⟨t, ht⟩) hw
    simp only [Subalgebra.coe_mul, Pi.mul_apply, arcDerivation_apply] at this
    rwa [derivative_eq_deriv hAEq, derivative_eq_deriv hBEq, hAEq, hBEq] at this
  obtain ⟨c, hc⟩ := eq_const_mul_of_wronskian hA' hB' (exists_nonzero_rep hb hBEq) hW
  refine ⟨c, ?_⟩
  have hac : a = algebraMap ℂ EntrywiseAnalyticAt c * (b : EntrywiseAnalyticAt) := by
    apply Subtype.ext
    funext t
    simp [hAEq, hBEq, hc t t.2]
  apply mul_right_cancel₀ hB
  rw [hab, hac, map_mul, ← IsScalarTower.algebraMap_apply]

end

end ModularFiniteness.Z.GermAnalyticFoundations
