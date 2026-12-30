module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittDistributions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def cf (I : Mon dep) : TruncatedDistribution p dep K N := (lcoeff K I).comp (PolynomialsDegreeLT p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeffFunctional_apply (I : Mon dep) (Q : PolynomialsDegreeLT p dep K N) : cf p K N I Q = (Q : O K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_ann {M : Submodule K (O K dep)} {φ : TruncatedDistribution p dep K N} :
    φ ∈ ann p dep K N M ↔ ∀ Q : PolynomialsDegreeLT p dep K N, (Q : O K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_truncatedPoly {I : Mon dep} (hI : deg p 1 I < N) : (monomial I 1 : O K dep) ∈ PolynomialsDegreeLT p dep K N :=
  (monomial_mem_restrictSupport K).2 (Or.inl hI)

omit [DecidableEq ι] in
theorem finite_deg_lt (N : ℝ) : {I : Mon dep | deg p 1 I < N}.Finite :=
  (finite_deg_le (p := p) N).subset fun a (h : deg p 1 a < N) => (h.le : deg p 1 a ≤ N)

omit [DecidableEq ι] in
theorem eq_sum_coeffFunctional (φ : TruncatedDistribution p dep K N) :
    φ = ∑ I ∈ (finite_deg_lt (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_truncatedPoly ((finite_deg_lt N).mem_toFinset.1 I.2)⟩ • cf p K N I.1 := by
  refine LinearMap.ext fun Q => ?_
  have hQ : Q = ∑ I ∈ (finite_deg_lt (p := p) (dep := dep) N).toFinset.attach,
      (Q : O K dep).coeff I.1 • (⟨monomial I.1 1, monomial_mem_truncatedPoly ((finite_deg_lt N).mem_toFinset.1 I.2)⟩ :
        PolynomialsDegreeLT p dep K N) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_attach _ fun I => (monomial I ((Q : O K dep).coeff I) : O K dep)]
    conv_lhs => rw [(Q : O K dep).as_sum]
    refine Finset.sum_subset (fun I hI => (Set.Finite.mem_toFinset _).2 (mem_dLt.1 Q.2 I hI)) fun I _ hI => ?_
    rw [notMem_support_iff.1 hI, map_zero]
  conv_lhs => rw [hQ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, coeffFunctional_apply, smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
theorem ann_restrictSupport (U : Set (Mon dep)) :
    ann p dep K N (restrictSupport K U) = Submodule.span K (cf p K N '' Uᶜ) := by
  apply le_antisymm
  · intro φ hφ
    rw [eq_sum_coeffFunctional φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · rw [mem_ann.1 hφ _ ((monomial_mem_restrictSupport K).2 (Or.inl hI)), zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    refine mem_ann.2 fun Q hQ => ?_
    rw [coeffFunctional_apply]
    by_contra h
    exact hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem ann_dLt : ann p dep K N (weightedDegreeLT p dep K 1 N) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  exact LinearMap.ext fun Q => mem_ann.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem ann_dGe : ann p dep K N (weightedDegreeGE p dep K 1 N) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  refine mem_ann.2 fun Q hQ => ?_
  have : Q = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun a ha => absurd (mem_dLt.1 Q.2 a ha) (not_lt.2 (mem_dGe.1 hQ a ha))
  rw [this, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem map_ann {u u' : Module.End K (PolynomialsDegreeLT p dep K N)} {g : O K dep →ₗ[K] O K dep}
    (hu : ∀ Q, (u Q : O K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q) (M : Submodule K (O K dep)) :
    (ann p dep K N M).map u.dualMap = ann p dep K N (M.comap g) := by
  apply le_antisymm
  · rintro _ ⟨φ, hφ, rfl⟩
    refine mem_ann.2 fun Q hQ => mem_ann.1 hφ (u Q) ?_
    rwa [hu]
  · intro ψ hψ
    refine ⟨u'.dualMap ψ, mem_ann.2 fun Q hQ => mem_ann.1 hψ (u' Q) ?_, LinearMap.ext fun Q => ?_⟩
    · rwa [Submodule.mem_comap, ← hu, h]
    · simp only [LinearMap.dualMap_apply, h']

def btw (p : ℕ) (a : Mon dep) : ι → ℕ := tw p (a.mapDomain rev)

variable (p dep) in
def weightedTowerDegree (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem deg_eq_wdeg_tw (ω : ι → ℝ) (a : Mon dep) : deg p ω a = weightedTowerDegree p dep ω (tw p a) := deg_eq_tw ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_rev_rev (a : Mon dep) : (a.mapDomain (rev (dep := dep))).mapDomain rev = a := by
  rw [← Finsupp.mapDomain_comp]
  have : (rev ∘ rev : Var dep → Var dep) = id := funext rev_rev
  rw [this, Finsupp.mapDomain_id]

theorem blockDeg_eq_wdeg_btw (ω : ι → ℝ) (a : Mon dep) : generatorDegree₂ p ω a = weightedTowerDegree p dep ω (btw p a) := by
  rw [btw, ← deg_eq_wdeg_tw, ← blockDeg_mapDomain_rev, mapDomain_rev_rev]

omit [Fact p.Prime] [Fintype ι] in
theorem tw_add (a b : Mon dep) : tw p (a + b) = tw p a + tw p b := funext fun _ => map_add _ _ _

omit [Fact p.Prime] [Fintype ι] in
theorem tw_zero : tw p (0 : Mon dep) = 0 := funext fun _ => map_zero _

omit [Fact p.Prime] [Fintype ι] in
theorem tw_single (v : Var dep) (s : ℕ) : tw p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  rw [tw, Finsupp.weight_single, Pi.single_apply]
  by_cases h : v.1.1 = l
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

omit [Fact p.Prime] [Fintype ι] in
theorem btw_add (a b : Mon dep) : btw p (a + b) = btw p a + btw p b := by
  rw [btw, Finsupp.mapDomain_add, tw_add, btw, btw]

omit [Fact p.Prime] [Fintype ι] in
theorem btw_zero : btw p (0 : Mon dep) = 0 := by
  rw [btw, Finsupp.mapDomain_zero, tw_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem btw_single (v : Var dep) (s : ℕ) :
    btw p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (rev v).1.2 * s) := by
  rw [btw, Finsupp.mapDomain_single, tw_single]
  rfl

omit [DecidableEq ι] in
theorem finite_setOf_blockDeg_lt (N : ℝ) : {a : Mon dep | generatorDegree₂ p 1 a < N}.Finite := by
  refine ((finite_deg_lt (p := p) (dep := dep) N).image (Finsupp.mapDomain rev)).subset fun a ha => ?_
  refine ⟨a.mapDomain rev, ?_, mapDomain_rev_rev a⟩
  rwa [Set.mem_ofPred_eq, ← blockDeg_mapDomain_rev, mapDomain_rev_rev]

omit [DecidableEq ι] in
theorem finite_bLt (N : ℝ) : Module.Finite K (blockDegreeLT p dep K 1 N) :=
  have := (finite_setOf_blockDeg_lt (p := p) (dep := dep) N).to_subtype
  Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_bLt (N : ℝ) : Module.finrank K (blockDegreeLT p dep K 1 N) = Module.finrank K (TruncatedDistribution p dep K N) := by
  rw [finrank_truncatedDistribution]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)

theorem ker_eq_bGe (π : O K dep →ₗ[K] TruncatedDistribution p dep K N) (hlt : (blockDegreeLT p dep K 1 N).map π = ⊤)
    (hge : (blockDegreeGE p dep K 1 N).map π = ⊥) : LinearMap.ker π = blockDegreeGE p dep K 1 N := by
  classical
  have hle : blockDegreeGE p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hge
  refine le_antisymm (fun φ hφ => ?_) hle
  have := finite_bLt (p := p) (dep := dep) (K := K) N
  have hinj : Function.Injective (π.domRestrict (blockDegreeLT p dep K 1 N)) := by
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_bLt N), ← LinearMap.range_eq_top,
      LinearMap.range_domRestrict, hlt]
  have hsup : blockDegreeLT p dep K 1 N ⊔ blockDegreeGE p dep K 1 N = ⊤ := by
    rw [blockDegreeLT, blockDegreeGE, restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, ← restrictSupport_univ]
    congr 1
    ext a
    simpa using lt_or_ge _ _
  obtain ⟨φ₁, h₁, φ₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : φ ∈ _ ⊔ _)
  have h0 : π φ₁ = 0 := by
    rw [LinearMap.mem_ker, map_add, LinearMap.mem_ker.1 (hle h₂), add_zero] at hφ
    exact hφ
  have : (⟨φ₁, h₁⟩ : blockDegreeLT p dep K 1 N) = 0 := hinj (by rw [map_zero]; exact h0)
  rw [show φ₁ = 0 from congrArg Subtype.val this, zero_add]
  exact h₂

end AbcFoundations.WittJets.WittPolynomials.WittDistributions
