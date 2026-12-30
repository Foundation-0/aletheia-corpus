module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittDistributions.Generators

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittDistributions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K] {N : ℝ}

theorem D_eq_zero {I : Mon dep} (hI : N ≤ deg p 1 I) (Q : PolynomialsDegreeLT p dep K N) : D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨b, hb, hab⟩ := tw_D ha
  have h1 : deg p 1 b = deg p 1 (a + I) := by rw [deg_eq_wdeg_tw, deg_eq_wdeg_tw, hab, tw_add]
  have h2 := mem_dLt.1 Q.2 b hb
  have h3 := deg_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [deg_add] at h1
  linarith

theorem le_deg_of_tw {I : Mon dep} {l : ι} (h : p ^ dep l ≤ tw p I l) : (p : ℝ) ≤ deg p 1 I := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  rw [deg_eq_tw]
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => by simp only [Pi.one_apply]; positivity) (Finset.mem_univ l))
  have h' : (p : ℝ) ^ dep l ≤ tw p I l := by exact_mod_cast h
  rw [Pi.one_apply, one_mul, le_div_iff₀ (pow_pos hp _), mul_comm]
  exact mul_le_mul_of_nonneg_right h' hp.le

section image
variable {A : Type} [CommRing A] [Algebra K A] {T : O A dep} {ν : ι → ℕ → A}

theorem map_restrictSupport (h : IsWittGroupCharacter p T) (hν : ∀ l i, ν l i ∈ coeffSpanOfDegree p K T (Pi.single l (p ^ i)))
    (hT : Graded p K ν T) (ε : A →ₗ[K] TruncatedDistribution p dep K N) (hε : ∀ I, ε (T.coeff I) = cf p K N I) (S : (ι → ℕ) → Prop) :
    (restrictSupport K {a : Mon dep | S (btw p a)}).map (ε.comp (gen dep K ν).toLinearMap) =
      ann p dep K N (restrictSupport K {a : Mon dep | ¬ S (tw p a)}) := by
  rw [ann_restrictSupport]
  apply le_antisymm
  · rw [restrictSupport_eq_span, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine (Submodule.map_span_le ε _ _).2 ?_ ⟨_, gen_monomial_mem h hν a, rfl⟩
    rintro _ ⟨I, hI, rfl⟩
    rw [hε]
    exact Submodule.subset_span ⟨I, fun h => h (hI ▸ ha), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    obtain ⟨φ, hφ, hφI⟩ := hT I
    refine ⟨φ, restrictSupport_mono K (fun a ha => ?_) hφ, ?_⟩
    · rw [Set.mem_ofPred_eq, show btw p a = tw p I from ha]
      exact not_not.1 hI
    · rw [LinearMap.comp_apply, hφI, hε]
end image

variable (p K N) in
def atZero : Module.End K (PolynomialsDegreeLT p dep K N) →ₗ[K] TruncatedDistribution p dep K N := LinearMap.llcomp K _ _ _ (cf p K N 0)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem atZero_mul (u u' : Module.End K (PolynomialsDegreeLT p dep K N)) :
    atZero p K N (u * u') = u'.dualMap (atZero p K N u) := rfl

theorem exists_level [CharP K p] [Infinite K] {c : ℕ → ℕ} (hc : IsArtinHasseCoeff p c) (hN : N ≤ p) :
    ∃ π : O K dep →ₗ[K] TruncatedDistribution p dep K N,
      (∀ S : (ι → ℕ) → Prop, (restrictSupport K {a : Mon dep | S (btw p a)}).map π =
        ann p dep K N (restrictSupport K {a : Mon dep | ¬ S (tw p a)})) ∧
      ∀ (z : ι → ℤ) (B M : Submodule K (O K dep)), B.map π = ann p dep K N M →
        (B.map (LinearMap.mulLeft K (ePt p dep c K z))).map π =
          ann p dep K N (M.comap (tr dep K (auxiliaryPoint p K z)).toLinearMap) := by
  obtain ⟨t, ht, htD, htr⟩ := exists_regular (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, hfT, hval⟩ := ht.exists_comm
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hzero : ∀ I l i, dep l ≤ i → p ^ i ≤ tw p I l → T.coeff I = 0 := fun I l i hi h => by
    apply hf
    rw [hfT, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [htD]
    exact D_eq_zero (hN.trans (le_deg_of_tw ((Nat.pow_le_pow_right hp1 hi).trans h))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, hprod⟩ := hT.exists_gen hc K (Finset.univ.sup dep) fun I l => hzero I l _ (hM l)
  have hν0 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact hzero I l i hi (by rw [hI, Pi.single_eq_same])
  have hgr : Graded p K ν T := hprod ▸ graded_prod hp hν0 _
  have hε : ∀ I, ((atZero p K N).comp f.toLinearMap) (T.coeff I) = cf p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hfT, coeffFunctional_apply, ← constantCoeff_D (p := p), ← htD]
    rfl
  refine ⟨_, map_restrictSupport hT hν hgr _ hε, fun z B M hB => ?_⟩
  have he : f (gen dep K ν (ePt p dep c K z)) = val t (auxiliaryPoint p K z) := by
    rw [gen_ePt hc.zero hν0 hM, ← hprod, ← hval, Pt.map_integerPoint]
  have hinv : ∀ y y' : Pt p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' h Q => by
    apply Subtype.ext
    rw [htr, htr, ← tr_add, h, tr_zero, AlgHom.id_apply]
  rw [← map_ann (htr (auxiliaryPoint p K z)) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, atZero_mul]

end AbcFoundations.WittJets.WittPolynomials.WittDistributions
