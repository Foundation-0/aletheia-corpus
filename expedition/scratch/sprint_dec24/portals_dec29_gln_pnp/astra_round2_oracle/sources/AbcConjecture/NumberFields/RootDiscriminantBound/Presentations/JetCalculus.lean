import AbcConjecture.NumberFields.RootDiscriminantBound.JetFlag
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.IdealCovering

noncomputable section
namespace AbcNumberFields.DegreeFree.JetCalculus
open NumberField Module MvPolynomial Finset AbcNumberFields.DegreeFree

section Jets
variable {R : Type} [CommRing R] {r : ℕ}

theorem coeff_zero' (κ : Fin r →₀ ℕ) : (0 : MvPolynomial (Fin r) R).coeff κ = 0 := by simp

theorem coeff_add' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f + g).coeff κ = f.coeff κ + g.coeff κ := by simp

theorem coeff_sub' (κ : Fin r →₀ ℕ) (f g : MvPolynomial (Fin r) R) :
    (f - g).coeff κ = f.coeff κ - g.coeff κ := by simp

theorem jetEq_refl (m : ℕ) (f : MvPolynomial (Fin r) R) : JetEq m f f := fun _ _ => rfl

theorem jetEq_symm {m : ℕ} {f g : MvPolynomial (Fin r) R} (h : JetEq m f g) : JetEq m g f :=
  fun κ hκ => (h κ hκ).symm

theorem jetEq_trans {m : ℕ} {f g k : MvPolynomial (Fin r) R} (h : JetEq m f g)
    (h' : JetEq m g k) : JetEq m f k :=
  fun κ hκ => (h κ hκ).trans (h' κ hκ)

theorem jetEq_add {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : JetEq m f f')
    (hg : JetEq m g g') : JetEq m (f + g) (f' + g') := by
  intro κ hκ; rw [coeff_add', coeff_add', hf κ hκ, hg κ hκ]

theorem jetEq_mul {m : ℕ} {f f' g g' : MvPolynomial (Fin r) R} (hf : JetEq m f f')
    (hg : JetEq m g g') : JetEq m (f * g) (f' * g') := by
  intro κ hκ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_self_add
  have h2 : x.2.degree ≤ κ.degree := by rw [← hx]; exact Finsupp.degree_mono le_add_self
  rw [hf _ (lt_of_le_of_lt h1 hκ), hg _ (lt_of_le_of_lt h2 hκ)]

theorem jetEq_pow {m : ℕ} {f f' : MvPolynomial (Fin r) R} (hf : JetEq m f f') (k : ℕ) :
    JetEq m (f ^ k) (f' ^ k) := by
  induction k with
  | zero => exact jetEq_refl m 1
  | succ k ih => rw [pow_succ, pow_succ]; exact jetEq_mul ih hf

theorem jetEq_prod {m : ℕ} {ι : Type} (s : Finset ι) {f f' : ι → MvPolynomial (Fin r) R}
    (hf : ∀ i ∈ s, JetEq m (f i) (f' i)) : JetEq m (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact jetEq_refl m 1
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact jetEq_mul (hf a (mem_insert_self a s)) (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem jetEq_aeval_args {r' : ℕ} {m : ℕ} {u v : Fin r' → MvPolynomial (Fin r) R}
    (h : ∀ i, JetEq m (u i) (v i)) (η : MvPolynomial (Fin r') R) :
    JetEq m (aeval u η) (aeval v η) := by
  induction η using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C]; exact jetEq_refl m _
  | add p q hp hq => rw [map_add, map_add]; exact jetEq_add hp hq
  | mul_X p n hp => rw [map_mul, map_mul, aeval_X, aeval_X]; exact jetEq_mul hp (h n)

theorem jetEq_zero_mul {a b : ℕ} {f g : MvPolynomial (Fin r) R} (hf : JetEq a f 0)
    (hg : JetEq b g 0) : JetEq (a + b) (f * g) 0 := by
  intro κ hκ
  rw [coeff_mul, coeff_zero']
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = κ.degree := by rw [← hx, map_add]
  rcases lt_or_ge x.1.degree a with h1 | h1
  · rw [hf _ h1, coeff_zero', zero_mul]
  · rw [hg _ (by omega), coeff_zero', mul_zero]

theorem jetEq_zero_mono {a b : ℕ} {f : MvPolynomial (Fin r) R} (hf : JetEq a f 0)
    (hab : b ≤ a) : JetEq b f 0 :=
  fun κ hκ => hf κ (lt_of_lt_of_le hκ hab)

theorem jetEq_iff_sub {m : ℕ} {f g : MvPolynomial (Fin r) R} :
    JetEq m f g ↔ JetEq m (f - g) 0 := by
  constructor
  · intro h κ hκ; rw [coeff_sub', h κ hκ, sub_self, coeff_zero']
  · intro h κ hκ; have := h κ hκ; rw [coeff_sub', coeff_zero', sub_eq_zero] at this; exact this

theorem jetEq_zero_aeval {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f : MvPolynomial (Fin r') R} (hf : JetEq m f 0) :
    JetEq m (aeval Φ f) 0 := by
  classical
  have h1 : ∀ i, JetEq 1 (Φ i) 0 := by
    intro i κ hκ
    have : κ = 0 := (Finsupp.degree_eq_zero_iff κ).1 (by omega)
    rw [this, ← constantCoeff_eq, hΦ i, coeff_zero']
  have hpow : ∀ i k, JetEq k (Φ i ^ k) 0 := by
    intro i k
    induction k with
    | zero => intro κ hκ; omega
    | succ k ih => rw [pow_succ]; exact jetEq_zero_mul ih (h1 i)
  have hprod : ∀ (κ : Fin r' →₀ ℕ) (s : Finset (Fin r')),
      JetEq (∑ i ∈ s, κ i) (∏ i ∈ s, Φ i ^ κ i) 0 := by
    intro κ s
    induction s using Finset.induction_on with
    | empty => intro κ' hκ'; simp at hκ'
    | insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha]; exact jetEq_zero_mul (hpow a (κ a)) ih
  rw [as_sum f, map_sum]
  have hsum : ∀ (t : Finset (Fin r' →₀ ℕ)),
      (∀ κ ∈ t, JetEq m (aeval Φ (monomial κ (f.coeff κ))) 0) →
      JetEq m (∑ κ ∈ t, aeval Φ (monomial κ (f.coeff κ))) 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => intro κ _; rw [sum_empty]
    | insert a t ha ih =>
      rw [sum_insert ha]
      have := jetEq_add (ht a (mem_insert_self a t)) (ih fun κ hκ => ht κ (mem_insert_of_mem hκ))
      rwa [add_zero] at this
  refine hsum _ fun κ hκ => ?_
  have hdeg : m ≤ κ.degree := by
    by_contra hlt
    exact (mem_support_iff.1 hκ) (by rw [hf κ (by omega), coeff_zero'])
  rw [aeval_monomial, Finsupp.prod]
  intro ν hν
  rw [algebraMap_eq, coeff_C_mul, hprod κ κ.support ν (by rw [← Finsupp.degree_apply]; omega)]
  simp

theorem jetEq_aeval {r' m : ℕ} {Φ : Fin r' → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {f g : MvPolynomial (Fin r') R} (h : JetEq m f g) :
    JetEq m (aeval Φ f) (aeval Φ g) := by
  rw [jetEq_iff_sub, ← map_sub]; exact jetEq_zero_aeval hΦ (jetEq_iff_sub.1 h)

theorem jetEq_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {f g : MvPolynomial (Fin r) R} (h : JetEq m f g) : JetEq m (map φ f) (map φ g) := by
  intro κ hκ; rw [coeff_map, coeff_map, h κ hκ]

theorem map_aeval_eq {S : Type} [CommRing S] (φ : R →+* S) {r' : ℕ}
    (Φ : Fin r' → MvPolynomial (Fin r) R) (η : MvPolynomial (Fin r') R) :
    map φ (aeval Φ η) = aeval (fun i => map φ (Φ i)) (map φ η) := by
  rw [aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem isInverse_map {S : Type} [CommRing S] (φ : R →+* S) {m : ℕ}
    {Φ G : Fin r → MvPolynomial (Fin r) R} (h : IsInverse m Φ G) :
    IsInverse m (fun i => map φ (Φ i)) (fun i => map φ (G i)) := by
  refine ⟨fun i => ⟨by rw [constantCoeff_map, (h.1 i).1, map_zero],
    by rw [constantCoeff_map, (h.1 i).2, map_zero]⟩, fun η => ⟨?_, ?_⟩⟩
  · have hX : ∀ i, JetEq m (aeval (fun i => map φ (Φ i)) (map φ (G i))) (X i) := by
      intro i
      have := jetEq_map φ (h.2 (X i)).1
      rwa [aeval_X, map_aeval_eq, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact jetEq_refl m _
    | add p q hp hq => rw [map_add, map_add]; exact jetEq_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact jetEq_mul hp (hX n)
  · have hX : ∀ i, JetEq m (aeval (fun i => map φ (G i)) (map φ (Φ i))) (X i) := by
      intro i
      have := jetEq_map φ (h.2 (X i)).2
      rwa [aeval_X, map_aeval_eq, map_X] at this
    induction η using MvPolynomial.induction_on with
    | C a => simp only [aeval_C, algebraMap_eq]; exact jetEq_refl m _
    | add p q hp hq => rw [map_add, map_add]; exact jetEq_add hp hq
    | mul_X p n hp => rw [map_mul, map_mul, aeval_X]; exact jetEq_mul hp (hX n)

end Jets

section Sizes
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem house_le_of_embedding (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at]
  exact h φ

theorem house_le_of_place (x : F) {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  refine house_le_of_embedding x ((apply_nonneg w x).trans (h w)) fun φ => ?_
  rw [← InfinitePlace.apply]
  exact h _

theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.mk_embedding w, InfinitePlace.apply]
  exact norm_embedding_le_house x _

theorem house_zero' : house (0 : F) = 0 := by simp [house]

theorem house_neg' (x : F) : house (-x) = house x := by simp [house]

theorem house_one_le : house (1 : F) ≤ 1 :=
  house_le_of_embedding 1 zero_le_one fun φ => by simp

theorem house_intCast_le (M : ℤ) : house (M : F) ≤ |(M : ℝ)| :=
  house_le_of_embedding _ (abs_nonneg _) fun φ => by rw [map_intCast, Complex.norm_intCast]

theorem exists_near_multiple (γ : 𝓞 F) (hγ : γ ≠ 0) (x : F) :
    ∃ z : 𝓞 F, house (x - (γ : F) * (z : F)) ≤ coverRadius F * house (γ : F) := by
  have hu' : (γ : F) ≠ 0 := by exact_mod_cast hγ
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (γ : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (γ : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, w (γ : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hv, hclose⟩ :=
    idealCovering F I (fun w => w (γ : F)) hI0 hN hnorm (mixedEmbedding F x)
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hv
  have hμ : 0 ≤ coverRadius F := by unfold coverRadius; positivity
  refine ⟨c, house_le_of_place _ fun w => ?_⟩
  have h := hclose w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  have h3 : w (x - (γ : F) * (c : F)) ≤ coverRadius F * w (γ : F) := by
    simpa [Algebra.smul_def, mul_comm] using h
  exact h3.trans (mul_le_mul_of_nonneg_left (place_le_house w _) hμ)

def lowBox (r m : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin r => range m).image Finsupp.equivFunOnFinite.symm

theorem mem_lowBox {m : ℕ} {κ : Fin r →₀ ℕ} (h : κ.degree < m) : κ ∈ lowBox r m := by
  refine mem_image.2 ⟨⇑κ, Fintype.mem_piFinset.2 fun i =>
    mem_range.2 (lt_of_le_of_lt (Finsupp.le_degree i κ) h), ?_⟩
  ext i; simp

theorem card_lowBox_le (m : ℕ) : ((lowBox r m).card : ℝ) ≤ (m : ℝ) ^ r := by
  have h := card_image_le (s := Fintype.piFinset fun _ : Fin r => range m)
    (f := Finsupp.equivFunOnFinite.symm)
  rw [Fintype.card_piFinset] at h
  simp only [card_range, prod_const, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

theorem card_le_of_degree_lt {m : ℕ} (s : Finset (Fin r →₀ ℕ))
    (hs : ∀ κ ∈ s, κ.degree < m) : (s.card : ℝ) ≤ (m : ℝ) ^ r :=
  le_trans (by exact_mod_cast card_le_card fun κ hκ => mem_lowBox (hs κ hκ)) (card_lowBox_le m)

theorem jetNorm_eq_of_subset (ℓ : ℝ) {η : MvPolynomial (Fin r) F}
    {S : Finset (Fin r →₀ ℕ)} (hS : η.support ⊆ S) :
    jetNorm ℓ η = ∑ μ ∈ S, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold jetNorm
  refine Finset.sum_subset hS fun μ _ hμ => ?_
  rw [notMem_support_iff.1 hμ, house_zero', zero_mul]

theorem jetNorm_nonneg (ℓ : ℝ) (η : MvPolynomial (Fin r) F) : 0 ≤ jetNorm ℓ η :=
  sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

theorem coeff_le_jetNorm (ℓ : ℝ) (η : MvPolynomial (Fin r) F) (κ : Fin r →₀ ℕ) :
    house (η.coeff κ) * Real.exp (ℓ * κ.degree) ≤ jetNorm ℓ η := by
  classical
  rw [jetNorm_eq_of_subset ℓ (subset_union_left : η.support ⊆ η.support ∪ {κ})]
  exact single_le_sum (f := fun μ => house (η.coeff μ) * Real.exp (ℓ * μ.degree))
    (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le)
    (mem_union_right _ (mem_singleton_self κ))

theorem jetNorm_add_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    jetNorm ℓ (f + g) ≤ jetNorm ℓ f + jetNorm ℓ g := by
  classical
  rw [jetNorm_eq_of_subset ℓ (support_add : (f + g).support ⊆ f.support ∪ g.support),
    jetNorm_eq_of_subset ℓ (subset_union_left : f.support ⊆ f.support ∪ g.support),
    jetNorm_eq_of_subset ℓ (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ => ?_
  rw [coeff_add', ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

theorem jetNorm_neg (ℓ : ℝ) (f : MvPolynomial (Fin r) F) : jetNorm ℓ (-f) = jetNorm ℓ f := by
  unfold jetNorm
  rw [support_neg]
  refine sum_congr rfl fun μ _ => ?_
  rw [coeff_neg, house_neg']

theorem jetNorm_sub_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    jetNorm ℓ (f - g) ≤ jetNorm ℓ f + jetNorm ℓ g := by
  rw [sub_eq_add_neg, ← jetNorm_neg ℓ g]; exact jetNorm_add_le ℓ f (-g)

theorem jetNorm_sum_le (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    jetNorm ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, jetNorm ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jetNorm]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (jetNorm_add_le ℓ _ _).trans (add_le_add le_rfl ih)

theorem jetNorm_monomial_le (ℓ : ℝ) (κ : Fin r →₀ ℕ) (c : F) :
    jetNorm ℓ (monomial κ c) ≤ house c * Real.exp (ℓ * κ.degree) := by
  classical
  rw [jetNorm_eq_of_subset ℓ (support_monomial_subset : (monomial κ c).support ⊆ {κ}),
    sum_singleton]
  simp

theorem jetNorm_C_le (ℓ : ℝ) (c : F) : jetNorm ℓ (C c : MvPolynomial (Fin r) F) ≤ house c := by
  have h := jetNorm_monomial_le (r := r) ℓ 0 c
  rwa [map_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h

theorem jetNorm_mul_le (ℓ : ℝ) (f g : MvPolynomial (Fin r) F) :
    jetNorm ℓ (f * g) ≤ jetNorm ℓ f * jetNorm ℓ g := by
  classical
  have hfg : f * g = ∑ p ∈ f.support, ∑ q ∈ g.support,
      monomial (p + q) (f.coeff p * g.coeff q) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [sum_mul_sum]
    simp only [monomial_mul_monomial]
  have hpq : ∀ p q, jetNorm ℓ (monomial (p + q) (f.coeff p * g.coeff q)) ≤
      house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) := by
    intro p q
    refine (jetNorm_monomial_le _ _ _).trans ?_
    rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
    calc house (f.coeff p * g.coeff q) * (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree))
        ≤ house (f.coeff p) * house (g.coeff q) *
            (Real.exp (ℓ * p.degree) * Real.exp (ℓ * q.degree)) :=
          mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
      _ = _ := by ring
  rw [hfg]
  calc _ ≤ ∑ p ∈ f.support, ∑ q ∈ g.support, house (f.coeff p) * Real.exp (ℓ * p.degree) *
        (house (g.coeff q) * Real.exp (ℓ * q.degree)) :=
        (jetNorm_sum_le _ _ _).trans (sum_le_sum fun p _ =>
          (jetNorm_sum_le _ _ _).trans (sum_le_sum fun q _ => hpq p q))
    _ = jetNorm ℓ f * jetNorm ℓ g := by rw [jetNorm, jetNorm, sum_mul_sum]

theorem jetNorm_one_le (ℓ : ℝ) : jetNorm ℓ (1 : MvPolynomial (Fin r) F) ≤ 1 := by
  rw [← C_1]; exact (jetNorm_C_le ℓ 1).trans house_one_le

theorem jetNorm_pow_le (ℓ : ℝ) (f : MvPolynomial (Fin r) F) (k : ℕ) :
    jetNorm ℓ (f ^ k) ≤ jetNorm ℓ f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact jetNorm_one_le ℓ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (jetNorm_mul_le ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (jetNorm_nonneg _ _))

theorem jetNorm_prod_le (ℓ : ℝ) {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    jetNorm ℓ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, jetNorm ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact jetNorm_one_le ℓ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (jetNorm_mul_le ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (jetNorm_nonneg _ _))

theorem jetNorm_aeval_le (ℓ : ℝ) {r' m : ℕ} (y : Fin r' → MvPolynomial (Fin r) F)
    (p : MvPolynomial (Fin r') F) {c K : ℝ} (hdeg : ∀ κ ∈ p.support, κ.degree < m)
    (hc : ∀ κ, house (p.coeff κ) ≤ c) (hy : ∀ i, jetNorm ℓ (y i) ≤ K) (hK : 1 ≤ K) :
    jetNorm ℓ (aeval y p) ≤ (m : ℝ) ^ r' * c * K ^ m := by
  classical
  have hc0 : 0 ≤ c := (house_nonneg _).trans (hc 0)
  have hterm : ∀ κ ∈ p.support, jetNorm ℓ (aeval y (monomial κ (p.coeff κ))) ≤ c * K ^ m := by
    intro κ hκ
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (jetNorm_mul_le _ _ _).trans ?_
    refine mul_le_mul ((jetNorm_C_le _ _).trans (hc κ)) ?_ (jetNorm_nonneg _ _) hc0
    refine (jetNorm_prod_le _ _ _).trans ?_
    calc ∏ i ∈ κ.support, jetNorm ℓ (y i ^ κ i) ≤ ∏ i ∈ κ.support, K ^ κ i :=
          prod_le_prod₀ (fun i _ => jetNorm_nonneg _ _) fun i _ =>
            (jetNorm_pow_le _ _ _).trans (pow_le_pow_left₀ (jetNorm_nonneg _ _) (hy i) _)
      _ = K ^ κ.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ K ^ m := pow_le_pow_right₀ hK (hdeg κ hκ).le
  have hsum : aeval y p = ∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)) := by
    conv_lhs => rw [as_sum p]
    rw [map_sum]
  rw [hsum]
  calc jetNorm ℓ (∑ κ ∈ p.support, aeval y (monomial κ (p.coeff κ)))
      ≤ ∑ κ ∈ p.support, jetNorm ℓ (aeval y (monomial κ (p.coeff κ))) := jetNorm_sum_le _ _ _
    _ ≤ ∑ κ ∈ p.support, c * K ^ m := sum_le_sum hterm
    _ = p.support.card * (c * K ^ m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ r' * (c * K ^ m) :=
        mul_le_mul_of_nonneg_right (card_le_of_degree_lt _ hdeg) (by positivity)
    _ = _ := by ring

end Sizes

end AbcNumberFields.DegreeFree.JetCalculus
