import Ising.Shared.HighField.Operator.Definitions

/-!
# AOO construction, stage S1: the union algebras and the interaction space

The incoming algebra `AooAlg` and the mixed algebra `AooMix` are instances of the weighted `ℓ¹`
union algebra `AooWl1` of `AooWeighted.lean`, which provides their structure of commutative
Banach algebras with `‖1‖ = 1` (instances `NormedCommRing`, `NormedAlgebra ℂ`, `CompleteSpace`,
`NormOneClass`). This file states the concrete norm and product formulas
(`aooAlg_norm_eq`, `aooAlg_mul_apply`), the completeness of the interaction space `AooX` with
its norm formula (`aooX_completeSpace`, `aooX_norm_eq`), and the orbit-sum operator `𝒟`:
its coefficients (`aooDop_apply`), linearity, and the bounds `‖𝒟 g‖ ≤ d(g) ≤ ‖g‖ / 2`
(`norm_aooDop_le`, `aooDmom_le_half_norm`).

The bound `‖𝒟 g‖ ≤ d(g)` is the counting statement that the map `(A, x) ↦ A + x` from rooted
sets and translations hits every nonempty finite set `B` exactly `|B|` times
(`aooShift_summable_tsum`); finite nonempty subsets of `ℤ²` have trivial translation
stabilisers (`aooShiftSet_injective`).
-/

open Finset

namespace Ising3D

/-! ### The incoming and the mixed algebra -/

/-- **[S1] Norm formula of the incoming algebra**: `‖f‖ = Σ_B (1 + 2|B|) |f_B|`. -/
theorem aooAlg_norm_eq (f : AooAlg) : ‖f‖ = ∑' B, (1 + 2 * (B.card : ℝ)) * ‖f.1 B‖ :=
  aooWl1_norm_eq f

/-- **[S1] The product of the incoming algebra is the finite union convolution**:
`(f * g)_C = Σ_{A ∪ B = C} f_A g_B`. -/
theorem aooAlg_mul_apply (f g : AooAlg) (C : Finset AooL2) :
    (f * g).1 C = ∑ p ∈ (C.powerset ×ˢ C.powerset).filter (fun p ↦ p.1 ∪ p.2 = C),
      f.1 p.1 * g.1 p.2 :=
  aooWl1_mul_apply f g C

/-- Norm formula of the mixed algebra: `‖F‖ = Σ_{C,B} (1 + 2|B|) |F_{C,B}|`. -/
theorem aooMix_norm_eq (F : AooMix) :
    ‖F‖ = ∑' p : Finset AooL2 × Finset AooL2, (1 + 2 * (p.2.card : ℝ)) * ‖F.1 p‖ :=
  aooWl1_norm_eq F

/-- The norm of the occupancy monomial `n_B` is `1 + 2|B|`. -/
theorem norm_aooMono (B : Finset AooL2) : ‖aooMono B‖ = 1 + 2 * (B.card : ℝ) :=
  norm_aooWl1Single B

/-- Occupancy monomials multiply by the union: `n_A n_B = n_{A ∪ B}`. -/
theorem aooMono_mul (A B : Finset AooL2) : aooMono A * aooMono B = aooMono (A ∪ B) :=
  aooWl1Single_mul A B

/-- The constant term is bounded by the norm. -/
theorem norm_aooAtZero_le (f : AooAlg) : ‖aooAtZero f‖ ≤ ‖f‖ := aooWl1_norm_apply_le f ∅

/-- The constant term is additive. -/
theorem aooAtZero_sub (f g : AooAlg) : aooAtZero (f - g) = aooAtZero f - aooAtZero g := rfl

/-- The inclusion of the incoming algebra into the mixed algebra is isometric. -/
theorem norm_aooMixOfAlg (f : AooAlg) : ‖aooMixOfAlg f‖ = ‖f‖ := norm_aooWl1Inr f

/-- The norms of the outgoing coefficients of a mixed series are summable. -/
theorem summable_norm_aooSlice (F : AooMix) : Summable fun C ↦ ‖aooSlice F C‖ :=
  summable_norm_aooWl1Slice F

/-- `‖F‖ = Σ_C ‖F_C‖` for a mixed series `F`. -/
theorem tsum_norm_aooSlice (F : AooMix) : ∑' C, ‖aooSlice F C‖ = ‖F‖ :=
  tsum_norm_aooWl1Slice F

/-- Outgoing coefficients of a difference. -/
theorem aooSlice_sub (F G : AooMix) (C : Finset AooL2) :
    aooSlice (F - G) C = aooSlice F C - aooSlice G C := rfl

/-- The coefficients of an incoming series are absolutely summable. -/
theorem aooAlg_summable_norm (g : AooAlg) : Summable fun B ↦ ‖g.1 B‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun B ↦ le_mul_of_one_le_left (norm_nonneg _) (AooIndex.one_le_wt B)) (aooWl1_summable g)

/-- The series defining the cardinality moment `d(g) = Σ_B |B| |g_B|` converges. -/
theorem aooDmom_summable (g : AooAlg) : Summable fun B ↦ (B.card : ℝ) * ‖g.1 B‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun B ↦ ?_) (aooWl1_summable g)
  rw [aooWt_finset]
  nlinarith [norm_nonneg (g.1 B), Nat.cast_nonneg (α := ℝ) B.card]

/-- **[S1]** The cardinality moment is at most half the norm: `d(g) ≤ ‖g‖ / 2`. -/
theorem aooDmom_le_half_norm (g : AooAlg) : aooDmom g ≤ ‖g‖ / 2 := by
  rw [aooAlg_norm_eq, ← tsum_div_const]
  refine (aooDmom_summable g).tsum_le_tsum (fun B ↦ ?_) ((aooWl1_summable g).div_const 2)
  nlinarith [norm_nonneg (g.1 B), Nat.cast_nonneg (α := ℝ) B.card]

/-! ### The interaction space -/

/-- Two interactions with the same coefficients are equal. -/
theorem aooX_ext {u v : AooX}
    (h : ∀ A : AooRooted,
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A = (v : lp (fun _ : AooRooted ↦ ℂ) 1) A) : u = v :=
  Subtype.ext (lp.ext (funext h))

/-- Coefficients of a sum of interactions. -/
@[simp]
theorem aooX_add_apply (u v : AooX) (A : AooRooted) :
    ((u + v : AooX) : lp (fun _ : AooRooted ↦ ℂ) 1) A =
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A + (v : lp (fun _ : AooRooted ↦ ℂ) 1) A := rfl

/-- Coefficients of a difference of interactions. -/
@[simp]
theorem aooX_sub_apply (u v : AooX) (A : AooRooted) :
    ((u - v : AooX) : lp (fun _ : AooRooted ↦ ℂ) 1) A =
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A - (v : lp (fun _ : AooRooted ↦ ℂ) 1) A := rfl

/-- Coefficients of a scalar multiple of an interaction. -/
@[simp]
theorem aooX_smul_apply (r : ℂ) (u : AooX) (A : AooRooted) :
    ((r • u : AooX) : lp (fun _ : AooRooted ↦ ℂ) 1) A =
      r * (u : lp (fun _ : AooRooted ↦ ℂ) 1) A := rfl

/-- Coefficients of the zero interaction. -/
@[simp]
theorem aooX_zero_apply (A : AooRooted) :
    ((0 : AooX) : lp (fun _ : AooRooted ↦ ℂ) 1) A = 0 := rfl

/-- Translation invariance of the coefficients of an interaction. -/
theorem aooX_apply_eq_of_shift (u : AooX) {A B : AooRooted} {x : AooL2}
    (h : B.1 = aooShiftSet x A.1) :
    (u : lp (fun _ : AooRooted ↦ ℂ) 1) B = (u : lp (fun _ : AooRooted ↦ ℂ) 1) A :=
  u.2 A B x h

/-- **[S1]** The interaction space `X` is complete. -/
instance aooX_completeSpace : CompleteSpace AooX := by
  have hset : (aooXsub : Set (lp (fun _ : AooRooted ↦ ℂ) 1)) =
      ⋂ (A : AooRooted) (B : AooRooted) (x : AooL2) (_ : B.1 = aooShiftSet x A.1),
        {u | u B = u A} := by
    ext u
    simp only [Set.mem_iInter]
    rfl
  have hclosed : IsClosed (aooXsub : Set (lp (fun _ : AooRooted ↦ ℂ) 1)) := by
    rw [hset]
    refine isClosed_iInter fun A ↦ isClosed_iInter fun B ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (lp.lipschitzWith_one_eval 1 B).continuous
      (lp.lipschitzWith_one_eval 1 A).continuous
  exact hclosed.completeSpace_coe

/-- **[S1] Norm formula of the interaction space**: `‖u‖ = Σ_{A ∋ 0} |u_A|`. -/
theorem aooX_norm_eq (u : AooX) :
    ‖u‖ = ∑' A : AooRooted, ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := by
  show ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1)‖ = _
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

/-- The coefficients of an interaction are absolutely summable. -/
theorem aooX_summable (u : AooX) :
    Summable fun A : AooRooted ↦ ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := by
  have h := (lp.memℓp (u : lp (fun _ : AooRooted ↦ ℂ) 1)).summable (by norm_num)
  simpa using h

/-- Each coefficient of an interaction is bounded by its norm. -/
theorem aooX_norm_apply_le (u : AooX) (A : AooRooted) :
    ‖(u : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ ≤ ‖u‖ := by
  rw [aooX_norm_eq]
  exact (aooX_summable u).le_tsum A fun _ _ ↦ norm_nonneg _

/-! ### Translates of finite sets -/

/-- Membership in a translate. -/
theorem mem_aooShiftSet {x b : AooL2} {A : Finset AooL2} :
    b ∈ aooShiftSet x A ↔ b - x ∈ A := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    simpa using ha
  · intro h
    exact Finset.mem_image.2 ⟨b - x, h, sub_add_cancel b x⟩

/-- Translating by zero. -/
theorem aooShiftSet_zero (A : Finset AooL2) : aooShiftSet 0 A = A := by
  ext b
  simp [mem_aooShiftSet]

/-- Translating twice. -/
theorem aooShiftSet_aooShiftSet (x y : AooL2) (A : Finset AooL2) :
    aooShiftSet x (aooShiftSet y A) = aooShiftSet (y + x) A := by
  ext b
  simp only [mem_aooShiftSet]
  rw [sub_sub, add_comm x y]

/-- A translate has the same cardinality. -/
theorem aooShiftSet_card (x : AooL2) (A : Finset AooL2) : (aooShiftSet x A).card = A.card :=
  Finset.card_image_of_injective _ (add_left_injective x)

/-- Translation by a fixed vector is injective on finite sets. -/
theorem aooShiftSet_injective_set (x : AooL2) : Function.Injective (aooShiftSet x) :=
  Finset.image_injective (add_left_injective x)

/-- **Trivial stabilisers**: the translates `A + x` of a nonempty finite subset of `ℤ²` are
pairwise distinct (compare the sums of the elements). -/
theorem aooShiftSet_injective {A : Finset AooL2} (hA : A.Nonempty) :
    Function.Injective fun x : AooL2 ↦ aooShiftSet x A := by
  intro x y h
  have hsum : ∀ t : AooL2, ∑ a ∈ aooShiftSet t A, a = ∑ a ∈ A, a + A.card • t := by
    intro t
    rw [aooShiftSet, Finset.sum_image (add_left_injective t).injOn, Finset.sum_add_distrib,
      Finset.sum_const]
  have h1 : A.card • x = A.card • y := by
    have h2 := hsum x
    simp only at h
    rw [h, hsum y] at h2
    exact (add_left_cancel h2).symm
  have hc : (A.card : ℤ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.2 hA
  refine Prod.ext ?_ ?_
  · have h3 := congrArg Prod.fst h1
    simp only [nsmul_eq_mul] at h3
    exact mul_left_cancel₀ hc h3
  · have h3 := congrArg Prod.snd h1
    simp only [nsmul_eq_mul] at h3
    exact mul_left_cancel₀ hc h3

/-- **Orbit counting.** The map `(A, x) ↦ A + x` from rooted sets and translations hits every
finite set `B` exactly `|B|` times: for `φ ≥ 0` with `Σ_B |B| φ(B) < ∞`, the family
`φ(A + x)` is summable over the pairs and `Σ_{A ∋ 0} Σ_x φ(A + x) = Σ_B |B| φ(B)`. -/
theorem aooShift_summable_tsum {φ : Finset AooL2 → ℝ} (hφ : ∀ B, 0 ≤ φ B)
    (hs : Summable fun B : Finset AooL2 ↦ (B.card : ℝ) * φ B) :
    Summable (fun p : AooRooted × AooL2 ↦ φ (aooShiftSet p.2 p.1.1)) ∧
      ∑' p : AooRooted × AooL2, φ (aooShiftSet p.2 p.1.1) = ∑' B, (B.card : ℝ) * φ B := by
  classical
  set F : Finset AooL2 × AooL2 → ℝ := fun q ↦ if q.2 ∈ q.1 then φ q.1 else 0 with hF
  have hF0 : 0 ≤ F := by
    intro q
    simp only [hF, Pi.zero_apply]
    split
    · exact hφ _
    · exact le_rfl
  have hfib : ∀ B : Finset AooL2, ∑' b, F (B, b) = (B.card : ℝ) * φ B := by
    intro B
    rw [tsum_eq_sum (s := B) (fun b hb ↦ by simp [hF, hb]),
      Finset.sum_congr rfl (fun b hb ↦ by simp [hF, hb] : ∀ b ∈ B, F (B, b) = φ B),
      Finset.sum_const, nsmul_eq_mul]
  have hFs : Summable F := by
    refine (summable_prod_of_nonneg hF0).2 ⟨fun B ↦ ?_, ?_⟩
    · exact summable_of_ne_finset_zero (s := B) (fun b hb ↦ by simp [hF, hb])
    · exact hs.congr fun B ↦ (hfib B).symm
  set Φ : AooRooted × AooL2 → Finset AooL2 × AooL2 :=
    fun p ↦ (aooShiftSet p.2 p.1.1, p.2) with hΦ
  have hinj : Function.Injective Φ := by
    rintro ⟨A, x⟩ ⟨A', x'⟩ h
    have hx : x = x' := congrArg Prod.snd h
    subst hx
    have hA : aooShiftSet x A.1 = aooShiftSet x A'.1 := congrArg Prod.fst h
    exact Prod.ext (Subtype.ext (aooShiftSet_injective_set x hA)) rfl
  have hcomp : ∀ p : AooRooted × AooL2, φ (aooShiftSet p.2 p.1.1) = F (Φ p) := by
    intro p
    have hmem : p.2 ∈ aooShiftSet p.2 p.1.1 := mem_aooShiftSet.2 (by simpa using p.1.2)
    simp [hF, hΦ, hmem]
  have hrange : ∀ q, q ∉ Set.range Φ → F q = 0 := by
    intro q hq
    by_contra hne
    have hq2 : q.2 ∈ q.1 := by
      by_contra h
      exact hne (by simp [hF, h])
    refine hq ⟨(⟨aooShiftSet (-q.2) q.1, aooShiftSet_neg_mem hq2⟩, q.2), ?_⟩
    simp [hΦ, aooShiftSet_aooShiftSet, aooShiftSet_zero]
  refine ⟨?_, ?_⟩
  · exact ((hinj.summable_iff hrange).2 hFs).congr fun p ↦ (hcomp p).symm
  · rw [tsum_congr hcomp, hinj.tsum_eq (fun q hq ↦ by_contra fun h ↦ hq (hrange q h)),
      hFs.tsum_prod]
    exact tsum_congr hfib

/-! ### The orbit-sum operator -/

/-- The translates of a rooted set give an absolutely summable family of coefficients. -/
theorem aooShift_summable_norm (g : AooAlg) (A : AooRooted) :
    Summable fun x : AooL2 ↦ ‖g.1 (aooShiftSet x A.1)‖ :=
  (aooAlg_summable_norm g).comp_injective (aooShiftSet_injective ⟨0, A.2⟩)

/-- The translates of a rooted set give a summable family of coefficients. -/
theorem aooShift_summable (g : AooAlg) (A : AooRooted) :
    Summable fun x : AooL2 ↦ g.1 (aooShiftSet x A.1) :=
  (aooShift_summable_norm g A).of_norm

/-- **Coefficients of the orbit sum**: `(𝒟 g)(A) = Σ_x g(A + x)` for every rooted set `A` and
every incoming series `g`. -/
theorem aooDop_apply (g : AooAlg) (A : AooRooted) :
    (aooDop g : lp (fun _ : AooRooted ↦ ℂ) 1) A = ∑' x : AooL2, g.1 (aooShiftSet x A.1) := by
  have hex : ∃ u : AooX, ∀ A : AooRooted,
      (u : lp (fun _ : AooRooted ↦ ℂ) 1) A = ∑' x : AooL2, g.1 (aooShiftSet x A.1) := by
    have hprod := (aooShift_summable_tsum (φ := fun B ↦ ‖g.1 B‖) (fun _ ↦ norm_nonneg _)
      (aooDmom_summable g)).1
    have hmem : Memℓp (fun A : AooRooted ↦ ∑' x : AooL2, g.1 (aooShiftSet x A.1)) 1 := by
      refine memℓp_gen ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun A ↦ norm_tsum_le_tsum_norm (aooShift_summable_norm g A)) hprod.prod
    refine ⟨⟨⟨_, hmem⟩, ?_⟩, fun A ↦ rfl⟩
    intro A B x h
    show ∑' y : AooL2, g.1 (aooShiftSet y B.1) = ∑' y : AooL2, g.1 (aooShiftSet y A.1)
    rw [h]
    simp only [aooShiftSet_aooShiftSet]
    exact (Equiv.addLeft x).tsum_eq fun y ↦ g.1 (aooShiftSet y A.1)
  unfold aooDop
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec A

/-- **[S1]** The orbit-sum operator is bounded by the cardinality moment: `‖𝒟 g‖ ≤ d(g)`. -/
theorem norm_aooDop_le (g : AooAlg) : ‖aooDop g‖ ≤ aooDmom g := by
  obtain ⟨hs, ht⟩ := aooShift_summable_tsum (φ := fun B ↦ ‖g.1 B‖) (fun _ ↦ norm_nonneg _)
    (aooDmom_summable g)
  rw [aooX_norm_eq, aooDmom, ← ht, hs.tsum_prod]
  refine (aooX_summable (aooDop g)).tsum_le_tsum (fun A ↦ ?_) hs.prod
  rw [aooDop_apply]
  exact norm_tsum_le_tsum_norm (aooShift_summable_norm g A)

/-- The orbit-sum operator is bounded by half the norm: `‖𝒟 g‖ ≤ ‖g‖ / 2`. -/
theorem norm_aooDop_le_half (g : AooAlg) : ‖aooDop g‖ ≤ ‖g‖ / 2 :=
  (norm_aooDop_le g).trans (aooDmom_le_half_norm g)

/-- The orbit-sum operator is additive. -/
theorem aooDop_add (g g' : AooAlg) : aooDop (g + g') = aooDop g + aooDop g' := by
  refine aooX_ext fun A ↦ ?_
  rw [aooX_add_apply, aooDop_apply, aooDop_apply, aooDop_apply,
    ← (aooShift_summable g A).tsum_add (aooShift_summable g' A)]
  rfl

/-- The orbit-sum operator commutes with scalar multiplication. -/
theorem aooDop_smul (r : ℂ) (g : AooAlg) : aooDop (r • g) = r • aooDop g := by
  refine aooX_ext fun A ↦ ?_
  rw [aooX_smul_apply, aooDop_apply, aooDop_apply, ← tsum_mul_left]
  rfl

/-- The orbit-sum operator is subtractive. -/
theorem aooDop_sub (g g' : AooAlg) : aooDop (g - g') = aooDop g - aooDop g' := by
  refine aooX_ext fun A ↦ ?_
  rw [aooX_sub_apply, aooDop_apply, aooDop_apply, aooDop_apply,
    ← (aooShift_summable g A).tsum_sub (aooShift_summable g' A)]
  rfl

/-- The orbit-sum operator `𝒟` as a continuous linear map from the incoming algebra to the
interaction space, of norm at most `1/2`. -/
noncomputable def aooDopCLM : AooAlg →L[ℂ] AooX :=
  LinearMap.mkContinuous ⟨⟨aooDop, aooDop_add⟩, aooDop_smul⟩ (1 / 2) fun g ↦ by
    rw [one_div, inv_mul_eq_div]
    exact norm_aooDop_le_half g

/-- The continuous linear map `aooDopCLM` is the orbit-sum operator. -/
@[simp]
theorem aooDopCLM_apply (g : AooAlg) : aooDopCLM g = aooDop g := rfl

end Ising3D
