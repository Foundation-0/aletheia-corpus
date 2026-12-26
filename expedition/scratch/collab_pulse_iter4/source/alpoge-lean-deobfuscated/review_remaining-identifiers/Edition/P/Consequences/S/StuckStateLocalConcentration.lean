/- Reading edition
Proves that a stuck sum-product state yields local concentration, using level sets of
product representations, their candidate projections, averaging identities over copies,
and a dyadic archimedean comparison.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

namespace ArithmeticResults.SumProduct2
open Finset Real NumberField IsDedekindDomain Module
open scoped Pointwise Classical

variable {K : Type} [Field K] [NumberField K]

namespace SumProductState
variable (σ : SumProductState K) (C : Finset K)

private noncomputable def productFiber (y : K × K) : Finset (K × K) :=
  (σ.A' ×ˢ C).filter fun p => p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2

private noncomputable def productFiberSeconds (y : K × K) : Finset K := (σ.productFiber C y).image Prod.snd


private lemma mem_level_set_iff {y p : K × K} :
    p ∈ σ.productFiber C y ↔ p ∈ σ.A' ×ˢ C ∧ p.1 * p.2 = y.1 * y.2 ∧ σ.lam.r y.1 p.1 ∧ σ.mu.r y.2 p.2 :=
  mem_filter

private lemma self_mem_level_set {y : K × K} (hy : y ∈ σ.A' ×ˢ C) : y ∈ σ.productFiber C y :=
  (σ.mem_level_set_iff C).2 ⟨hy, rfl, σ.lam.iseqv.refl _, σ.mu.iseqv.refl _⟩

private lemma product_fiber_eq_of_mem {y p : K × K} (hp : p ∈ σ.productFiber C y) : σ.productFiber C p = σ.productFiber C y := by
  obtain ⟨-, h1, h2, h3⟩ := (σ.mem_level_set_iff C).1 hp
  ext z
  rw [σ.mem_level_set_iff C, σ.mem_level_set_iff C]
  constructor
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1, σ.lam.iseqv.trans h2 l, σ.mu.iseqv.trans h3 m⟩
  · rintro ⟨hz, e, l, m⟩
    exact ⟨hz, e.trans h1.symm, σ.lam.iseqv.trans (σ.lam.iseqv.symm h2) l,
      σ.mu.iseqv.trans (σ.mu.iseqv.symm h3) m⟩

private lemma mem_level_set_symm {y p : K × K} (hy : y ∈ σ.A' ×ˢ C) (hp : p ∈ σ.productFiber C y) : y ∈ σ.productFiber C p := by
  rw [σ.product_fiber_eq_of_mem C hp]; exact σ.self_mem_level_set C hy

private lemma level_set_subset (y : K × K) : σ.productFiber C y ⊆ σ.A' ×ˢ C := filter_subset _ _

private lemma snd_inj_on_level_set (h0 : (0 : K) ∉ C) (y : K × K) : Set.InjOn Prod.snd (σ.productFiber C y : Set (K × K)) := by
  intro p hp p' hp' e
  obtain ⟨hProdMem16, h1, -⟩ := (σ.mem_level_set_iff C).1 hp
  obtain ⟨-, hPairCondition, -⟩ := (σ.mem_level_set_iff C).1 hp'
  have hc : p.2 ≠ 0 := fun h => h0 (h ▸ (mem_product.1 hProdMem16).2)
  have : p.1 = p'.1 := by
    rw [← e] at hPairCondition
    exact mul_right_cancel₀ hc (h1.trans hPairCondition.symm)
  exact Prod.ext this e

private lemma card_candidates_eq_card_level_set (h0 : (0 : K) ∉ C) (y : K × K) : #(σ.productFiberSeconds C y) = #(σ.productFiber C y) :=
  card_image_of_injOn (σ.snd_inj_on_level_set C h0 y)

private lemma sum_candidates_eq_sum_level_set (h0 : (0 : K) ∉ C) (y : K × K) (g : K → ℝ) :
    ∑ c ∈ σ.productFiberSeconds C y, g c = ∑ p ∈ σ.productFiber C y, g p.2 :=
  sum_image (σ.snd_inj_on_level_set C h0 y)

private lemma candidates_eq_of_mem {y p : K × K} (hp : p ∈ σ.productFiber C y) : σ.productFiberSeconds C p = σ.productFiberSeconds C y := by
  rw [productFiberSeconds, productFiberSeconds, σ.product_fiber_eq_of_mem C hp]

private lemma mem_candidates_spec {y : K × K} {c : K} (hc : c ∈ σ.productFiberSeconds C y) : c ∈ C ∧ σ.mu.r y.2 c := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hc
  obtain ⟨hProdMem16, -, -, h⟩ := (σ.mem_level_set_iff C).1 hp
  exact ⟨(mem_product.1 hProdMem16).2, h⟩

private lemma sum_level_set_average (h : K × K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.productFiber C y, h p) / #(σ.productFiber C y) = ∑ y ∈ σ.A' ×ˢ C, h y := by
  calc ∑ y ∈ σ.A' ×ˢ C, (∑ p ∈ σ.productFiber C y, h p) / #(σ.productFiber C y)
      = ∑ y ∈ σ.A' ×ˢ C, ∑ p ∈ σ.A' ×ˢ C, if p ∈ σ.productFiber C y then h p / #(σ.productFiber C p) else 0 := by
        refine sum_congr rfl fun y _ => ?_
        rw [sum_div, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (σ.level_set_subset C y)]
        exact sum_congr rfl fun p hp => by rw [σ.product_fiber_eq_of_mem C hp]
    _ = ∑ p ∈ σ.A' ×ˢ C, ∑ y ∈ σ.A' ×ˢ C, if y ∈ σ.productFiber C p then h p / #(σ.productFiber C p) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun y hy => ?_
        by_cases hpy : p ∈ σ.productFiber C y
        · simp only [hpy, σ.mem_level_set_symm C hy hpy, ↓reduceIte]
        · have hyp : y ∉ σ.productFiber C p := fun h => hpy (σ.mem_level_set_symm C hp h)
          simp only [hpy, hyp, ↓reduceIte]
    _ = ∑ p ∈ σ.A' ×ˢ C, h p := by
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_filter, sum_const, filter_mem_eq_inter, inter_eq_right.2 (σ.level_set_subset C p), nsmul_eq_mul]
        have : (0 : ℝ) < #(σ.productFiber C p) := by exact_mod_cast card_pos.2 ⟨p, σ.self_mem_level_set C hp⟩
        field_simp

private lemma sum_candidates_average (h0 : (0 : K) ∉ C) (G : Finset K → K → ℝ) :
    ∑ y ∈ σ.A' ×ˢ C, (∑ c ∈ σ.productFiberSeconds C y, G (σ.productFiberSeconds C y) c) / #(σ.productFiberSeconds C y) =
      ∑ y ∈ σ.A' ×ˢ C, G (σ.productFiberSeconds C y) y.2 := by
  rw [← σ.sum_level_set_average C (fun p => G (σ.productFiberSeconds C p) p.2)]
  refine sum_congr rfl fun y _ => ?_
  rw [σ.sum_candidates_eq_sum_level_set C h0, σ.card_candidates_eq_card_level_set C h0]
  congr 1
  exact sum_congr rfl fun p hp => by rw [σ.candidates_eq_of_mem C hp]

private lemma sum_triple_eq_card_mul (B : Finset K) (F : K → K → ℝ) :
    ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, F ω.1 ω.2.2 = #B * ∑ y ∈ σ.A' ×ˢ C, F y.1 y.2 := by
  rw [sum_product, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_product]
  simp only [sum_const, nsmul_eq_mul]

private lemma key_eq_iff_mem_level_set {B : Finset K} {ω sample : K × K × K} (hω : ω ∈ σ.A' ×ˢ B ×ˢ C) :
    σ.hIncl ω = σ.hIncl sample ↔ (ω.1, ω.2.2) ∈ σ.productFiber C (sample.1, sample.2.2) := by
  rw [σ.mem_level_set_iff C]
  obtain ⟨ha, hbc⟩ := mem_product.1 hω
  have hc := (mem_product.1 hbc).2
  simp only [SumProductState.hIncl, Prod.mk.injEq, Quotient.eq]
  constructor
  · rintro ⟨e, l, m⟩
    exact ⟨mem_product.2 ⟨ha, hc⟩, e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩
  · rintro ⟨-, e, l, m⟩
    exact ⟨e, σ.lam.iseqv.symm l, σ.mu.iseqv.symm m⟩

private lemma expect_uniform_triple {B : Finset K} (hB : B.Nonempty) (f : K → K → ℝ) :
    (σ.extendedGroupLaw B C).expect2 (fun ω => f ω.1 ω.2.2) = (∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / #(σ.A' ×ˢ C) := by
  have hb : (#B : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  show ∑ ω ∈ σ.A' ×ˢ B ×ˢ C, 1 / (#(σ.A' ×ˢ B ×ˢ C) : ℝ) * f ω.1 ω.2.2 = _
  rw [← mul_sum, σ.sum_triple_eq_card_mul C B f, card_product, card_product, card_product]
  push_cast
  calc 1 / ((#σ.A' : ℝ) * (#B * #C)) * (#B * ∑ y ∈ σ.A' ×ˢ C, f y.1 y.2)
      = #B * (((#B : ℕ) : ℝ)⁻¹ * ((∑ y ∈ σ.A' ×ˢ C, f y.1 y.2) / (#σ.A' * #C))) := by ring
    _ = _ := by rw [mul_inv_cancel_left₀ hb]

private lemma copy_prob_eq_candidate_average {B : Finset K} (hB : B.Nonempty) (h0 : (0 : K) ∉ C) (E : K → K → K → Prop) :
    ((σ.extendedGroupLaw B C).copyFiltration σ.hIncl).hProb2 (fun p => E p.1.1 p.1.2.2 p.2.2.2) =
      (∑ y ∈ σ.A' ×ˢ C, (#((σ.productFiberSeconds C y).filter (E y.1 y.2)) : ℝ) / #(σ.productFiberSeconds C y)) / #(σ.A' ×ˢ C) := by
  set X := σ.A' ×ˢ B ×ˢ C with hX
  set Y := σ.A' ×ˢ C with hY
  have hb : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hXY : (#X : ℝ) = #B * #Y := by simp only [hX, hY, card_product]; push_cast; ring
  have hpr : ∀ sample ∈ X, (σ.extendedGroupLaw B C).hProb2 (fun ω => σ.hIncl ω = σ.hIncl sample) =
      #B * #(σ.productFiber C (sample.1, sample.2.2)) / #X := by
    intro sample _
    rw [FiniteDistribution.hProb2, sum_filter]
    refine Eq.trans (b := ∑ ω ∈ X, if (ω.1, ω.2.2) ∈ σ.productFiber C (sample.1, sample.2.2) then 1 / (#X : ℝ) else 0)
      (sum_congr rfl fun ω hω => ?_) ?_
    · by_cases h : (ω.1, ω.2.2) ∈ σ.productFiber C (sample.1, sample.2.2) <;> simp [h, σ.key_eq_iff_mem_level_set C hω, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, hX]
    rw [σ.sum_triple_eq_card_mul C B (fun a c => if (a, c) ∈ σ.productFiber C (sample.1, sample.2.2) then 1 / (#X : ℝ) else 0)]
    rw [sum_ite_mem, inter_eq_right.2 (σ.level_set_subset C _), sum_const, nsmul_eq_mul]
    ring
  rw [FiniteDistribution.hProb2, sum_filter]
  have hsupp : ((σ.extendedGroupLaw B C).copyFiltration σ.hIncl).supp = (X ×ˢ X).filter (fun p => σ.hIncl p.1 = σ.hIncl p.2) := by
    ext p; simp [FiniteDistribution.copyFiltration, SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, hX]
  rw [hsupp, sum_filter, sum_product]
  refine Eq.trans (b := ∑ ω ∈ X, (#((σ.productFiberSeconds C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) : ℝ) /
    #(σ.productFiberSeconds C (ω.1, ω.2.2)) / #Y / #B) (sum_congr rfl fun ω hω => ?_) ?_
  · set v : ℝ := 1 / (#X : ℝ) * (1 / #X) / (#B * #(σ.productFiber C (ω.1, ω.2.2)) / #X) with hWitness
    have hy : (ω.1, ω.2.2) ∈ Y :=
      mem_product.2 ⟨(mem_product.1 hω).1, (mem_product.1 (mem_product.1 hω).2).2⟩
    have hcpos : (0 : ℝ) < #(σ.productFiber C (ω.1, ω.2.2)) := by
      exact_mod_cast (card_pos.2 ⟨_, σ.self_mem_level_set C hy⟩)
    refine Eq.trans (b := ∑ ω' ∈ X, if (ω'.1, ω'.2.2) ∈ σ.productFiber C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 ω'.2.2 then v else 0)
      (sum_congr rfl fun ω' hOmegaMem => ?_) ?_
    · have hw : ((σ.extendedGroupLaw B C).copyFiltration σ.hIncl).w (ω, ω') = v := by
        show (σ.extendedGroupLaw B C).w ω * (σ.extendedGroupLaw B C).w ω' / (σ.extendedGroupLaw B C).hProb2 (fun x => σ.hIncl x = σ.hIncl ω) = v
        rw [hpr ω hω]; rfl
      have e1 : σ.hIncl ω = σ.hIncl ω' ↔ (ω'.1, ω'.2.2) ∈ σ.productFiber C (ω.1, ω.2.2) := eq_comm.trans (σ.key_eq_iff_mem_level_set C hOmegaMem)
      by_cases h1 : (ω'.1, ω'.2.2) ∈ σ.productFiber C (ω.1, ω.2.2) <;> by_cases h2 : E ω.1 ω.2.2 ω'.2.2 <;>
        simp [h1, h2, hw, e1]
    rw [σ.sum_triple_eq_card_mul C B (fun a c => if (a, c) ∈ σ.productFiber C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 c then v else 0)]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : Y.filter (fun y => y ∈ σ.productFiber C (ω.1, ω.2.2) ∧ E ω.1 ω.2.2 y.2) =
        (σ.productFiber C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨σ.level_set_subset C _ h.1, h.1, h.2⟩⟩
    have hvf : #((σ.productFiberSeconds C (ω.1, ω.2.2)).filter (E ω.1 ω.2.2)) =
        #((σ.productFiber C (ω.1, ω.2.2)).filter (fun p => E ω.1 ω.2.2 p.2)) := by
      rw [SumProductState.productFiberSeconds, filter_image]
      exact card_image_of_injOn ((σ.snd_inj_on_level_set C h0 _).mono (by intro p hp; exact (mem_filter.1 hp).1))
    rw [hf, hvf, σ.card_candidates_eq_card_level_set C h0, hWitness, hXY]
    field_simp
  rw [σ.sum_triple_eq_card_mul C B (fun a c => (#((σ.productFiberSeconds C (a, c)).filter (E a c)) : ℝ) / #(σ.productFiberSeconds C (a, c)) / #Y / #B)]
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  field_simp

private lemma card_le_four_mul_large_fibers {B : Finset K} (hB : B.Nonempty) {κ : ℝ} (hκ : κ ≤ 1 / 2) {R₀ : ℕ}
    (hSmallCard : (#(σ.badLocus B C R₀) : ℝ) < κ / 2 * #σ.A') :
    (#(σ.A' ×ˢ C) : ℝ) ≤ 4 * #((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.productFiber C y)) := by
  have hBCardPos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have key : ∀ a ∈ σ.A', (#(C.filter fun c => #(σ.productFiber C (a, c)) < R₀) : ℝ) ≤
      #C / 2 + (if a ∈ σ.badLocus B C R₀ then (#C : ℝ) / 2 else 0) := by
    intro a ha
    by_cases hb : a ∈ σ.badLocus B C R₀
    · simp only [hb, ↓reduceIte]
      have : (#(C.filter fun c => #(σ.productFiber C (a, c)) < R₀) : ℝ) ≤ #C := by
        exact_mod_cast card_filter_le _ _
      linarith
    · simp only [hb, ↓reduceIte]
      have hnb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀)) :=
        fun h => hb (mem_filter.2 ⟨ha, h⟩)
      have e2 : #((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀) =
          #B * #(C.filter fun c => σ.hRep4 C a c < R₀) := by
        rw [card_filter, sum_product, card_filter]; simp
      rw [e2] at hnb
      have h2 : (2 * (#B * #(C.filter fun c => σ.hRep4 C a c < R₀)) : ℝ) < #B * #C := by
        exact_mod_cast not_le.1 hnb
      have e : #(C.filter fun c => #(σ.productFiber C (a, c)) < R₀) = #(C.filter fun c => σ.hRep4 C a c < R₀) := rfl
      rw [e]
      nlinarith
  have hSmallLevelCardEq : #((σ.A' ×ˢ C).filter fun y => #(σ.productFiber C y) < R₀) =
      ∑ a ∈ σ.A', #(C.filter fun c => #(σ.productFiber C (a, c)) < R₀) := by
    simp only [card_filter]
    rw [sum_product]
  have hsum : (#((σ.A' ×ˢ C).filter fun y => #(σ.productFiber C y) < R₀) : ℝ) ≤
      #σ.A' * #C / 2 + #(σ.badLocus B C R₀) * #C / 2 := by
    rw [hSmallLevelCardEq, Nat.cast_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    have hsub : σ.badLocus B C R₀ ⊆ σ.A' := filter_subset _ _
    rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 hsub]
    simp only [sum_const, nsmul_eq_mul]
    ring
  have hLevelCardPartition := card_filter_add_card_filter_not (s := σ.A' ×ˢ C) (fun y => R₀ ≤ #(σ.productFiber C y))
  simp_rw [not_le] at hLevelCardPartition
  have hLevelCardSumCast : (#((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.productFiber C y)) : ℝ) +
      #((σ.A' ×ˢ C).filter fun y => #(σ.productFiber C y) < R₀) = #σ.A' * #C := by
    rw [← Nat.cast_mul, ← card_product]; exact_mod_cast hLevelCardPartition
  rw [card_product, Nat.cast_mul]
  have hC : (0 : ℝ) ≤ #C := Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ #σ.A' := Nat.cast_nonneg _
  nlinarith

end SumProductState

private noncomputable def chooseOrZero (Γ : Finset K) : K := if h : Γ.Nonempty then h.choose else 0

omit [NumberField K] in
private lemma choose_or_zero_mem {Γ : Finset K} (h : Γ.Nonempty) : chooseOrZero Γ ∈ Γ := by
  simp only [chooseOrZero, h, ↓reduceDIte]
  exact h.choose_spec

omit [Field K] [NumberField K] in
private lemma card_filter_product_eq_sum (Γ : Finset K) (r : K → K → Prop) :
    (#((Γ ×ˢ Γ).filter fun p => r p.1 p.2) : ℝ) = ∑ c ∈ Γ, (#(Γ.filter (r c)) : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  simp only [card_filter]
  push_cast
  rfl

omit [NumberField K] in
private lemma place_lt_two_mul_of_dyadic_rel {c c' : K} (hc : c ≠ 0) (hc' : c' ≠ 0) (h : (archimedeanDyadicSetoid K).r c c')
    (w : InfinitePlace K) : w c < 2 * w c' := by
  have e : ⌊Real.logb 2 (w c)⌋ = ⌊Real.logb 2 (w c')⌋ := congrFun h w
  have p : 0 < w c := w.pos_iff.2 hc
  have p' : 0 < w c' := w.pos_iff.2 hc'
  have h1 : Real.logb 2 (w c) < (⌊Real.logb 2 (w c')⌋ : ℝ) + 1 := e ▸ Int.lt_floor_add_one _
  have h2 : (⌊Real.logb 2 (w c')⌋ : ℝ) ≤ Real.logb 2 (w c') := Int.floor_le _
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) p] at h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) p'] at h2
  rw [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  linarith

theorem local_concentration_of_stuck : ConcentrationOfStuck := by
  intro ε κ κ₁ K₁ κ₃ R₀ K _ _ P A B C σ hκ hCeilBound hR₀ hB hC hBAux hCAux hP hPrecond hst hFourK
  obtain ⟨hStFirst, -, hSmallCard, -⟩ := hst
  choose! Δ m hFourK using hFourK
  have hProdNonempty : (σ.A' ×ˢ C).Nonempty := hStFirst.2.1.product hC
  have hProdCardPos : (0 : ℝ) < #(σ.A' ×ˢ C) := by exact_mod_cast hProdNonempty.card_pos
  have key : ∀ F : Finset K → ℝ, ∑ Γ ∈ (σ.A' ×ˢ C).image (σ.productFiberSeconds C),
      (#((σ.A' ×ˢ C).filter fun y => σ.productFiberSeconds C y = Γ) : ℝ) / #(σ.A' ×ˢ C) * F Γ =
      (∑ y ∈ σ.A' ×ˢ C, F (σ.productFiberSeconds C y)) / #(σ.A' ×ˢ C) := by
    intro F
    rw [sum_comp F (σ.productFiberSeconds C), sum_div]
    refine sum_congr rfl fun Γ _ => ?_
    rw [nsmul_eq_mul]
    ring
  have hCandNonempty : ∀ y ∈ σ.A' ×ˢ C, (σ.productFiberSeconds C y).Nonempty := fun y hy =>
    ⟨y.2, mem_image_of_mem _ (σ.self_mem_level_set C hy)⟩
  refine ⟨(σ.A' ×ˢ C).image (σ.productFiberSeconds C), fun Γ => #((σ.A' ×ˢ C).filter fun y => σ.productFiberSeconds C y = Γ) / #(σ.A' ×ˢ C),
    σ.badPrimes2 P C, Δ, fun q Γ => m q (chooseOrZero Γ), ?_, fun Γ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro Γ hΓ
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    exact ⟨hCandNonempty y hy, fun h => hCAux (σ.mem_candidates_spec C h).1⟩
  · have e := key fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at e
    rw [e]
    field_simp
  · intro Γ hΓ c hc c' hc'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hΓ
    obtain ⟨hcMemC, h1⟩ := σ.mem_candidates_spec C hc
    obtain ⟨hc2MemC, h2⟩ := σ.mem_candidates_spec C hc'
    have hr : σ.mu.r c c' := σ.mu.iseqv.trans (σ.mu.iseqv.symm h1) h2
    refine ⟨fun q hq => ?_, place_lt_two_mul_of_dyadic_rel (ne_of_mem_of_not_mem hcMemC hCAux) (ne_of_mem_of_not_mem hc2MemC hCAux)
      (hPrecond hr)⟩
    by_cases hqMem41 : q ∈ P
    · simp only [SumProductState.badPrimes2, mem_filter, not_and, not_or, not_not] at hq
      exact (hq hqMem41).2 c hcMemC c' hc2MemC hr
    · rw [hP q hqMem41 c (mem_union_right _ hcMemC), hP q hqMem41 c' (mem_union_right _ hc2MemC)]
  · rw [sum_filter]
    have e := key fun Γ => if R₀ ≤ #Γ then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at e
    rw [e, sum_boole, le_div_iff₀ hProdCardPos]
    have h4 := σ.card_le_four_mul_large_fibers C hB hCeilBound hSmallCard
    have : ((σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.productFiberSeconds C y)) =
        (σ.A' ×ˢ C).filter fun y => R₀ ≤ #(σ.productFiber C y) :=
      filter_congr fun y _ => by rw [σ.card_candidates_eq_card_level_set C hCAux]
    rw [this]
    linarith
  · intro q hq
    obtain ⟨⟨hΔ, hm, hExp, -⟩, hQSpec⟩ := hFourK q hq
    refine ⟨hΔ, ?_, ?_⟩
    · have e := key fun Γ => (∑ c ∈ Γ, |(valuationOrder2 q c : ℝ) - m q (chooseOrZero Γ)|) / #Γ
      simp only [mul_div_assoc]
      rw [e, σ.sum_candidates_average C hCAux fun Γ c => |(valuationOrder2 q c : ℝ) - m q (chooseOrZero Γ)|]
      rw [σ.expect_uniform_triple C hB fun _ c => |(valuationOrder2 q c : ℝ) - m q c|] at hExp
      refine le_trans (le_of_eq ?_) hExp
      congr 1
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨hProdMem16, h1⟩ := σ.mem_candidates_spec C (choose_or_zero_mem (hCandNonempty y hy))
      rw [← hm _ (mem_product.1 hy).2 _ hProdMem16 h1]
    · rw [sum_filter]
      have e := key fun Γ => if R₀ ≤ #Γ then
        (#((Γ ×ˢ Γ).filter fun p => p.1 = p.2 ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (p.2 / p.1 - 1)) : ℝ) / (#Γ : ℝ) ^ 2 else 0
      simp only [mul_ite, mul_zero, ← mul_div_assoc] at e
      rw [e]
      refine hQSpec.trans (le_of_eq ?_)
      rw [SumProductState.nearPairMass, σ.copy_prob_eq_candidate_average C hB hCAux fun a c c' =>
        R₀ ≤ σ.hRep4 C a c ∧ (c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (c' / c - 1))]
      congr 1
      let G : Finset K → K → ℝ := fun Γ c =>
        if R₀ ≤ #Γ then (#(Γ.filter fun c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (c' / c - 1)) : ℝ) / #Γ else 0
      refine Eq.trans (b := ∑ y ∈ σ.A' ×ˢ C, G (σ.productFiberSeconds C y) y.2) (sum_congr rfl fun y _ => ?_)
        (Eq.trans (σ.sum_candidates_average C hCAux G).symm (sum_congr rfl fun y _ => ?_))
      · have hrx : σ.hRep4 C y.1 y.2 = #(σ.productFiberSeconds C y) := (σ.card_candidates_eq_card_level_set C hCAux y).symm
        simp only [G, hrx]
        split_ifs with h
        · simp only [h, true_and]
        · simp [h]
      · simp only [G]
        split_ifs with h
        · have hc := card_filter_product_eq_sum (σ.productFiberSeconds C y) fun c c' => c = c' ∨ (Δ q : ℤ) ≤ 3 * valuationOrder2 q (c' / c - 1)
          beta_reduce at hc
          rw [← sum_div, div_div, ← sq]
          congr 1
          convert hc.symm
        · simp

end ArithmeticResults.SumProduct2
