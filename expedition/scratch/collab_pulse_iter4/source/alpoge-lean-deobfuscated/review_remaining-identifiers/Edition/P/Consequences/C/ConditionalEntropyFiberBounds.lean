/- Reading edition
Bounds conditional entropy using fiber cardinalities outside an exceptional event and
proves that conditioning on an independent uniform coordinate leaves conditional entropy
unchanged.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ConditionalEntropyBounds
open Finset Real
open scoped Classical

theorem sum_negMulLog_le {ι : Type} (s : Finset ι) (q : ι → ℝ) (k : ℕ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hk : #s ≤ k) :
    ∑ i ∈ s, negMulLog (q i) ≤ negMulLog (∑ i ∈ s, q i) + (∑ i ∈ s, q i) * Real.log k := by
  set Q := ∑ i ∈ s, q i with hQ
  have hQNonneg : 0 ≤ Q := Finset.sum_nonneg hq
  rcases hQNonneg.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, q i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).1 h0.symm
    rw [Finset.sum_congr rfl fun i hi => by rw [hz i hi], ← h0]
    simp
  have hSNonempty : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hQ, h] at hpos
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hSNonempty.card_pos
  have hJensen : ∑ i ∈ s, (1 / (#s : ℝ)) • negMulLog (q i / Q) ≤
      negMulLog (∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q)) :=
    Real.concaveOn_negMulLog.le_map_sum (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.2 (div_nonneg (hq i hi) hpos.le))
  have hWeightSum : ∑ i ∈ s, (1 / (#s : ℝ)) • (q i / Q) = 1 / #s := by
    simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ← hQ, div_self hpos.ne', mul_one]
  rw [hWeightSum] at hJensen
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJensen
  have hEntropyLe : ∑ i ∈ s, negMulLog (q i / Q) ≤ Real.log #s := by
    have h1 : negMulLog (1 / (#s : ℝ)) = 1 / #s * Real.log #s := by
      simp [negMulLog, Real.log_inv]
    rw [h1] at hJensen
    exact le_of_mul_le_mul_left hJensen (by positivity)
  have hNegMulLogSplit : ∀ i ∈ s, negMulLog (q i) = q i / Q * negMulLog Q + Q * negMulLog (q i / Q) := by
    intro i _
    rw [← negMulLog_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl hNegMulLogSplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
    ← hQ, div_self hpos.ne', one_mul]
  have hk' : Real.log #s ≤ Real.log k :=
    Real.log_le_log hcard (by exact_mod_cast hk)
  nlinarith

theorem negMulLog_add_le {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    negMulLog (g + h) ≤ negMulLog g + negMulLog h := by
  simp only [negMulLog]
  have h1 : g * Real.log g ≤ g * Real.log (g + h) := by
    rcases hg.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hg
  have h2 : h * Real.log h ≤ h * Real.log (g + h) := by
    rcases hh.eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log h0 (by linarith)) hh
  nlinarith

namespace FiniteDistribution
variable {Ω α β : Type}

theorem prob_split_by_event (μ : ArithmeticResults.SumProduct2.FiniteDistribution Ω) (P E : Ω → Prop) :
    μ.hProb2 P = μ.hProb2 (fun ω => P ω ∧ E ω) + μ.hProb2 (fun ω => P ω ∧ ¬ E ω) := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
  rw [← Finset.sum_filter_add_sum_filter_not (μ.supp.filter P) E, Finset.filter_filter, Finset.filter_filter]

theorem sum_prob_event_fibers2 (μ : ArithmeticResults.SumProduct2.FiniteDistribution Ω) (E : Ω → Prop) (Y : Ω → β) :
    ∑ y ∈ μ.supp.image Y, μ.hProb2 (fun ω => E ω ∧ Y ω = y) = μ.hProb2 E := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image Y) (g := Y)
    (fun ω hω => Finset.mem_image_of_mem Y (Finset.mem_filter.1 hω).1)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.filter_filter]

theorem prob_true3 (μ : ArithmeticResults.SumProduct2.FiniteDistribution Ω) (hμ : μ.IsProbability) : μ.hProb2 (fun _ => True) = 1 := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
  rw [Finset.filter_true_of_mem fun _ _ => trivial]
  exact hμ.2

theorem partition_entropy_comp_injective2 {γ : Type} (μ : ArithmeticResults.SumProduct2.FiniteDistribution Ω) (X : Ω → α) (e : α → γ)
    (he : Function.Injective e) : μ.partitionEntropy (fun ω => e (X ω)) = μ.partitionEntropy X := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.partitionEntropy]
  have hImageEq : μ.supp.image (fun ω => e (X ω)) = (μ.supp.image X).image e := by
    rw [Finset.image_image]; rfl
  rw [hImageEq, Finset.sum_image fun x _ y _ h => he h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [he.eq_iff]

theorem sum_negMulLog_fiber_le (μ : ArithmeticResults.SumProduct2.FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β)
    (E : Ω → Prop) (y : β) (k : ℕ) (hk : #((μ.supp.filter fun ω => E ω ∧ Y ω = y).image X) ≤ k) :
    ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
        negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) ≤
      negMulLog (μ.hProb2 fun ω => E ω ∧ Y ω = y) + μ.hProb2 (fun ω => E ω ∧ Y ω = y) * Real.log k := by
  set F := (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y) with hF
  set V := (μ.supp.filter fun ω => E ω ∧ Y ω = y).image X with hV
  set s := F.filter fun v => v.1 ∈ V with hs
  have hProbZero : ∀ v ∈ F, v ∉ s → (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) = 0 := by
    intro v hvMem22 hvs
    simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
    refine Finset.sum_eq_zero fun ω hω => ?_
    exfalso
    obtain ⟨hω, hWitness, hE⟩ := by simpa using hω
    apply hvs
    rw [hs, Finset.mem_filter]
    refine ⟨hvMem22, ?_⟩
    have hy : v.2 = y := (Finset.mem_filter.1 hvMem22).2
    rw [hV, Finset.mem_image]
    refine ⟨ω, Finset.mem_filter.2 ⟨hω, hE, ?_⟩, ?_⟩
    · rw [← hy, ← hWitness]
    · rw [← hWitness]
  have hsub : s ⊆ F := Finset.filter_subset _ _
  have h1 : ∑ v ∈ F, negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hvMem22 hvs => by rw [hProbZero v hvMem22 hvs, negMulLog_zero]).symm
  have h2 : ∑ v ∈ F, (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) =
      ∑ v ∈ s, (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) :=
    (Finset.sum_subset hsub fun v hvMem22 hvs => hProbZero v hvMem22 hvs).symm
  have h3 : ∑ v ∈ F, (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω) = μ.hProb2 fun ω => E ω ∧ Y ω = y := by
    simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
    rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter fun ω => E ω ∧ Y ω = y) (t := F)
      (g := fun ω => (X ω, Y ω)) ?_]
    · refine Finset.sum_congr rfl fun v hWitness => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω
      have hy : v.2 = y := (Finset.mem_filter.1 hWitness).2
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, hv', hE⟩
        exact ⟨h, ⟨hE, by rw [← hy, ← hv']⟩, hv'⟩
      · rintro ⟨h, ⟨hE, _⟩, hv'⟩
        exact ⟨h, hv', hE⟩
    · intro ω hω
      obtain ⟨hω, _, hy⟩ := Finset.mem_filter.1 hω
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hω, hy⟩
  have hcard : #s ≤ k := by
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun v hWitness => ?_) ?_) hk
    · exact (Finset.mem_filter.1 hWitness).2
    · intro v hWitness v' hv' h
      have hy : v.2 = y := (Finset.mem_filter.1 (hsub hWitness)).2
      have hy' : v'.2 = y := (Finset.mem_filter.1 (hsub hv')).2
      exact Prod.ext h (hy.trans hy'.symm)
  have hnn : ∀ v ∈ s, 0 ≤ μ.hProb2 fun ω => (X ω, Y ω) = v ∧ E ω :=
    fun v _ => Finset.sum_nonneg fun ω _ => hμ.1 ω
  rw [h1, ← h3, h2]
  exact sum_negMulLog_le s _ k hnn hcard

end FiniteDistribution

variable {Ω α β : Type}

theorem condEntropy_le_of_good_fibers (μ : FiniteDistribution Ω) (hμ : μ.IsProbability) (X : Ω → α) (Y : Ω → β) (G : Ω → Prop)
    (M n : ℕ) (hM : 1 ≤ M) (hFiberCard6 : ∀ y, #((μ.supp.filter fun ω => G ω ∧ Y ω = y).image X) ≤ M)
    (hImageCard : #(μ.supp.image X) ≤ n) :
    μ.condEntropy X Y ≤ Real.log 2 + Real.log M + μ.hProb2 (fun ω => ¬ G ω) * Real.log n := by
  have hFiberCard : ∀ y, #((μ.supp.filter fun ω => ¬ G ω ∧ Y ω = y).image X) ≤ n := fun y =>
    le_trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))) hImageCard
  have hnn : ∀ P : Ω → Prop, 0 ≤ μ.hProb2 P := fun P => Finset.sum_nonneg fun ω _ => hμ.1 ω
  set g : β → ℝ := fun y => μ.hProb2 fun ω => G ω ∧ Y ω = y with hg
  set h : β → ℝ := fun y => μ.hProb2 fun ω => ¬ G ω ∧ Y ω = y with hh
  have hSumFiber : ∀ y ∈ μ.supp.image Y,
      ∑ v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y),
          negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v) - negMulLog (μ.hProb2 fun ω => Y ω = y) ≤
        (g y + h y) * Real.log 2 + g y * Real.log M + h y * Real.log n := by
    intro y _
    have hsplit : ∀ v, negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v) ≤
        negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ G ω) +
          negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v ∧ ¬ G ω) := by
      intro v
      rw [FiniteDistribution.prob_split_by_event μ _ G]
      exact negMulLog_add_le (hnn _) (hnn _)
    have hY : μ.hProb2 (fun ω => Y ω = y) = g y + h y := by
      rw [FiniteDistribution.prob_split_by_event μ _ G]
      simp only [hg, hh, ArithmeticResults.SumProduct2.FiniteDistribution.hProb2]
      congr 1 <;> exact Finset.sum_congr (Finset.filter_congr fun ω _ => and_comm) fun _ _ => rfl
    have h2 := sum_negMulLog_le (Finset.univ : Finset Bool) (fun b => if b then g y else h y) 2
      (fun b _ => by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> exact hnn _)
      (by simp)
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Nat.cast_ofNat] at h2
    have hG := FiniteDistribution.sum_negMulLog_fiber_le μ hμ X Y G y M (hFiberCard6 y)
    have hB := FiniteDistribution.sum_negMulLog_fiber_le μ hμ X Y (fun ω => ¬ G ω) y n (by convert hFiberCard y)
    have hS := Finset.sum_le_sum fun v (_ : v ∈ (μ.supp.image fun ω => (X ω, Y ω)).filter (fun v => v.2 = y)) =>
      hsplit v
    rw [Finset.sum_add_distrib] at hS
    rw [hY]
    simp only [hg, hh] at hG hB h2 ⊢
    linarith
  have hfw := Finset.sum_fiberwise_of_maps_to (s := μ.supp.image fun ω => (X ω, Y ω)) (t := μ.supp.image Y)
    (g := Prod.snd) (f := fun v => negMulLog (μ.hProb2 fun ω => (X ω, Y ω) = v)) (by
      intro v hWitness
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hWitness
      exact Finset.mem_image_of_mem Y hω)
  have key := Finset.sum_le_sum hSumFiber
  rw [Finset.sum_sub_distrib] at key
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.condEntropy, ArithmeticResults.SumProduct2.FiniteDistribution.partitionEntropy]
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    convert hfw.symm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib]
  have hsG : ∑ y ∈ μ.supp.image Y, g y = μ.hProb2 G := FiniteDistribution.sum_prob_event_fibers2 μ G Y
  have hsB : ∑ y ∈ μ.supp.image Y, h y = μ.hProb2 fun ω => ¬ G ω := FiniteDistribution.sum_prob_event_fibers2 μ _ Y
  have hProbSplit := FiniteDistribution.prob_split_by_event μ (fun _ => True) G
  simp only [true_and] at hProbSplit
  rw [FiniteDistribution.prob_true3 μ hμ] at hProbSplit
  have hLogMNonneg : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hsG, hsB]
  have := hnn (fun ω => ¬ G ω)
  have hProbLe : μ.hProb2 G ≤ 1 := by linarith
  nlinarith

theorem mul_negMulLog_div {p n : ℝ} (hn : 0 < n) : n * negMulLog (p / n) = negMulLog p + p * Real.log n := by
  rw [div_eq_mul_inv, negMulLog_mul]
  have h : negMulLog n⁻¹ = n⁻¹ * Real.log n := by simp only [negMulLog, Real.log_inv]; ring
  rw [h]
  have hn' : n * n⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  linear_combination (negMulLog p + p * Real.log n) * hn'

section Uniform
variable {γ δ ζ : Type}

attribute [local instance 2000] Classical.propDecidable

theorem uniform_prob_eq_card_filter_div_card2 (s : Finset Ω) (E : Ω → Prop) :
    (FiniteDistribution.uniform2 s).hProb2 E = #(s.filter E) / #s := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.hProb2, ArithmeticResults.SumProduct2.FiniteDistribution.uniform2, Finset.sum_const, nsmul_eq_mul]
  ring

theorem uniform_is_probability (s : Finset Ω) (hs : s.Nonempty) : (FiniteDistribution.uniform2 s).IsProbability := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.uniform2, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  exact mul_one_div_cancel this.ne'

theorem card_filter_triple_outer (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2)) = #((A ×ˢ C).filter P) * #B := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun ω => ((ω.1, ω.2.2), ω.2.1)) (fun x => (x.1.1, x.2, x.1.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hx ⊢
    tauto
  · intro ω _
    rfl
  · intro x _
    rfl

theorem card_filter_triple_fixed_middle (A : Finset α) (B : Finset β) (C : Finset γ) (P : α × γ → Prop) {b : β}
    (hb : b ∈ B) :
    #((A ×ˢ B ×ˢ C).filter fun ω => P (ω.1, ω.2.2) ∧ ω.2.1 = b) = #((A ×ˢ C).filter P) := by
  refine Finset.card_nbij' (fun ω => (ω.1, ω.2.2)) (fun x => (x.1, b, x.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω ⊢
    tauto
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hx ⊢
    tauto
  · intro ω hω
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hω
    ext <;> simp [hω.2.2]
  · intro x _
    rfl

theorem entropy_pair_uniform_middle (A : Finset α) (B : Finset β) (C : Finset γ) (hA : A.Nonempty)
    (hB : B.Nonempty) (hC : C.Nonempty) (F : α × γ → δ) :
    (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).partitionEntropy (fun ω => (F (ω.1, ω.2.2), ω.2.1)) =
      (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).partitionEntropy (fun ω => F (ω.1, ω.2.2)) + Real.log #B := by
  set S := A ×ˢ B ×ˢ C with hS
  have hSNonempty2 : S.Nonempty := hA.product (hB.product hC)
  have hBCardPos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hExtensionRelation : S.image (fun ω => (F (ω.1, ω.2.2), ω.2.1)) = S.image (fun ω => F (ω.1, ω.2.2)) ×ˢ B := by
    ext ⟨v, b⟩
    simp only [Finset.mem_image, Finset.mem_product, hS, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨a, b', c, ⟨ha, hb', hc⟩, hWitness, rfl⟩
      exact ⟨⟨a, b', c, ⟨ha, hb', hc⟩, hWitness⟩, hb'⟩
    · rintro ⟨⟨a, b', c, ⟨ha, _, hc⟩, hWitness⟩, hb⟩
      exact ⟨a, b, c, ⟨ha, hb, hc⟩, hWitness, rfl⟩
  have hProbEq : ∀ v, ∀ b ∈ B, (FiniteDistribution.uniform2 S).hProb2 (fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      (FiniteDistribution.uniform2 S).hProb2 (fun ω => F (ω.1, ω.2.2) = v) / #B := by
    intro v b hb
    rw [uniform_prob_eq_card_filter_div_card2, uniform_prob_eq_card_filter_div_card2]
    have e1 := card_filter_triple_fixed_middle A B C (fun p => F p = v) hb
    have e2 := card_filter_triple_outer A B C (fun p => F p = v)
    rw [← hS] at e1 e2
    have c1 : #(S.filter fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) = #((A ×ˢ C).filter fun p => F p = v) := by
      rw [← e1]
      apply congrArg
      ext ω
      simp only [Finset.mem_filter, Prod.mk.injEq]
    have c2 : #(S.filter fun ω => F (ω.1, ω.2.2) = v) = #((A ×ˢ C).filter fun p => F p = v) * #B := by
      rw [← e2]
    rw [c1, c2]
    push_cast
    rw [mul_div_right_comm, mul_div_assoc, div_self hBCardPos.ne', mul_one]
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.partitionEntropy]
  have hsupp : (FiniteDistribution.uniform2 S).supp = S := rfl
  rw [hsupp, hExtensionRelation, Finset.sum_product]
  have hEntropyEq : ∀ v, ∑ b ∈ B, negMulLog ((FiniteDistribution.uniform2 S).hProb2 fun ω => (F (ω.1, ω.2.2), ω.2.1) = (v, b)) =
      negMulLog ((FiniteDistribution.uniform2 S).hProb2 fun ω => F (ω.1, ω.2.2) = v) +
        (FiniteDistribution.uniform2 S).hProb2 (fun ω => F (ω.1, ω.2.2) = v) * Real.log #B := by
    intro v
    rw [Finset.sum_congr rfl fun b hb => by rw [hProbEq v b hb], Finset.sum_const, nsmul_eq_mul,
      mul_negMulLog_div hBCardPos]
  rw [Finset.sum_congr rfl fun v _ => hEntropyEq v, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum := FiniteDistribution.sum_prob_event_fibers2 (FiniteDistribution.uniform2 S) (fun _ => True) (fun ω => F (ω.1, ω.2.2))
  simp only [true_and] at hsum
  rw [hsupp] at hsum
  rw [hsum, FiniteDistribution.prob_true3 _ (uniform_is_probability S hSNonempty2), one_mul]

end Uniform

theorem condEntropy_uniform_middle_eq {α β γ δ ζ : Type} (A : Finset α) (B : Finset β) (C : Finset γ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (X : α × γ → δ) (Y : α × γ → ζ) :
    (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => X (ω.1, ω.2.2)) (fun ω => (Y (ω.1, ω.2.2), ω.2.1)) =
      (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).condEntropy (fun ω => X (ω.1, ω.2.2)) (fun ω => Y (ω.1, ω.2.2)) := by
  simp only [ArithmeticResults.SumProduct2.FiniteDistribution.condEntropy]
  have hrel := FiniteDistribution.partition_entropy_comp_injective2 (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C))
    (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) (Equiv.prodAssoc δ ζ β) (Equiv.injective _)
  have h1 : (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).partitionEntropy (fun ω => (X (ω.1, ω.2.2), (Y (ω.1, ω.2.2), ω.2.1))) =
      (FiniteDistribution.uniform2 (A ×ˢ B ×ˢ C)).partitionEntropy (fun ω => ((X (ω.1, ω.2.2), Y (ω.1, ω.2.2)), ω.2.1)) := hrel
  rw [h1, entropy_pair_uniform_middle A B C hA hB hC (fun p => (X p, Y p)),
    entropy_pair_uniform_middle A B C hA hB hC Y]
  ring

end ArithmeticResults.SumProduct2.ConditionalEntropyBounds
