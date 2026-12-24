/- Reading edition
Relates replicated tensors to pulled back inputs, proving nonvanishing and valuation
monotonicity, additivity of the support integral over finite Minkowski sums of nonempty
sets, and an averaging lower bound for valuations.
-/

module

public import P.Auxiliary.G.GradedValuationBasicApiPart2
public import P.Auxiliary.S.SpreadGainAndChainedConfigurationsPart3

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FlatValuationAveraging
open Flat (halfSupportIntegral)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]


open Classical in
theorem replicated_tensor_apply (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    replicate3 T A z =
      if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [replicate3, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr ⟨fun h v a => h (v, a), fun h p => h p.1 p.2⟩ rfl rfl
  · exact fun x _ hx => if_neg fun h => hx (funext fun v => (h (v, a₀)).symm)
  · simp

def pullbackReplicate (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ :=
  replicate3 T A fun p => x (h p) p.1

theorem regrouped_tensor_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) :
    pullbackReplicate h T ≠ 0 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x₀, ?_⟩
  simpa [pullbackReplicate, replicated_tensor_apply T a₀] using hx

theorem copied_val_le_regrouped_val {Q : Type} (F : TensorValuation Q) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (mkLabeled (replicate3 T A) (y ∘ h)) ≤ F.val (mkLabeled (pullbackReplicate h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  let σ : P → V → A := fun p v => Classical.epsilon fun a => h (v, a) = p
  have hσ : ∀ v a, h (v, σ (h (v, a)) v) = h (v, a) := fun v a =>
    Classical.epsilon_spec (p := fun a' => h (v, a') = h (v, a)) ⟨a, rfl⟩
  rw [← F.push']
  refine F.upper_companion (RatRestricts.sub2 (fun p w => if ∀ q, h q = p → w q = w (q.1, σ p q.1) then 1 else 0)
    (fun p w v => w (v, σ p v)) fun z => ?_) y
  simp only [AuxiliaryTheory.push, pullbackReplicate, Fintype.prod_boole]
  by_cases hA : ∀ p q, h q = p → z p q = z p (q.1, σ p q.1)
  · rw [if_pos hA, one_mul]
    congr 1
    funext q
    exact hA _ q rfl
  · rw [if_neg hA, zero_mul, replicated_tensor_apply T a₀]
    push_neg at hA
    obtain ⟨p, ⟨v, a⟩, rfl, hq⟩ := hA
    refine if_neg fun hc => hq ?_
    have h1 := (hc v a).trans (hc v (σ (h (v, a)) v)).symm
    simp only [hσ] at h1
    exact h1

open Pointwise in
theorem support_integral_finset_sum {K : B → Set EuclideanPlane} (hK : ∀ b, (K b).Finite) (hNonzero : ∀ b, (K b).Nonempty)
    (s : Finset B) :
    halfSupportIntegral2 (∑ b ∈ s, K b) = ∑ b ∈ s, halfSupportIntegral2 (K b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← Set.singleton_zero, halfPerimeter_singleton]
  | @insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, halfPerimeter_add (hK b).isBounded
      (sum_induction K (·.Finite) (fun _ _ => Set.Finite.add) Set.finite_zero
        fun b _ => hK b).isBounded (hNonzero b)
      (sum_induction K (·.Nonempty) (fun _ _ => Set.Nonempty.add) Set.zero_nonempty
        fun b _ => hNonzero b), ih]

abbrev FiberSelection (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_fiber_selection {node : A → B} (hn : Function.Surjective node) :
    Nonempty (FiberSelection node) :=
  ⟨fun b => ⟨_, (hn b).choose_spec⟩⟩

open Pointwise in
theorem half_support_fiber_selection_sum [Fintype A] [Fintype B] [DecidableEq B] {node : A → B}
    (hn : Function.Surjective node)
    (pos : A → EuclideanPlane) : halfSupportIntegral (fun a : FiberSelection node => ∑ b, pos (a b)) = ∑ b, halfSupportIntegral2 (nodePositions node pos b) := by
  rw [halfSupport_eq_halfPerimeter, ← support_integral_finset_sum (K := nodePositions node pos) (fun b => (Set.toFinite _).image pos)
    (fun b => (hn b).elim fun a ha => ⟨pos a, a, ha, rfl⟩) univ]
  congr 1
  ext p
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose f hf hfg using hg
    exact ⟨fun b => ⟨f b, hf b⟩, sum_congr rfl fun b _ => hfg b⟩

theorem flat_val_fiber_diagonal (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A]
    [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node)
    (y : P → EuclideanPlane)
    (pos : A → EuclideanPlane) (b : B) :
    G.val (mkLabeled (diagonalIndicator (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      halfSupportIntegral2 (nodePositions node pos b) * Real.log (Fintype.card M) := by
  obtain ⟨a₀, ha₀⟩ := hn b
  haveI : Nonempty ((({a | node a = b} : Finset A).map .inr : Finset (P ⊕ A))) :=
    ⟨⟨.inr a₀, by simp [ha₀]⟩⟩
  rw [G.val_uniform, G.g_eq_half_support_integral, halfSupport_eq_halfPerimeter]
  congr 2
  ext p
  simp [nodePositions]

theorem flat_val_le_average_translates (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ)
    (y : ι → V → EuclideanPlane)
    (o : ι → EuclideanPlane) (centroid : V → EuclideanPlane) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • centroid v) :
    Fintype.card ι * G.val (mkLabeled T centroid) ≤ ∑ i, G.val (mkLabeled T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hEqAverageDiff : centroid = ∑ i, (Fintype.card ι : ℝ)⁻¹ • fun v => y i v - o i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, hm, smul_smul, inv_mul_cancel₀ hN.ne',
      one_smul]
  have ht : ∀ i, G.val (mkLabeled T fun v => y i v - o i) = G.val (mkLabeled T (y i)) := fun i => by
    simpa [sub_eq_add_neg] using G.val_translate (mkLabeled T (y i)) (-o i)
  have h := (G.convexOn_val T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v - o i) (fun _ _ => inv_nonneg.2 hN.le)
    (by simp [hN.ne'])
    fun _ _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← hEqAverageDiff] at h
  simp only [ht, ← mul_sum] at h
  rwa [← div_eq_inv_mul, le_div_iff₀' hN] at h

end AuxiliaryTheory.PlanarValuation.FlatValuationAveraging
