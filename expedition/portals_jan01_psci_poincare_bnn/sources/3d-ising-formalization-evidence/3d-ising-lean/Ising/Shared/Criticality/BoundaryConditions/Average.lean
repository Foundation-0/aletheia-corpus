import Ising.Shared.Criticality.BoundaryConditions.Insertion
import Ising.Shared.Criticality.BoundaryConditions.Trifurcation
import Ising.Shared.Criticality.BoundaryConditions.TwoCluster

/-!
# FV-ADCS: few points of the cores are connected to the boundary (assembly of L8)

Everything here is proved, from insertion tolerance (`adcsProb_union_ge`), the trifurcation
count (`adcs_card_tri_le`) and the two-cluster lemma (`adcs_card_reach_sq_le`), for bond
sets `E_H ⊆ E_G` on an arbitrary vertex type.

* `adcs_expect_le_of_sq_le`: a Cauchy–Schwarz (Jensen) inequality on a finite probability
  space: if `W ≤ N` and `W² ≤ 2 S` off the event `K`, then `E W ≤ N P(K) + √(2 E S)`.
* `adcs_sum_connTo_le` (**L8**): for pairwise disjoint cores `(D i, F i)`, `i ∈ X`, each
  connected by its own bonds `F i ⊆ E_H`,
  `Σ_i Σ_{y ∈ D i} μ(y ↔_H Y) ≤ |X| √(2 s) + N c⁻¹ |Y|`,
  where `N` bounds the sizes of the cores, `c` is a lower bound for their insertion-tolerance
  constants and `s` an upper bound for the pair sums `Σ_{y, z ∈ D i} μ(y ↔_H z)`.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- **Cauchy–Schwarz on a finite probability space.** Let `p` be a probability vector on `s`,
`W, S` natural-valued functions and `K` an event, with `W ≤ N` everywhere and `W² ≤ 2 S` off
`K`. Then `E W ≤ N · P(K) + √(2 · E S)`. -/
theorem adcs_expect_le_of_sq_le {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ ω ∈ s, 0 ≤ p ω) (hp1 : ∑ ω ∈ s, p ω = 1) (W S : Ω → ℕ) (K : Ω → Prop)
    [DecidablePred K] (N : ℕ) (hW : ∀ ω ∈ s, W ω ≤ N)
    (hWS : ∀ ω ∈ s, ¬ K ω → W ω ^ 2 ≤ 2 * S ω) :
    ∑ ω ∈ s, p ω * (W ω : ℝ) ≤
      N * ∑ ω ∈ s with K ω, p ω + √(2 * ∑ ω ∈ s, p ω * (S ω : ℝ)) := by
  have hpt : ∀ ω ∈ s, p ω * (W ω : ℝ) ≤
      (N : ℝ) * (if K ω then p ω else 0) + p ω * √(2 * (S ω : ℝ)) := by
    intro ω hω
    have h0 := hp ω hω
    have hsq := Real.sqrt_nonneg (2 * (S ω : ℝ))
    by_cases hK : K ω
    · simp only [hK, ↓reduceIte]
      have h1 : (W ω : ℝ) ≤ N := by exact_mod_cast hW ω hω
      nlinarith [mul_nonneg h0 hsq, mul_le_mul_of_nonneg_left h1 h0]
    · simp only [hK, ↓reduceIte, mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ h0
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
      exact_mod_cast hWS ω hω hK
  have hjensen : ∑ ω ∈ s, p ω * √(2 * (S ω : ℝ)) ≤ √(2 * ∑ ω ∈ s, p ω * (S ω : ℝ)) := by
    have h := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := s) (w := p)
      (p := fun ω ↦ 2 * (S ω : ℝ)) hp hp1 (fun ω _ ↦ by
        simp only [Set.mem_Ici]
        positivity)
    simp only [smul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ ↦ by ring
  calc ∑ ω ∈ s, p ω * (W ω : ℝ)
      ≤ ∑ ω ∈ s, ((N : ℝ) * (if K ω then p ω else 0) + p ω * √(2 * (S ω : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = N * ∑ ω ∈ s with K ω, p ω + ∑ ω ∈ s, p ω * √(2 * (S ω : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter]
    _ ≤ _ := by linarith

omit [DecidableEq V] in
/-- The set `S` of connected pairs is contained in the set of all connected pairs of points of
the core. -/
theorem adcsPairs_subset (η : Finset (Sym2 V)) (Y D : Finset V)
    [DecidablePred fun q : V × V ↦ adcsConn η q.1 q.2] :
    adcsPairs η Y D ⊆ (D ×ˢ D).filter fun q ↦ adcsConn η q.1 q.2 := by
  intro q hq
  obtain ⟨h1, h2, h3⟩ := adcsPairs_mem_iff.1 hq
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨adcsReach_subset η Y D h1, adcsReach_subset η Y D h2⟩, h3⟩

open Classical in
/-- **L8** (general graph form). Let `E_H ⊆ E_G`, let `(D i, F i)`, `i ∈ X`, be pairwise
disjoint cores with `F i ⊆ E_H` a set of bonds inside `D i` that connects `D i`, let `Y` be a
finite set of vertices, and suppose `|D i| ≤ N`, `0 < c ≤ ∏_{e ∈ F i} min(1, J_e²/2)/2` and
`Σ_{y, z ∈ D i} μ(y ↔_H z) ≤ s` for every `i ∈ X`. Then
`Σ_{i ∈ X} Σ_{y ∈ D i} μ(y ↔_H Y) ≤ |X| √(2 s) + N c⁻¹ |Y|`.

For each core, `|W| ≤ |D| 1[K] + √(2 |S|)` (L7), `E √(2|S|) ≤ √(2 E|S|)` (Jensen), `E|S|` is
at most the pair sum, `μ(K) ≤ c⁻¹ μ(CT)` (insertion tolerance and branch creation), and the
coarse trifurcations of any configuration are at most `|Y|` (L5). -/
theorem adcs_sum_connTo_le {ι : Type*} (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hHG : EH ⊆ EG) (hJ : ∀ e ∈ EG, 0 ≤ J e) (Y : Finset V) (X : Finset ι) (D : ι → Finset V)
    (F : ι → Finset (Sym2 V)) (hFH : ∀ i ∈ X, F i ⊆ EH)
    (hF : ∀ i ∈ X, ∀ e ∈ F i, ∀ v ∈ e, v ∈ D i)
    (hdisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (D i) (D j))
    (hconn : ∀ i ∈ X, ∀ y ∈ D i, ∀ z ∈ D i, adcsConn (F i) y z)
    (c : ℝ) (hc : 0 < c) (hcF : ∀ i ∈ X, c ≤ ∏ e ∈ F i, min 1 (J e ^ 2 / 2) / 2)
    (N : ℕ) (hN : ∀ i ∈ X, #(D i) ≤ N) (s : ℝ)
    (hs : ∀ i ∈ X, ∑ y ∈ D i, ∑ z ∈ D i,
      adcsProb EH EG J (fun ξ ↦ adcsConn (ξ ∩ EH) y z) ≤ s) :
    ∑ i ∈ X, ∑ y ∈ D i, adcsProb EH EG J (fun ξ ↦ adcsConnTo (ξ ∩ EH) y Y) ≤
      #X * √(2 * s) + N * c⁻¹ * #Y := by
  set pt : Finset (Sym2 V) → ℝ := fun ξ ↦ adcsProb EH EG J (fun η ↦ η = ξ) with hpt
  have hpt0 : ∀ ξ ∈ EG.powerset, 0 ≤ pt ξ := fun ξ _ ↦ adcsProb_nonneg EH EG J hHG hJ _
  have hpt1 : ∑ ξ ∈ EG.powerset, pt ξ = 1 := adcs_sum_point_eq_one EH EG J hHG hJ
  -- the probability of the coarse trifurcation of the core `i`
  set ct : ι → ℝ := fun i ↦
    adcsProb EH EG J (fun ξ ↦ adcsCT (ξ ∩ EH) Y (D i) (F i)) with hct
  -- one core
  have hcore : ∀ i ∈ X, ∑ y ∈ D i, adcsProb EH EG J (fun ξ ↦ adcsConnTo (ξ ∩ EH) y Y) ≤
      N * c⁻¹ * ct i + √(2 * s) := by
    intro i hi
    -- the expectation of `|W|`
    have hW : ∑ y ∈ D i, adcsProb EH EG J (fun ξ ↦ adcsConnTo (ξ ∩ EH) y Y) =
        ∑ ξ ∈ EG.powerset, pt ξ * (#(adcsReach (ξ ∩ EH) Y (D i)) : ℝ) :=
      adcs_sum_prob_eq EH EG J hHG hJ (D i) fun y ξ ↦ adcsConnTo (ξ ∩ EH) y Y
    -- the expectation of `|S|`
    have hS : ∑ ξ ∈ EG.powerset, pt ξ * (#(adcsPairs (ξ ∩ EH) Y (D i)) : ℝ) ≤ s := by
      refine le_trans ?_ (hs i hi)
      rw [← Finset.sum_product (D i) (D i)
        (fun q ↦ adcsProb EH EG J (fun ξ ↦ adcsConn (ξ ∩ EH) q.1 q.2)),
        adcs_sum_prob_eq EH EG J hHG hJ (D i ×ˢ D i) fun q ξ ↦ adcsConn (ξ ∩ EH) q.1 q.2]
      refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hpt0 ξ hξ)
      exact_mod_cast Finset.card_le_card (adcsPairs_subset (ξ ∩ EH) Y (D i))
    -- Cauchy–Schwarz
    have hCS := adcs_expect_le_of_sq_le EG.powerset pt hpt0 hpt1
      (fun ξ ↦ #(adcsReach (ξ ∩ EH) Y (D i))) (fun ξ ↦ #(adcsPairs (ξ ∩ EH) Y (D i)))
      (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i)) N
      (fun ξ _ ↦ (Finset.card_le_card (adcsReach_subset _ _ _)).trans (hN i hi))
      (fun ξ _ hK ↦ adcs_card_reach_sq_le (ξ ∩ EH) Y (D i) hK)
    -- insertion tolerance and branch creation
    have hK : adcsProb EH EG J (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i)) ≤ c⁻¹ * ct i := by
      have h1 := adcsProb_union_ge EH EG J hHG hJ (F i) ((hFH i hi).trans hHG)
        (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i))
      have h2 : adcsProb EH EG J
          (fun η ↦ ∃ ξ, adcsTri (ξ ∩ EH) Y (D i) ∧ ξ ⊆ EG ∧ η = ξ ∪ F i) ≤ ct i := by
        refine adcsProb_mono EH EG J hHG hJ fun η _ hη ↦ ?_
        obtain ⟨ξ, hξ, -, rfl⟩ := hη
        have hcap : (ξ ∪ F i) ∩ EH = ξ ∩ EH ∪ F i := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (hFH i hi)]
        rw [hcap]
        exact adcsCT_union (hF i hi) hξ
      have h0 := adcsProb_nonneg EH EG J hHG hJ (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i))
      have h3 : c * adcsProb EH EG J (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i)) ≤ ct i :=
        (mul_le_mul_of_nonneg_right (hcF i hi) h0).trans (h1.trans h2)
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    have hKsum : ∑ ξ ∈ EG.powerset with adcsTri (ξ ∩ EH) Y (D i), pt ξ =
        adcsProb EH EG J (fun ξ ↦ adcsTri (ξ ∩ EH) Y (D i)) :=
      (adcsProb_eq_sum EH EG J hHG hJ _).symm
    rw [hW]
    refine hCS.trans ?_
    rw [hKsum]
    have hsqrt : √(2 * ∑ ξ ∈ EG.powerset, pt ξ * (#(adcsPairs (ξ ∩ EH) Y (D i)) : ℝ)) ≤
        √(2 * s) := Real.sqrt_le_sqrt (by linarith)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK hN0]
  -- the expected number of coarse trifurcations
  have hsumct : ∑ i ∈ X, ct i ≤ #Y := by
    have h1 : ∑ i ∈ X, ct i =
        ∑ ξ ∈ EG.powerset, pt ξ * (#{i ∈ X | adcsCT (ξ ∩ EH) Y (D i) (F i)} : ℝ) :=
      adcs_sum_prob_eq EH EG J hHG hJ X fun i ξ ↦ adcsCT (ξ ∩ EH) Y (D i) (F i)
    rw [h1]
    calc ∑ ξ ∈ EG.powerset, pt ξ * (#{i ∈ X | adcsCT (ξ ∩ EH) Y (D i) (F i)} : ℝ)
        ≤ ∑ ξ ∈ EG.powerset, pt ξ * (#Y : ℝ) :=
          Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast adcs_card_tri_le (ξ ∩ EH) Y X D F hF hdisj hconn) (hpt0 ξ hξ)
      _ = #Y := by rw [← Finset.sum_mul, hpt1, one_mul]
  have hNc : (0 : ℝ) ≤ N * c⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hc.le)
  calc ∑ i ∈ X, ∑ y ∈ D i, adcsProb EH EG J (fun ξ ↦ adcsConnTo (ξ ∩ EH) y Y)
      ≤ ∑ i ∈ X, (N * c⁻¹ * ct i + √(2 * s)) := Finset.sum_le_sum hcore
    _ = N * c⁻¹ * ∑ i ∈ X, ct i + #X * √(2 * s) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ #X * √(2 * s) + N * c⁻¹ * #Y := by
        linarith [mul_le_mul_of_nonneg_left hsumct hNc]

end Ising3D
