module

public import AbcConjecture.Foundations.Places.FixedSets

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations
open Hadamard
namespace TwistBound

structure NearConcave {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure NearMax {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  sharp : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ Ψ' : F → ℝ} {y y' : F}

theorem NearConcave.exists_nearMax (h : NearConcave 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, NearMax 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, near⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem NearMax.dist_le_of_eq (h : NearMax 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sharp := h.sharp z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem NearMax.dist_le (h : NearMax 𝓕 π Λ ε Ψ y) (h' : NearMax 𝓕 π Λ ε Ψ' y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (lip : (Ψ y - Ψ' y) - (Ψ y' - Ψ' y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.sharp y' h'.mem
  have s₂ := h'.sharp y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have quad : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! big
  nlinarith [mul_pos (sub_pos.2 big) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [Hadamard X] [MulAction (GG Name) X] [IsIsometricSMul (GG Name) X]
  (fix : (MulAction.fixedPoints (GG Name) X).Nonempty)
include fix

theorem proj_fixedSet_mem (Z : Var Name) (p : X) : proj (stabilizerFixedSet X Z) p ∈ stabilizerFixedSet X Z :=
  ((exists_proj _ p).choose_spec (cconv_stabilizerFixedSet fix Z)).1

theorem dist_proj_fixedSet_le_add (Z : Var Name) (p q : X) :
    dist p (proj (stabilizerFixedSet X Z) p) ≤ dist p q + dist q (proj (stabilizerFixedSet X Z) q) := by
  have near := ((exists_proj _ p).choose_spec (cconv_stabilizerFixedSet fix Z)).2 _ (proj_fixedSet_mem fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) near

theorem dist_proj_fixedSet_inf_sq_le_sum {β : Type} (J : β → Finset Name) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (stabilizerFixedSet X (fine (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (stabilizerFixedSet X (fine (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (dist_proj_stabilizerFixedSet_inter_sq_le fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem inf'_biUnion_erase {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset Name}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem exists_nearMax_near_fixed {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset Name}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : GG Name, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (π_smul : ∀ (g : GG Name) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (conc : ∀ s, NearConcave 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ stab (fine (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (lip : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (GG Name) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (conc s).exists_nearMax ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (stabilizerFixedSet X (fine (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    dist_proj_stabilizerFixedSet_le fix _ _ _ fun g hg => by
      rw [← π_smul, dist_comm]
      exact (hy s).dist_le_of_eq hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (stabilizerFixedSet X (fine ∅)) (π (y .univ)),
    stabilizerFixedSet_empty (X := X) ▸ proj_fixedSet_mem fix _ _, ?_⟩
  rw [← inf'_biUnion_erase hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (dist_proj_fixedSet_inf_sq_le_sum fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have near := (hy .univ).dist_le (hy (Finset.univ.erase i)) hΛ hε.le ha (lip i _ (hy _).mem _ (hy _).mem)
  linarith [dist_proj_fixedSet_le_add fix (fine ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end TwistBound
end AbcFoundations
