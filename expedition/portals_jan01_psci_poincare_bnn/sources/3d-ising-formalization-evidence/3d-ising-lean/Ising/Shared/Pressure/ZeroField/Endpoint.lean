import Ising.Shared.Pressure.ZeroField.Definitions
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv
import Ising.Shared.Criticality.PlusStates.Main
import Ising.Shared.HighField.Scalar.Main
import Ising.Shared.HighField.LatticeGas.MayerValuesMain
import Ising.Shared.Criticality.BubbleDivergence.Symmetry

/-!
# Zero-field reductions, stage Z1: the endpoint statements on free boxes (ZF-ENDPOINT-v3)

* `zeroField_balanced_bounds` (E1), `zeroField_balanced_log_bounds` (E3),
  `zeroField_balanced_tendsto` (E2): the zero-magnetisation pressure is the pressure. The proof
  goes through the abstract form `zeroField_balanced_abstract` (a region and a disjoint translate
  of it): Cauchy–Schwarz over the sector sums `zeroField_magSector`, which are invariant under the
  global spin flip (`zeroField_magSector_flip`) and under translations
  (`zeroField_magSector_image_add`), and the pointwise gluing bound
  `zeroField_boltzmann_union_bounds`.
* `zeroField_U_bounds_mono`, `zeroField_thermal_integral` (E4), `zeroField_deriv_eq_U`,
  `zeroField_box_deriv_tendsto`, `zeroField_U_eq_three_twoPoint`: the thermal integral
  `ψ(K) = log 2 + ∫₀ᴷ U` and the identification `U = ψ'` at differentiability points
  (`zeroField_isoPressure_sub_bounds`: `(b - a) U(a) ≤ ψ(b) - ψ(a) ≤ (b - a) U(b)`).
* `zeroField_endpoint_density` (E7): the endpoint density `ρ(1⁻) = (1 - M₊)/2`, from the
  convexity of the pressure in the field (`zeroField_pressure_convexOn`, by Hölder's inequality
  `zeroField_log_sum_exp_le`) and the field derivative `zeroField_pressure_hasDerivAt_field`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### The balanced sector -/

/-- The sector sum `A_k`: the partial partition function of the region `A` over the
configurations with exactly `k` minus spins. -/
def zeroField_magSector (A : Finset Site) (K : ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ A.powerset.filter (fun S ↦ S.card = k), boltzmann A (fun _ ↦ K) 0 S

/-- The sector sums are nonnegative. -/
theorem zeroField_magSector_nonneg (A : Finset Site) (K : ℝ) (k : ℕ) :
    0 ≤ zeroField_magSector A K k :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- The sector sums add up to the partition function. -/
theorem zeroField_magSector_sum (A : Finset Site) (K : ℝ) :
    ∑ k ∈ Finset.range (A.card + 1), zeroField_magSector A K k = partitionFn A (fun _ ↦ K) 0 := by
  unfold zeroField_magSector partitionFn
  exact Finset.sum_fiberwise_of_maps_to (fun S hS ↦ Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hS)))) _

/-- Global spin flip: at zero field the Boltzmann weight of the complementary configuration is
the same. -/
theorem zeroField_boltzmann_sdiff (A : Finset Site) (K : ℝ) (T : Finset Site) :
    boltzmann A (fun _ ↦ K) 0 (A \ T) = boltzmann A (fun _ ↦ K) 0 T := by
  have hs : ∀ x ∈ A, spin (A \ T) x = -spin T x := by
    intro x hx
    by_cases hT : x ∈ T <;> simp [spin, hx, hT]
  simp only [boltzmann, zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [mem_bonds_iff] at hb
  rw [hs _ hb.1, hs _ hb.2]
  ring

/-- Global spin flip exchanges the sectors `k` and `|A| - k`. -/
theorem zeroField_magSector_flip (A : Finset Site) (K : ℝ) {k : ℕ} (hk : k ≤ A.card) :
    zeroField_magSector A K (A.card - k) = zeroField_magSector A K k := by
  unfold zeroField_magSector
  refine Finset.sum_nbij' (fun T ↦ A \ T) (fun T ↦ A \ T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hT.1, hT.2]
    omega
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hT.1, hT.2]
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact Finset.sdiff_sdiff_eq_self hT.1
  · intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact Finset.sdiff_sdiff_eq_self hT.1
  · intro T _
    exact (zeroField_boltzmann_sdiff A K T).symm

/-- The sector sums are invariant under translations of the region. -/
theorem zeroField_magSector_image_add (A : Finset Site) (K : ℝ) (a : Site) (k : ℕ) :
    zeroField_magSector (A.image (· + a)) K k = zeroField_magSector A K k := by
  unfold zeroField_magSector
  rw [Finset.sum_filter, Finset.sum_filter, sum_powerset_image_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.card_image_of_injective _ (add_left_injective a), boltzmann_image_add]

/-- Configurations of a disjoint union are pairs of configurations of the two parts. -/
theorem zeroField_sum_powerset_union {A B : Finset Site} (hAB : Disjoint A B)
    (F : Finset Site → ℝ) :
    ∑ S ∈ (A ∪ B).powerset, F S = ∑ p ∈ A.powerset ×ˢ B.powerset, F (p.1 ∪ p.2) := by
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ A, S ∩ B)) ?_ ?_ ?_ ?_
    fun _ _ ↦ rfl
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    exact Finset.mem_powerset.2 (Finset.union_subset_union (Finset.mem_powerset.1 h1)
      (Finset.mem_powerset.1 h2))
  · intro S _
    exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
      Finset.mem_powerset.2 Finset.inter_subset_right⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2
    refine Prod.ext (Finset.ext fun x ↦ ?_) (Finset.ext fun x ↦ ?_) <;>
      simp only [Finset.mem_inter, Finset.mem_union] <;>
      constructor
    · rintro ⟨hx | hx, hxA⟩
      exacts [hx, absurd (h2 hx) (Finset.disjoint_left.1 hAB hxA)]
    · exact fun hx ↦ ⟨Or.inl hx, h1 hx⟩
    · rintro ⟨hx | hx, hxB⟩
      exacts [absurd hxB (Finset.disjoint_left.1 hAB (h1 hx)), hx]
    · exact fun hx ↦ ⟨Or.inr hx, h2 hx⟩
  · intro S hS
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 (Finset.mem_powerset.1 hS)]

/-- Gluing two disjoint regions: the Boltzmann weight of a pair of configurations changes by a
factor between `e^{-Kc}` and `e^{Kc}`, `c` the number of bonds joining the regions. -/
theorem zeroField_boltzmann_union_bounds {A B : Finset Site} (hAB : Disjoint A B) {K : ℝ}
    (hK : 0 ≤ K) {S₁ S₂ : Finset Site} (h₁ : S₁ ⊆ A) (h₂ : S₂ ⊆ B) :
    Real.exp (-(K * ((bonds (A ∪ B) \ (bonds A ∪ bonds B)).card : ℝ))) *
        (boltzmann A (fun _ ↦ K) 0 S₁ * boltzmann B (fun _ ↦ K) 0 S₂) ≤
      boltzmann (A ∪ B) (fun _ ↦ K) 0 (S₁ ∪ S₂) ∧
    boltzmann (A ∪ B) (fun _ ↦ K) 0 (S₁ ∪ S₂) ≤
      Real.exp (K * ((bonds (A ∪ B) \ (bonds A ∪ bonds B)).card : ℝ)) *
        (boltzmann A (fun _ ↦ K) 0 S₁ * boltzmann B (fun _ ↦ K) 0 S₂) := by
  set E : Finset Site → Finset Site → ℝ := fun Λ S ↦
    ∑ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) +
      0 * ∑ x ∈ Λ, spin S x with hE
  have hsub : bonds A ∪ bonds B ⊆ bonds (A ∪ B) := by
    intro b hb
    simp only [Finset.mem_union, mem_bonds_iff] at hb ⊢
    tauto
  have hdisj : Disjoint (bonds A) (bonds B) :=
    Finset.disjoint_left.2 fun _ hA hB ↦
      Finset.disjoint_left.1 hAB (mem_bonds_iff.1 hA).1 (mem_bonds_iff.1 hB).1
  have sA : ∀ x ∈ A, spin (S₁ ∪ S₂) x = spin S₁ x := by
    intro x hx
    have : x ∉ S₂ := fun hx' ↦ Finset.disjoint_left.1 hAB hx (h₂ hx')
    simp [spin, this]
  have sB : ∀ x ∈ B, spin (S₁ ∪ S₂) x = spin S₂ x := by
    intro x hx
    have : x ∉ S₁ := fun hx' ↦ Finset.disjoint_left.1 hAB (h₁ hx') hx
    simp [spin, this]
  have key : E (A ∪ B) (S₁ ∪ S₂) - (E A S₁ + E B S₂) =
      ∑ b ∈ bonds (A ∪ B) \ (bonds A ∪ bonds B),
        K * spin (S₁ ∪ S₂) b.1 * spin (S₁ ∪ S₂) (b.1 + unitVec b.2) := by
    simp only [hE]
    rw [← Finset.sum_sdiff hsub, Finset.sum_union hdisj]
    have bA : ∑ b ∈ bonds A,
          K * spin (S₁ ∪ S₂) b.1 * spin (S₁ ∪ S₂) (b.1 + unitVec b.2) =
        ∑ b ∈ bonds A, K * spin S₁ b.1 * spin S₁ (b.1 + unitVec b.2) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [sA _ (mem_bonds_iff.1 hb).1, sA _ (mem_bonds_iff.1 hb).2]
    have bB : ∑ b ∈ bonds B,
          K * spin (S₁ ∪ S₂) b.1 * spin (S₁ ∪ S₂) (b.1 + unitVec b.2) =
        ∑ b ∈ bonds B, K * spin S₂ b.1 * spin S₂ (b.1 + unitVec b.2) :=
      Finset.sum_congr rfl fun b hb ↦ by
        rw [sB _ (mem_bonds_iff.1 hb).1, sB _ (mem_bonds_iff.1 hb).2]
    rw [bA, bB]
    ring
  have hspin : ∀ x, |spin (S₁ ∪ S₂) x| = 1 := fun x ↦ by
    unfold spin
    split_ifs <;> simp
  have hbound : |E (A ∪ B) (S₁ ∪ S₂) - (E A S₁ + E B S₂)| ≤
      K * ((bonds (A ∪ B) \ (bonds A ∪ bonds B)).card : ℝ) := by
    rw [key]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [abs_mul, abs_mul, hspin, hspin, mul_one, mul_one, abs_of_nonneg hK]
  have hb := abs_le.1 hbound
  have e1 : boltzmann (A ∪ B) (fun _ ↦ K) 0 (S₁ ∪ S₂) = Real.exp (E (A ∪ B) (S₁ ∪ S₂)) := rfl
  have e2 : boltzmann A (fun _ ↦ K) 0 S₁ = Real.exp (E A S₁) := rfl
  have e3 : boltzmann B (fun _ ↦ K) 0 S₂ = Real.exp (E B S₂) := rfl
  rw [e1, e2, e3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Real.exp_le_exp]
  constructor <;> linarith [hb.1, hb.2]

/-- **Balanced sector, abstract form.** Let `A` be a finite region with `n` sites, `B` a
translate of `A` disjoint from it, and `c` the number of bonds joining them. For `K ≥ 0` the
partition function of `A ∪ B` restricted to exactly `n` minus spins lies between
`e^{-Kc} Z_A² / (n + 1)` and `e^{Kc} Z_A²`. -/
theorem zeroField_balanced_abstract (A : Finset Site) (a : Site)
    (hAB : Disjoint A (A.image (· + a))) {K : ℝ} (hK : 0 ≤ K) :
    Real.exp (-(K * ((bonds (A ∪ A.image (· + a)) \
          (bonds A ∪ bonds (A.image (· + a)))).card : ℝ))) / ((A.card : ℝ) + 1) *
        partitionFn A (fun _ ↦ K) 0 ^ 2 ≤
      ∑ S ∈ (A ∪ A.image (· + a)).powerset.filter (fun S ↦ S.card = A.card),
        boltzmann (A ∪ A.image (· + a)) (fun _ ↦ K) 0 S ∧
    ∑ S ∈ (A ∪ A.image (· + a)).powerset.filter (fun S ↦ S.card = A.card),
        boltzmann (A ∪ A.image (· + a)) (fun _ ↦ K) 0 S ≤
      Real.exp (K * ((bonds (A ∪ A.image (· + a)) \
          (bonds A ∪ bonds (A.image (· + a)))).card : ℝ)) *
        partitionFn A (fun _ ↦ K) 0 ^ 2 := by
  set B := A.image (· + a) with hB
  set n := A.card with hn
  set c : ℝ := ((bonds (A ∪ B) \ (bonds A ∪ bonds B)).card : ℝ) with hc
  set wA : Finset Site → ℝ := boltzmann A (fun _ ↦ K) 0 with hwA
  set wB : Finset Site → ℝ := boltzmann B (fun _ ↦ K) 0 with hwB
  set G : Finset Site × Finset Site → ℝ := fun p ↦
    if p.1.card + p.2.card = n then wA p.1 * wB p.2 else 0 with hG
  have hwApos : ∀ S, 0 < wA S := fun S ↦ Real.exp_pos _
  have hwBpos : ∀ S, 0 < wB S := fun S ↦ Real.exp_pos _
  have hGnn : ∀ p, 0 ≤ G p := fun p ↦ by
    simp only [hG]
    split_ifs
    · exact (mul_pos (hwApos _) (hwBpos _)).le
    · exact le_rfl
  -- the constrained sum as a sum over pairs
  have hZ0 : ∑ S ∈ (A ∪ B).powerset.filter (fun S ↦ S.card = n),
        boltzmann (A ∪ B) (fun _ ↦ K) 0 S =
      ∑ p ∈ A.powerset ×ˢ B.powerset, if p.1.card + p.2.card = n then
        boltzmann (A ∪ B) (fun _ ↦ K) 0 (p.1 ∪ p.2) else 0 := by
    rw [Finset.sum_filter, zeroField_sum_powerset_union hAB]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left h1
      (Finset.disjoint_of_subset_right h2 hAB))]
  have hlow : Real.exp (-(K * c)) * ∑ p ∈ A.powerset ×ˢ B.powerset, G p ≤
      ∑ S ∈ (A ∪ B).powerset.filter (fun S ↦ S.card = n),
        boltzmann (A ∪ B) (fun _ ↦ K) 0 S := by
    rw [hZ0, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2
    simp only [hG]
    split_ifs
    · exact (zeroField_boltzmann_union_bounds hAB hK h1 h2).1
    · simp
  have hupp : ∑ S ∈ (A ∪ B).powerset.filter (fun S ↦ S.card = n),
        boltzmann (A ∪ B) (fun _ ↦ K) 0 S ≤
      Real.exp (K * c) * ∑ p ∈ A.powerset ×ˢ B.powerset, G p := by
    rw [hZ0, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_powerset] at h1 h2
    simp only [hG]
    split_ifs
    · exact (zeroField_boltzmann_union_bounds hAB hK h1 h2).2
    · simp
  -- the sector sums
  set s : ℕ → ℝ := zeroField_magSector A K with hs
  have hsB : ∀ k, ∑ S ∈ B.powerset.filter (fun S ↦ S.card = k), wB S = s k := fun k ↦
    zeroField_magSector_image_add A K a k
  have hZA : ∑ k ∈ Finset.range (n + 1), s k = partitionFn A (fun _ ↦ K) 0 :=
    zeroField_magSector_sum A K
  have hZB : ∑ S ∈ B.powerset, wB S = partitionFn A (fun _ ↦ K) 0 := by
    rw [← hZA, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (s := B.powerset)
      (t := Finset.range (n + 1)) (fun S hS ↦ Finset.mem_range.2 (Nat.lt_succ_of_le ?_))]
    · exact Finset.sum_congr rfl fun k _ ↦ hsB k
    · refine (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans ?_
      rw [hB, Finset.card_image_of_injective _ (add_left_injective a)]
  have hGsum : ∑ p ∈ A.powerset ×ˢ B.powerset, G p = ∑ k ∈ Finset.range (n + 1), s k ^ 2 := by
    rw [Finset.sum_product]
    have h1 : ∀ S₁ ∈ A.powerset, ∑ S₂ ∈ B.powerset, G (S₁, S₂) = wA S₁ * s S₁.card := by
      intro S₁ hS₁
      have hle : S₁.card ≤ n := Finset.card_le_card (Finset.mem_powerset.1 hS₁)
      have hflip : s S₁.card = s (n - S₁.card) := by
        rw [hs]
        exact (zeroField_magSector_flip A K hle).symm
      simp only [hG]
      rw [hflip, ← hsB, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
      have : S₁.card + S₂.card = n ↔ S₂.card = n - S₁.card := by omega
      simp only [this]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (s := A.powerset) (t := Finset.range (n + 1)) (fun S hS ↦ Finset.mem_range.2
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hS))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, hs]
    unfold zeroField_magSector
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_filter.1 hS).2]
  have hZpos := partitionFn_pos A (fun _ ↦ K) 0
  constructor
  · -- Cauchy–Schwarz over the `n + 1` sectors
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := s)
    rw [hZA, Finset.card_range, ← hGsum] at hcs
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine le_trans ?_ hlow
    rw [div_mul_eq_mul_div, div_le_iff₀ hn1, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    push_cast at hcs
    linarith
  · refine hupp.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    calc ∑ p ∈ A.powerset ×ˢ B.powerset, G p
        ≤ ∑ p ∈ A.powerset ×ˢ B.powerset, wA p.1 * wB p.2 :=
          Finset.sum_le_sum fun p _ ↦ by
            simp only [hG]
            split_ifs
            · exact le_rfl
            · exact (mul_pos (hwApos _) (hwBpos _)).le
      _ = partitionFn A (fun _ ↦ K) 0 ^ 2 := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum, hZB, sq]
          rfl

/-- Membership in the free cube `[0, L)³`. -/
theorem zeroField_mem_cube {L : ℕ} {x : Site} :
    x ∈ zeroField_cube L ↔ ∀ i, 0 ≤ x i ∧ x i < L := by
  simp [zeroField_cube, box, Fintype.mem_piFinset]

/-- Membership in the double cube `[0, 2L) × [0, L)²`. -/
theorem zeroField_mem_double {L : ℕ} {x : Site} :
    x ∈ zeroField_double L ↔
      (0 ≤ x 0 ∧ x 0 < 2 * L) ∧ (0 ≤ x 1 ∧ x 1 < L) ∧ (0 ≤ x 2 ∧ x 2 < L) := by
  simp [zeroField_double, box, Fintype.mem_piFinset, Fin.forall_fin_succ]

/-- Membership in the translate `[L, 2L) × [0, L)²` of the free cube. -/
theorem zeroField_mem_cube_shift {L : ℕ} {x : Site} :
    x ∈ (zeroField_cube L).image (· + Pi.single 0 (L : ℤ)) ↔
      ((L : ℤ) ≤ x 0 ∧ x 0 < 2 * L) ∧ (0 ≤ x 1 ∧ x 1 < L) ∧ (0 ≤ x 2 ∧ x 2 < L) := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [zeroField_mem_cube] at hy
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    have e0 : (y + Pi.single 0 (L : ℤ) : Site) 0 = y 0 + L := by simp
    have e1 : (y + Pi.single 0 (L : ℤ) : Site) 1 = y 1 := by simp
    have e2 : (y + Pi.single 0 (L : ℤ) : Site) 2 = y 2 := by simp
    rw [e0, e1, e2]
    exact ⟨⟨by omega, by omega⟩, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x - Pi.single 0 (L : ℤ), ?_, sub_add_cancel _ _⟩
    rw [zeroField_mem_cube]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simpa using h1
    · simpa using h2

/-- The double cube is the union of the cube and its translate by `L e₀`. -/
theorem zeroField_double_eq_union (L : ℕ) :
    zeroField_double L =
      zeroField_cube L ∪ (zeroField_cube L).image (· + Pi.single 0 (L : ℤ)) := by
  ext x
  rw [Finset.mem_union, zeroField_mem_double, zeroField_mem_cube_shift, zeroField_mem_cube,
    Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  constructor
  · rintro ⟨⟨h0, h0'⟩, h1, h2⟩
    by_cases h : x 0 < L
    · exact Or.inl ⟨⟨h0, h⟩, h1, h2⟩
    · exact Or.inr ⟨⟨by omega, h0'⟩, h1, h2⟩
  · rintro (⟨⟨h0, h0'⟩, h1, h2⟩ | ⟨⟨h0, h0'⟩, h1, h2⟩)
    · exact ⟨⟨h0, by omega⟩, h1, h2⟩
    · exact ⟨⟨by omega, h0'⟩, h1, h2⟩

/-- The cube and its translate by `L e₀` are disjoint. -/
theorem zeroField_cube_disjoint_shift (L : ℕ) :
    Disjoint (zeroField_cube L) ((zeroField_cube L).image (· + Pi.single 0 (L : ℤ))) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [zeroField_mem_cube] at hx
  rw [zeroField_mem_cube_shift] at hx'
  have := (hx 0).2
  have := hx'.1.1
  omega

/-- At most `L²` bonds join the cube to its translate by `L e₀`. -/
theorem zeroField_cut_card_le (L : ℕ) :
    (bonds (zeroField_cube L ∪ (zeroField_cube L).image (· + Pi.single 0 (L : ℤ))) \
      (bonds (zeroField_cube L) ∪
        bonds ((zeroField_cube L).image (· + Pi.single 0 (L : ℤ))))).card ≤ L ^ 2 := by
  set A := zeroField_cube L
  set B := (zeroField_cube L).image (· + Pi.single 0 (L : ℤ))
  have hcut : ∀ b ∈ bonds (A ∪ B) \ (bonds A ∪ bonds B),
      b.2 = 0 ∧ b.1 0 = (L : ℤ) - 1 ∧ (0 ≤ b.1 1 ∧ b.1 1 < L) ∧ (0 ≤ b.1 2 ∧ b.1 2 < L) := by
    rintro ⟨x, d⟩ hb
    simp only [Finset.mem_sdiff, Finset.mem_union, mem_bonds_iff] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have hxd0 : (x + unitVec d) 0 = x 0 + (if d = 0 then 1 else 0) := by
      by_cases hd : d = 0
      · subst hd
        simp [unitVec]
      · simp [unitVec, hd, Ne.symm hd]
    have key : (x ∈ A ∧ x + unitVec d ∈ B) ∨ (x ∈ B ∧ x + unitVec d ∈ A) := by tauto
    rcases key with ⟨hA, hB⟩ | ⟨hB, hA⟩
    · rw [zeroField_mem_cube] at hA
      rw [zeroField_mem_cube_shift] at hB
      have hA0 := hA 0
      have hB0 := hB.1.1
      rw [hxd0] at hB0
      by_cases hd : d = 0
      · simp only [hd, ↓reduceIte] at hB0
        refine ⟨hd, ?_, hA 1, hA 2⟩
        show x 0 = (L : ℤ) - 1
        omega
      · simp only [hd, ↓reduceIte, add_zero] at hB0
        omega
    · rw [zeroField_mem_cube] at hA
      rw [zeroField_mem_cube_shift] at hB
      have hA0 := hA 0
      have hB0 := hB.1.1
      rw [hxd0] at hA0
      split_ifs at hA0 <;> omega
  calc _ ≤ (Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L).card := by
        refine Finset.card_le_card_of_injOn (fun b ↦ (b.1 1, b.1 2)) ?_ ?_
        · intro b hb
          obtain ⟨-, -, h1, h2⟩ := hcut b hb
          simp only [Finset.coe_product, Finset.coe_Ico, Set.mem_prod, Set.mem_Ico]
          exact ⟨h1, h2⟩
        · intro b hb b' hb' hbb
          obtain ⟨hd, h0, -, -⟩ := hcut b hb
          obtain ⟨hd', h0', -, -⟩ := hcut b' hb'
          simp only [Prod.mk.injEq] at hbb
          refine Prod.ext (funext fun i ↦ ?_) (hd.trans hd'.symm)
          fin_cases i
          · exact h0.trans h0'.symm
          · exact hbb.1
          · exact hbb.2
    _ = L ^ 2 := by simp [sq]

/-- The free cube `[0, L)³` has `L³` sites. -/
theorem zeroField_card_cube (L : ℕ) : (zeroField_cube L).card = L ^ 3 := by
  rw [zeroField_cube, card_box]
  ring

/-- **(E1)** `e^{-KL²}/(L³+1) · Z_L² ≤ Z⁰_{R_L} ≤ e^{KL²} Z_L²`, every `L ≥ 1`, `K ≥ 0`. -/
theorem zeroField_balanced_bounds (L : ℕ) (hL : 1 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    Real.exp (-K * L ^ 2) / ((L : ℝ) ^ 3 + 1) * partitionFn (zeroField_cube L) (fun _ ↦ K) 0 ^ 2 ≤
        zeroField_balancedZ L K ∧
      zeroField_balancedZ L K ≤
        Real.exp (K * L ^ 2) * partitionFn (zeroField_cube L) (fun _ ↦ K) 0 ^ 2 := by
  have h := zeroField_balanced_abstract (zeroField_cube L) (Pi.single 0 (L : ℤ))
    (zeroField_cube_disjoint_shift L) hK
  rw [← zeroField_double_eq_union, zeroField_card_cube] at h
  have hc : (((bonds (zeroField_double L) \ (bonds (zeroField_cube L) ∪
      bonds ((zeroField_cube L).image (· + Pi.single 0 (L : ℤ))))).card : ℕ) : ℝ) ≤
        (L : ℝ) ^ 2 := by
    have := zeroField_cut_card_le L
    rw [← zeroField_double_eq_union] at this
    exact_mod_cast this
  have hZ2 : 0 ≤ partitionFn (zeroField_cube L) (fun _ ↦ K) 0 ^ 2 := sq_nonneg _
  have hn1 : (0 : ℝ) < (L : ℝ) ^ 3 + 1 := by positivity
  unfold zeroField_balancedZ
  constructor
  · refine le_trans ?_ h.1
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ hZ2
    refine div_le_div_of_nonneg_right ?_ hn1.le
    rw [Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hc hK]
  · refine h.2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hZ2
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hc hK

/-- **(E3)** the explicit comparison of normalised logarithms. -/
theorem zeroField_balanced_log_bounds (L : ℕ) (hL : 1 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    -(K / (2 * L)) - Real.log ((L : ℝ) ^ 3 + 1) / (2 * (L : ℝ) ^ 3) ≤
        Real.log (zeroField_balancedZ L K) / (2 * (L : ℝ) ^ 3) -
          Real.log (partitionFn (zeroField_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 ∧
      Real.log (zeroField_balancedZ L K) / (2 * (L : ℝ) ^ 3) -
          Real.log (partitionFn (zeroField_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 ≤ K / (2 * L) := by
  obtain ⟨h1, h2⟩ := zeroField_balanced_bounds L hL hK
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hn1 : (0 : ℝ) < (L : ℝ) ^ 3 + 1 := by positivity
  have hZ := partitionFn_pos (zeroField_cube L) (fun _ ↦ K) 0
  set Z := partitionFn (zeroField_cube L) (fun _ ↦ K) 0 with hZdef
  have hlow_pos : 0 < Real.exp (-K * L ^ 2) / ((L : ℝ) ^ 3 + 1) * Z ^ 2 := by positivity
  have hZ0 : 0 < zeroField_balancedZ L K := hlow_pos.trans_le h1
  have l1 := Real.log_le_log hlow_pos h1
  have l2 := Real.log_le_log hZ0 h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos _).ne' hn1.ne',
    Real.log_exp, Real.log_pow] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at l2
  have e1 : Real.log (zeroField_balancedZ L K) / (2 * (L : ℝ) ^ 3) - Real.log Z / (L : ℝ) ^ 3 =
      (Real.log (zeroField_balancedZ L K) - 2 * Real.log Z) / (2 * (L : ℝ) ^ 3) := by
    field_simp
  have e2 : K / (2 * (L : ℝ)) = K * (L : ℝ) ^ 2 / (2 * (L : ℝ) ^ 3) := by
    field_simp
  rw [e1, e2]
  constructor
  · rw [← neg_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at l1
    linarith
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast at l2
    linarith

/-- **(E2)** the zero-magnetisation pressure is the pressure. -/
theorem zeroField_balanced_tendsto {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ ↦ Real.log (zeroField_balancedZ L K) / (2 * (L : ℝ) ^ 3)) atTop
      (𝓝 (isoPressure K)) := by
  have hdiag : Tendsto (fun L : ℕ ↦ (fun _ : Fin 3 ↦ L)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨Finset.univ.sup M, fun L hL i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans hL⟩
  have hp : Tendsto (fun L : ℕ ↦
      Real.log (partitionFn (zeroField_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
    refine ((tendsto_pressure (fun _ ↦ K) 0).comp hdiag).congr fun L ↦ ?_
    simp only [Function.comp_apply, zeroField_cube]
    push_cast
    ring_nf
  have hK2 : Tendsto (fun L : ℕ ↦ K / (2 * (L : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (K / 2))
    refine this.congr fun L ↦ ?_
    rw [div_div]
  have hlog : Tendsto (fun L : ℕ ↦ Real.log ((L : ℝ) ^ 3 + 1) / (2 * (L : ℝ) ^ 3)) atTop
      (𝓝 0) := by
    have hx : Tendsto (fun L : ℕ ↦ (L : ℝ) ^ 3 + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 2 (-2) 1 two_ne_zero).comp hx
    refine h.congr fun L ↦ ?_
    simp only [Function.comp_apply, pow_one]
    congr 1
    ring
  have hlow : Tendsto (fun L : ℕ ↦ -(K / (2 * (L : ℝ))) -
      Real.log ((L : ℝ) ^ 3 + 1) / (2 * (L : ℝ) ^ 3) +
      Real.log (partitionFn (zeroField_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
    simpa using (hK2.neg.sub hlog).add hp
  have hupp : Tendsto (fun L : ℕ ↦ K / (2 * (L : ℝ)) +
      Real.log (partitionFn (zeroField_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3) atTop
      (𝓝 (isoPressure K)) := by
    simpa using hK2.add hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL
    linarith [(zeroField_balanced_log_bounds L hL hK).1]
  · filter_upwards [eventually_ge_atTop 1] with L hL
    linarith [(zeroField_balanced_log_bounds L hL hK).2]

/-! ### The thermal integral -/

/-- The infinite-volume nearest-neighbour correlation is at most `1`. -/
theorem zeroField_gibbsInf_pair_le_one {β : ℝ} (hβ : 0 ≤ β) (d : Fin 3) :
    gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) ≤ 1 :=
  le_of_tendsto (tendsto_gibbs_cube β hβ _) <| Eventually.of_forall fun _ ↦
    (le_abs_self _).trans (abs_gibbs_prod_spin_le_one _ _ _)

/-- `0 ≤ U ≤ 3` and `U` is nondecreasing on `[0, ∞)` (GKS). -/
theorem zeroField_U_bounds_mono :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ zeroField_U s ∧ zeroField_U s ≤ 3) ∧
      MonotoneOn zeroField_U (Set.Ici 0) := by
  refine ⟨fun s hs ↦ ?_, fun a ha b _ hab ↦ ?_⟩
  · rw [zeroField_U, gibbsInf_energyAt_zero_eq_sum hs]
    refine ⟨Finset.sum_nonneg fun d _ ↦ gibbsInf_pair_nonneg hs d, ?_⟩
    calc _ ≤ ∑ _d : Fin 3, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ ↦ zeroField_gibbsInf_pair_le_one hs d
      _ = 3 := by simp
  · have ha' : (0 : ℝ) ≤ a := ha
    rw [zeroField_U, zeroField_U, gibbsInf_energyAt_zero_eq_sum ha',
      gibbsInf_energyAt_zero_eq_sum (ha'.trans hab)]
    exact Finset.sum_le_sum fun d _ ↦ gibbsInf_prod_spin_mono_beta _ ha' hab

/-- **(E4)** `ψ(K) = log 2 + ∫_0^K U(s) ds` for every `K ≥ 0` (corollary of the library's
`isoPressure_sub_eq_integral` and `isoPressure_zero`). -/
theorem zeroField_thermal_integral {K : ℝ} (hK : 0 ≤ K) :
    isoPressure K = Real.log 2 + ∫ s in (0 : ℝ)..K, zeroField_U s := by
  have h := isoPressure_sub_eq_integral le_rfl hK
  rw [isoPressure_zero] at h
  unfold zeroField_U
  linarith

/-- The increment of the pressure between nonnegative couplings is the integral of `U`. -/
theorem zeroField_isoPressure_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    isoPressure b - isoPressure a = ∫ s in a..b, zeroField_U s :=
  isoPressure_sub_eq_integral ha hb

/-- `U` is interval integrable between nonnegative couplings. -/
theorem zeroField_U_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable zeroField_U volume a b :=
  (zeroField_U_bounds_mono.2.mono fun x (hx : x ∈ Set.uIcc a b) ↦
    Set.mem_Ici.2 ((le_min ha hb).trans hx.1)).intervalIntegrable

/-- For `0 ≤ a ≤ b`: `(b - a) U(a) ≤ ψ(b) - ψ(a) ≤ (b - a) U(b)`. -/
theorem zeroField_isoPressure_sub_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * zeroField_U a ≤ isoPressure b - isoPressure a ∧
      isoPressure b - isoPressure a ≤ (b - a) * zeroField_U b := by
  have hb : 0 ≤ b := ha.trans hab
  have hint := zeroField_U_intervalIntegrable ha hb
  rw [zeroField_isoPressure_sub ha hb]
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint
      (fun x hx ↦ zeroField_U_bounds_mono.2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hx.1))
        hx.1)
    simpa using h
  · have h := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const
      (fun x hx ↦ zeroField_U_bounds_mono.2 (Set.mem_Ici.2 (ha.trans hx.1)) (Set.mem_Ici.2 hb)
        hx.2)
    simpa using h

/-- **(E4, derivative form)** At every `K > 0` where `ψ` is differentiable, `ψ'(K) = U(K)`; and
`ψ` is differentiable at almost every `K > 0`. -/
theorem zeroField_deriv_eq_U :
    (∀ K : ℝ, 0 < K → DifferentiableAt ℝ isoPressure K → deriv isoPressure K = zeroField_U K) ∧
      ∀ᵐ K ∂volume, 0 < K → HasDerivAt isoPressure (zeroField_U K) K := by
  constructor
  · intro K hK hd
    have hs := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
    refine le_antisymm ?_ ?_
    · -- slopes from the left are at most `U K`
      have hl : Tendsto (slope isoPressure K) (𝓝[<] K) (𝓝 (deriv isoPressure K)) :=
        hs.mono_left (nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy)
      refine le_of_tendsto hl ?_
      filter_upwards [Ioo_mem_nhdsLT hK] with y hy
      have h := (zeroField_isoPressure_sub_bounds hy.1.le hy.2.le).2
      rw [slope_def_field, div_le_iff_of_neg (by linarith [hy.2])]
      linarith
    · -- slopes from the right are at least `U K`
      have hr : Tendsto (slope isoPressure K) (𝓝[>] K) (𝓝 (deriv isoPressure K)) :=
        hs.mono_left (nhdsWithin_mono _ fun y hy ↦ ne_of_gt hy)
      refine ge_of_tendsto hr ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : K < y := hy
      have h := (zeroField_isoPressure_sub_bounds hK.le hy'.le).1
      rw [slope_def_field, le_div_iff₀ (by linarith)]
      linarith
  · set V : ℝ → ℝ := fun s ↦ zeroField_U (max s 0) with hV
    have hVmono : Monotone V := fun a b hab ↦
      zeroField_U_bounds_mono.2 (Set.mem_Ici.2 (le_max_right _ _))
        (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max_right 0 hab)
    have hcount := hVmono.countable_not_continuousAt
    have hae : ∀ᵐ K ∂volume, ContinuousAt V K := by
      rw [ae_iff]
      exact hcount.measure_zero volume
    filter_upwards [hae] with K hcont hK
    have hK2 : (0 : ℝ) ≤ K / 2 := by positivity
    have hVK : V K = zeroField_U K := by simp [hV, max_eq_left hK.le]
    have hd := intervalIntegral.integral_hasDerivAt_right
      (hVmono.intervalIntegrable (μ := volume) (a := K / 2) (b := K))
      hVmono.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont
    rw [hVK] at hd
    refine (hd.const_add (isoPressure (K / 2))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hK] with b hb
    have hb' : (0 : ℝ) < b := hb
    have hsub := zeroField_isoPressure_sub hK2 hb'.le
    have hcongr : ∫ s in (K / 2)..b, V s = ∫ s in (K / 2)..b, zeroField_U s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs0 : 0 ≤ s := (le_min hK2 hb'.le).trans hs.1
      simp [hV, max_eq_left hs0]
    rw [hcongr, ← hsub]
    ring

/-- **(E4, finite volume)** At every differentiability point the box energy densities converge to
`ψ'(K)`; the library's `tendsto_sum_bonds_gibbs_box_div` gives convergence to `U(K)` at every
`K ≥ 0`. -/
theorem zeroField_box_deriv_tendsto {K : ℝ} (hK : 0 < K) (hd : DifferentiableAt ℝ isoPressure K) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        (∑ b ∈ bonds (box L), gibbs (box L) (fun _ ↦ K) 0 (bondSpin b)) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 (deriv isoPressure K)) := by
  rw [zeroField_deriv_eq_U.1 K hK hd]
  exact tendsto_sum_bonds_gibbs_box_div hK.le

/-- **(E4, symmetry)** `U(K) = 3 ⟨σ₀ σ_{e₁}⟩_K` (coordinate-permutation symmetry of the free
state). -/
theorem zeroField_U_eq_three_twoPoint {K : ℝ} (hK : 0 ≤ K) :
    zeroField_U K = 3 * twoPoint K (unitVec 0) := by
  have h1 : ∀ d : Fin 3, gibbsInf K (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) =
      twoPoint K (unitVec 0) := by
    intro d
    have hne : (0 : Site) ≠ unitVec d := fun h ↦ by
      simpa [unitVec] using congrFun h d
    have e : (fun S : Finset Site ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) =
        fun S ↦ spin S 0 * spin S (unitVec d) := by
      funext S
      rw [Finset.prod_pair hne]
    have hperm := bubble_twoPoint_perm K hK (Equiv.swap 0 d) (unitVec 0)
    have e2 : (fun j ↦ unitVec 0 (Equiv.swap 0 d j)) = unitVec d := by
      funext j
      simp [unitVec, Pi.single_apply, Equiv.swap_apply_eq_iff]
    rw [e, ← hperm, e2]
    rfl
  rw [zeroField_U, gibbsInf_energyAt_zero_eq_sum hK]
  simp [h1]

/-! ### Convexity of the pressure in the field and the endpoint density -/

/-- Hölder's inequality in logarithmic form: `log Σ_i exp(a u_i + b v_i) ≤
a log Σ_i exp(u_i) + b log Σ_i exp(v_i)` for `a, b > 0`, `a + b = 1`. -/
theorem zeroField_log_sum_exp_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Real.log (∑ i ∈ s, Real.exp (a * u i + b * v i)) ≤
      a * Real.log (∑ i ∈ s, Real.exp (u i)) + b * Real.log (∑ i ∈ s, Real.exp (v i)) := by
  have hU : 0 < ∑ i ∈ s, Real.exp (u i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hV : 0 < ∑ i ∈ s, Real.exp (v i) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hW : 0 < ∑ i ∈ s, Real.exp (a * u i + b * v i) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hpq : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simpa using hab⟩
    rw [lt_div_iff₀ ha]
    linarith
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq
    (f := fun i ↦ Real.exp (a * u i)) (g := fun i ↦ Real.exp (b * v i))
    (fun _ _ ↦ (Real.exp_pos _).le) (fun _ _ ↦ (Real.exp_pos _).le)
  have e1 : ∀ i, Real.exp (a * u i) ^ (1 / a) = Real.exp (u i) := fun i ↦ by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have e2 : ∀ i, Real.exp (b * v i) ^ (1 / b) = Real.exp (v i) := fun i ↦ by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  simp only [e1, e2, one_div_one_div, ← Real.exp_add] at hH
  have hl := Real.log_le_log hW hH
  rwa [Real.log_mul (Real.rpow_pos_of_pos hU _).ne' (Real.rpow_pos_of_pos hV _).ne',
    Real.log_rpow hU, Real.log_rpow hV] at hl

/-- The finite-volume log partition function is convex in the field. -/
theorem zeroField_log_partitionFn_convex (Λ : Finset Site) (K : Fin 3 → ℝ) (x y : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    Real.log (partitionFn Λ K (a * x + b * y)) ≤
      a * Real.log (partitionFn Λ K x) + b * Real.log (partitionFn Λ K y) := by
  have hZ : ∀ t : ℝ, partitionFn Λ K t = ∑ S ∈ Λ.powerset,
      Real.exp (∑ c ∈ bonds Λ, K c.2 * spin S c.1 * spin S (c.1 + unitVec c.2) +
        t * ∑ z ∈ Λ, spin S z) := fun _ ↦ rfl
  have hmix : partitionFn Λ K (a * x + b * y) = ∑ S ∈ Λ.powerset,
      Real.exp (a * (∑ c ∈ bonds Λ, K c.2 * spin S c.1 * spin S (c.1 + unitVec c.2) +
          x * ∑ z ∈ Λ, spin S z) +
        b * (∑ c ∈ bonds Λ, K c.2 * spin S c.1 * spin S (c.1 + unitVec c.2) +
          y * ∑ z ∈ Λ, spin S z)) := by
    rw [hZ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    have hb' : b = 1 - a := by linarith
    rw [hb']
    ring
  rw [hmix, hZ x, hZ y]
  exact zeroField_log_sum_exp_le Λ.powerset ⟨∅, Finset.empty_mem_powerset Λ⟩ _ _ ha hb hab

/-- The pressure is convex in the field. -/
theorem zeroField_pressure_convexOn (K : Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (fun h : ℝ ↦ pressure K h) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    simp [this]
  rcases hb.eq_or_lt with rfl | hb'
  · have : a = 1 := by linarith
    simp [this]
  refine le_of_tendsto_of_tendsto' (tendsto_pressure K (a * x + b * y))
    (((tendsto_pressure K x).const_mul a).add ((tendsto_pressure K y).const_mul b)) fun L ↦ ?_
  have hN : (0 : ℝ) ≤ ((L 0 * L 1 * L 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h := zeroField_log_partitionFn_convex (box L) K x y ha' hb' hab
  calc _ ≤ (a * Real.log (partitionFn (box L) K x) + b * Real.log (partitionFn (box L) K y)) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ) := div_le_div_of_nonneg_right h hN
    _ = _ := by ring

/-- For `K ≥ 0` and `h > 0` the pressure is differentiable in the field, with derivative
`1 - 2 ρ(e^{-2h})`, `ρ(x) = Re (x F_K'(x))`. -/
theorem zeroField_pressure_hasDerivAt_field {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    HasDerivAt (fun h : ℝ ↦ pressure (fun _ ↦ K) h)
      (1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
        deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re) h := by
  have hx0 : 0 < Real.exp (-2 * h) := Real.exp_pos _
  have hx1 : Real.exp (-2 * h) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hnorm : ‖((Real.exp (-2 * h) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    exact hx1
  have hF := (hfScalar_hasDerivAt hK hnorm).differentiableAt.hasDerivAt
  have hre := hF.real_of_complex
  have hexp : HasDerivAt (fun h : ℝ ↦ Real.exp (-2 * h)) (Real.exp (-2 * h) * (-2 * 1)) h :=
    ((hasDerivAt_id h).const_mul (-2)).exp
  have hcomp := hre.comp h hexp
  have hsum := (hcomp.const_add (3 * K)).add (hasDerivAt_id h)
  have hval : (deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re *
      (Real.exp (-2 * h) * (-2 * 1)) + 1 =
      1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
        deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re := by
    rw [Complex.re_ofReal_mul]
    ring
  rw [← hval]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hh] with h' hh'
  have := (hfScalar_pressure_eq hK (show (0 : ℝ) < h' from hh')).1
  simp only [Function.comp_apply, Pi.add_apply, id]
  linarith

/-- **(E7)** the endpoint density: `ρ(1⁻) = (1 - M₊(K))/2`, `ρ(z) = z F_K'(z)`, `M₊` the
spontaneous magnetisation. -/
theorem zeroField_endpoint_density {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) * deriv (hfScalar K) x).re) (𝓝[<] 1)
      (𝓝 ((1 - spontaneousMagnetization K) / 2)) := by
  set P : ℝ → ℝ := fun h ↦ pressure (fun _ ↦ K) h with hP
  set m : ℝ → ℝ := fun h ↦ 1 - 2 * (((Real.exp (-2 * h) : ℝ) : ℂ) *
    deriv (hfScalar K) ((Real.exp (-2 * h) : ℝ) : ℂ)).re with hmdef
  have hconv : ConvexOn ℝ Set.univ P := zeroField_pressure_convexOn _
  have hder : ∀ h, 0 < h → HasDerivAt P (m h) h := fun h hh ↦
    zeroField_pressure_hasDerivAt_field hK hh
  -- the slopes at the origin converge to the spontaneous magnetisation
  have hs0 : Tendsto (slope P 0) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
    have h := hasDerivWithinAt_pressure_field hK
    rwa [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
      Set.sdiff_singleton_eq_self (lt_irrefl (0 : ℝ))] at h
  have hdouble : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      exact Set.mem_Ioi.2 (mul_pos two_pos hh')
  have hs2 : Tendsto (fun h ↦ 2 * slope P 0 (2 * h) - slope P 0 h) (𝓝[>] 0)
      (𝓝 (spontaneousMagnetization K)) := by
    have h := ((hs0.comp hdouble).const_mul 2).sub hs0
    have e : 2 * spontaneousMagnetization K - spontaneousMagnetization K =
        spontaneousMagnetization K := by ring
    rw [e] at h
    exact h
  have hm : Tendsto m (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hs0 hs2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact hconv.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ h) hh (hder h hh)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have h1 := hconv.le_slope_of_hasDerivAt (Set.mem_univ h) (Set.mem_univ (2 * h))
        (by linarith) (hder h hh')
      have e : slope P h (2 * h) = 2 * slope P 0 (2 * h) - slope P 0 h := by
        rw [slope_def_field, slope_def_field, slope_def_field]
        field_simp
        ring
      rwa [e] at h1
  -- change of variables `x = e^{-2h}`
  have hlog : Tendsto (fun x : ℝ ↦ -(Real.log x) / 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ ↦ -(Real.log x) / 2) (𝓝 1) (𝓝 (-(Real.log 1) / 2)) :=
        ((Real.continuousAt_log one_ne_zero).neg.div_const 2).tendsto
      rw [Real.log_one, neg_zero, zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      have := Real.log_neg hx.1 hx.2
      show 0 < -(Real.log x) / 2
      linarith
  have hfin := ((hm.comp hlog).const_sub 1).div_const 2
  refine hfin.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
  have hexp : Real.exp (-2 * (-(Real.log x) / 2)) = x := by
    rw [show -2 * (-(Real.log x) / 2) = Real.log x by ring, Real.exp_log hx.1]
  simp only [Function.comp_apply, hmdef, hexp]
  ring

end

end Ising3D
