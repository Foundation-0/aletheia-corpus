module

public import AbcConjecture.Foundations.Spectral.WireImages.WireSystems
public import AbcConjecture.Foundations.Spectral.RotatedGrid

@[expose] public section

open Finset Filter

namespace AbcFoundations

namespace SpectralArray

theorem sum_pi_four {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def ringSum (t : RingTerm u) (z : Leg → Fin (2 ^ u)) : ℤ :=
  ∑ i₀₁, ∑ i₂₃, ∑ k₀₃, ∑ k₁₂, (t.table 0 (z (ringLeg 0)) i₀₁ k₀₃ : ℤ) * (t.table 1 (z (ringLeg 1)) i₀₁ k₁₂ : ℤ) *
    (t.table 2 (z (ringLeg 2)) i₂₃ k₁₂ : ℤ) * (t.table 3 (z (ringLeg 3)) i₂₃ k₀₃ : ℤ)

theorem value_eq_ringSum (t : RingTerm u) (z : Leg → Fin (2 ^ u)) :
    t.value (fun v => z (ringLeg v)) = ringSum t z / 2 ^ t.h := by
  simp [RingTerm.value, ringSum]

theorem abs_ringSum_le (t : RingTerm u) (z : Leg → Fin (2 ^ u)) : |(ringSum t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [ringSum, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem ringSum_intRestriction_wireSystem (t : RingTerm u) : IsIntegerRestriction (fun z => (ringSum t z : ℚ))
    (wireSystem sideLeg fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine IsIntegerRestriction.of_factors ringLeg (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [ringSum, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (sum_pi_four (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem wires_apply_eq_crossing (z : Leg → Fin (2 ^ u)) : crossingWiresTensor _ z = crossing u fun v => z (ringLeg v) := by
  rw [crossingWiresTensor, crossing, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [ringLeg, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem sum_abs_le {T : (Leg → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem split_of_identity {J C₀ : ℕ} (hu : 2 ≤ u) (hJ : (J : ℝ) ≤ 2 ^ u)
    (h : RingIdentity u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (Leg → Fin (2 ^ u)) → ℚ) (t : Fin J → RingTerm u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (ringSum (t j) z : ℚ)) ∧
        Split L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, hZ⟩ := h
  set D : (Leg → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (ringSum (t j) z : ℚ) with hD
  set Z' : (Leg → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (ringLeg v) with hZ'
  have hDv : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).value fun v => z (ringLeg v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, value_eq_ringSum, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((crossingWiresTensor (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := hZ fun v => z (ringLeg v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, hDv, hZ', wires_apply_eq_crossing]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have hDle : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).value fun v => z (ringLeg v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [value_eq_ringSum, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (hone _)).trans (abs_ringSum_le _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [hDv, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have hZle : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (hDle z)
    have h3 : |(crossingWiresTensor _ z : ℝ)| ≤ 1 := by
      unfold crossingWiresTensor
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (hone _)
    have h6 : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have h8 : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, crossingWiresTensor _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sum_abs_le hE).trans ?_,
    div_le_self zero_le_one (hone _), hone _, (sum_abs_le hDle).trans (le_trans (by gcongr; norm_num) h8),
    (sum_abs_le hZle).trans h8⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end SpectralArray

end AbcFoundations
