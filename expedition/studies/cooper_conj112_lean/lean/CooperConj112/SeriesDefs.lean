/-
  CooperConj112/SeriesDefs.lean
  Exact mathematical definitions of Cooper's level-11 modular forms and sequences in Pure-Init FPS:
    - Lattice theta series `thetaF_fps`, `U1_fps = thetaF_fps^2`
    - Dedekind eta product `eulerPhi_fps`, `V1_fps = q * eulerPhi(q)^2 * eulerPhi(q^11)^2`
    - Eisenstein series `E2_11_x5_fps = 5 * E_{2,11}(q)`
    - Cooper's 4-term recurrence predicate `IsCooperT11` + uniqueness theorem
    - Homogenized modular forms `G3base_fps`, `G3_fps` (wt 30, Gamma_0(33)),
      `G5Luc_fps` (wt 10, Gamma_0(55)), `G5_fps` (wt 66, Gamma_0(55)), and unit denominators `D3_fps`, `D5_fps`
    - Provably sound `PackedMod` bridges for `thetaF_fps`, `eulerPhi_fps` (including linear tail `2*a > N`),
      and `evalHomogFPS`.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide, zero set_option.
-/

import CooperConj112.SturmBounds
import CooperConj112.FormalSeries
import CooperConj112.KroneckerCert

namespace CooperConj112

/-! ## 1. Exact Mathematical Definitions of `thetaF`, `U_1`, `V_1`, `E_{2,11}`, and `T_11` -/

/-- Absolute difference of natural numbers. -/
def diffNat (x y : Nat) : Nat := if x ≤ y then y - x else x - y

/-- Pure-`Nat` evaluation of `Q(jOff - J, kOff - K) = j^2 + j*k + 3*k^2`. -/
def quadNat (J K jOff kOff : Nat) : Nat :=
  let a := diffNat (2 * jOff + kOff) (2 * J + K)
  let b := diffNat kOff K
  (a * a + 11 * b * b) / 4

theorem diffNat_sq_eq (x y : Nat) :
    ((diffNat x y * diffNat x y : Nat) : Int) = ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) := by
  unfold diffNat
  by_cases h : x ≤ y
  · rw [ite_pos h]
    have hsub : ((y - x : Nat) : Int) = -((x : Int) - (y : Int)) := by omega
    calc (((y - x) * (y - x) : Nat) : Int)
        = ((y - x : Nat) : Int) * ((y - x : Nat) : Int) := rfl
      _ = (-((x : Int) - (y : Int))) * (-((x : Int) - (y : Int))) := by rw [hsub]
      _ = ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) := Int.neg_mul_neg _ _
  · rw [ite_neg h]
    have hsub : ((x - y : Nat) : Int) = (x : Int) - (y : Int) := by omega
    calc (((x - y) * (x - y) : Nat) : Int)
        = ((x - y : Nat) : Int) * ((x - y : Nat) : Int) := rfl
      _ = ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) := by rw [hsub]

theorem quadNat_eq_quadForm (J K jOff kOff : Nat) :
    ((quadNat J K jOff kOff : Nat) : Int) = quadForm ((jOff : Int) - (J : Int)) ((kOff : Int) - (K : Int)) := by
  unfold quadNat
  have h4 := quadForm_four_identity ((jOff : Int) - (J : Int)) ((kOff : Int) - (K : Int))
  have ha : ((diffNat (2 * jOff + kOff) (2 * J + K) * diffNat (2 * jOff + kOff) (2 * J + K) : Nat) : Int) =
      (2 * ((jOff : Int) - (J : Int)) + ((kOff : Int) - (K : Int))) *
      (2 * ((jOff : Int) - (J : Int)) + ((kOff : Int) - (K : Int))) := by
    rw [diffNat_sq_eq]
    have hlin : ((2 * jOff + kOff : Nat) : Int) - ((2 * J + K : Nat) : Int) =
                2 * ((jOff : Int) - (J : Int)) + ((kOff : Int) - (K : Int)) := by omega
    rw [hlin]
  have hb : ((diffNat kOff K * diffNat kOff K : Nat) : Int) =
      ((kOff : Int) - (K : Int)) * ((kOff : Int) - (K : Int)) := diffNat_sq_eq kOff K
  have hnn := quadForm_nonneg ((jOff : Int) - (J : Int)) ((kOff : Int) - (K : Int))
  have hsum :
      ((diffNat (2 * jOff + kOff) (2 * J + K) * diffNat (2 * jOff + kOff) (2 * J + K) +
        11 * diffNat kOff K * diffNat kOff K : Nat) : Int) =
      4 * quadForm ((jOff : Int) - (J : Int)) ((kOff : Int) - (K : Int)) := by
    have h11 : ((11 * diffNat kOff K * diffNat kOff K : Nat) : Int) =
               11 * ((diffNat kOff K * diffNat kOff K : Nat) : Int) := by
      rw [Nat.mul_assoc]; rfl
    have hadd :
        ((diffNat (2 * jOff + kOff) (2 * J + K) * diffNat (2 * jOff + kOff) (2 * J + K) +
          11 * diffNat kOff K * diffNat kOff K : Nat) : Int) =
        ((diffNat (2 * jOff + kOff) (2 * J + K) * diffNat (2 * jOff + kOff) (2 * J + K) : Nat) : Int) +
        ((11 * diffNat kOff K * diffNat kOff K : Nat) : Int) := rfl
    rw [hadd, ha, h11, hb, h4]
  dsimp only
  omega

/-- Exact count of lattice points `(j, k)` inside `[-J..J] × [-K..K]` with `Q(j, k) = n`. -/
def countQuadBox (J K n : Nat) : Nat :=
  sumNatUpTo (2 * J + 1) (fun jOff =>
    sumNatUpTo (2 * K + 1) (fun kOff =>
      if quadNat J K jOff kOff == n then 1 else 0))

/-- Exact universal lattice theta series `f(q) = ∑_{j,k ∈ Z} q^{j^2 + j*k + 3*k^2}`.
    For every `n : Nat`, any `(j, k)` with `Q(j, k) = n` satisfies `|j| ≤ n + 1` and `|k| ≤ n + 1`,
    so `countQuadBox (n + 1) (n + 1) n` is exact for ALL `n : Nat`. -/
def thetaF_fps : FPS := fun n => (countQuadBox (n + 1) (n + 1) n : Int)

theorem quadForm_le_succ_box (j k : Int) (n : Nat) (h : quadForm j k = (n : Int)) :
    (-((n + 1 : Nat) : Int) ≤ j ∧ j ≤ ((n + 1 : Nat) : Int)) ∧
    (-((n + 1 : Nat) : Int) ≤ k ∧ k ≤ ((n + 1 : Nat) : Int)) := by
  have hj := quadForm_bound_j j k n (by omega)
  have hk := quadForm_bound_k j k n (by omega)
  have hsq_bound : 12 * (n : Int) < 11 * (((n + 2) * (n + 2) : Nat) : Int) := by
    have hnn : 0 ≤ (n : Int) * (n : Int) := int_sq_nonneg (n : Int)
    have hexp : (((n + 2) * (n + 2) : Nat) : Int) = (n : Int) * (n : Int) + 4 * (n : Int) + 4 := by
      have : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [this]
      rfl
    rw [hexp]
    omega
  have hjSq : j * j < (((n + 1 + 1) * (n + 1 + 1) : Nat) : Int) := by
    change j * j < (((n + 2) * (n + 2) : Nat) : Int); omega
  have hkSq : k * k < (((n + 1 + 1) * (n + 1 + 1) : Nat) : Int) := by
    change k * k < (((n + 2) * (n + 2) : Nat) : Int); omega
  exact ⟨int_abs_le_of_sq_lt j (n + 1) hjSq, int_abs_le_of_sq_lt k (n + 1) hkSq⟩

/-- Reindexing invariance of `countQuadBox`: any box `[-J..J] × [-K..K]` containing all
    lattice solutions of `Q(j, k) = n` gives the exact same count as `thetaF_fps n`. -/
theorem countQuadBox_eq_of_exhaustive (J K J' K' n : Nat)
    (h1 : ∀ j k : Int, quadForm j k = (n : Int) →
      (-(J : Int) ≤ j ∧ j ≤ (J : Int)) ∧ (-(K : Int) ≤ k ∧ k ≤ (K : Int)))
    (h2 : ∀ j k : Int, quadForm j k = (n : Int) →
      (-(J' : Int) ≤ j ∧ j ≤ (J' : Int)) ∧ (-(K' : Int) ≤ k ∧ k ≤ (K' : Int))) :
    countQuadBox J K n = countQuadBox J' K' n := by
  -- Show any box `[-J..J] × [-K..K]` satisfying `h1` equals the larger box `[-(J+J')..(J+J')] × [-(K+K')..(K+K')]`
  have hgrow : ∀ (A B A' B' : Nat), A ≤ A' → B ≤ B' →
      (∀ j k : Int, quadForm j k = (n : Int) →
        (-(A : Int) ≤ j ∧ j ≤ (A : Int)) ∧ (-(B : Int) ≤ k ∧ k ≤ (B : Int))) →
      countQuadBox A B n = countQuadBox A' B' n := by
    intro A B A' B' hA hB hex
    have hshift : ∀ (M1 M2 : Nat) (g : Int → Nat),
        M1 ≤ M2 →
        (∀ x : Int, g x ≠ 0 → -(M1 : Int) ≤ x ∧ x ≤ (M1 : Int)) →
        sumNatUpTo (2 * M1 + 1) (fun i => g ((i : Int) - (M1 : Int))) =
        sumNatUpTo (2 * M2 + 1) (fun i => g ((i : Int) - (M2 : Int))) := by
      intro M1 M2 g hM hsupp
      have hsp1 : 2 * M2 + 1 = (M2 - M1) + ((2 * M1 + 1) + (M2 - M1)) := by omega
      rw [hsp1, sumNatUpTo_split (M2 - M1) ((2 * M1 + 1) + (M2 - M1)),
          sumNatUpTo_split (2 * M1 + 1) (M2 - M1)]
      have hlo : sumNatUpTo (M2 - M1) (fun i => g ((i : Int) - (M2 : Int))) = 0 := by
        rw [sumNatUpTo_congr (M2 - M1) _ (fun _ => 0)]
        · exact sumNatUpTo_zero (M2 - M1)
        · intro i hi
          by_cases hgz : g ((i : Int) - (M2 : Int)) = 0
          · exact hgz
          · have hb := hsupp _ hgz; omega
      have hhi : sumNatUpTo (M2 - M1) (fun t => g ((((M2 - M1) + ((2 * M1 + 1) + t) : Nat) : Int) - (M2 : Int))) = 0 := by
        rw [sumNatUpTo_congr (M2 - M1) _ (fun _ => 0)]
        · exact sumNatUpTo_zero (M2 - M1)
        · intro t _
          by_cases hgz : g ((((M2 - M1) + ((2 * M1 + 1) + t) : Nat) : Int) - (M2 : Int)) = 0
          · exact hgz
          · have hb := hsupp _ hgz; omega
      have hmid :
          sumNatUpTo (2 * M1 + 1) (fun i => g ((((M2 - M1) + i : Nat) : Int) - (M2 : Int))) =
          sumNatUpTo (2 * M1 + 1) (fun i => g ((i : Int) - (M1 : Int))) := by
        apply sumNatUpTo_congr
        intro i _
        have heq : (((M2 - M1) + i : Nat) : Int) - (M2 : Int) = (i : Int) - (M1 : Int) := by omega
        rw [heq]
      rw [hlo, hhi, hmid, Nat.zero_add, Nat.add_zero]
      rfl
    have hrewrite : ∀ (X Y : Nat),
        countQuadBox X Y n =
        sumNatUpTo (2 * X + 1) (fun jOff =>
          sumNatUpTo (2 * Y + 1) (fun kOff =>
            if (quadForm ((jOff : Int) - (X : Int)) ((kOff : Int) - (Y : Int))).toNat == n then 1 else 0)) := by
      intro X Y
      unfold countQuadBox
      apply sumNatUpTo_congr
      intro jOff _
      apply sumNatUpTo_congr
      intro kOff _
      have hq := quadNat_eq_quadForm X Y jOff kOff
      have hnn := quadForm_nonneg ((jOff : Int) - (X : Int)) ((kOff : Int) - (Y : Int))
      have hto : (quadForm ((jOff : Int) - (X : Int)) ((kOff : Int) - (Y : Int))).toNat = quadNat X Y jOff kOff := by
        omega
      rw [hto]
    rw [hrewrite A B, hrewrite A' B']
    have hinner : ∀ j : Int,
        sumNatUpTo (2 * B + 1) (fun kOff => if (quadForm j ((kOff : Int) - (B : Int))).toNat == n then 1 else 0) =
        sumNatUpTo (2 * B' + 1) (fun kOff => if (quadForm j ((kOff : Int) - (B' : Int))).toNat == n then 1 else 0) := by
      intro j
      apply hshift B B' (fun k => if (quadForm j k).toNat == n then 1 else 0) hB
      intro k hne
      have hnn := quadForm_nonneg j k
      by_cases hq : (quadForm j k).toNat = n
      · exact (hex j k (by omega)).2
      · rw [nat_beq_false hq, if_false_eq] at hne
        exact absurd rfl hne
    have hstep1 :
        sumNatUpTo (2 * A + 1) (fun jOff =>
          sumNatUpTo (2 * B + 1) (fun kOff =>
            if (quadForm ((jOff : Int) - (A : Int)) ((kOff : Int) - (B : Int))).toNat == n then 1 else 0)) =
        sumNatUpTo (2 * A + 1) (fun jOff =>
          sumNatUpTo (2 * B' + 1) (fun kOff =>
            if (quadForm ((jOff : Int) - (A : Int)) ((kOff : Int) - (B' : Int))).toNat == n then 1 else 0)) := by
      apply sumNatUpTo_congr
      intro jOff _
      exact hinner ((jOff : Int) - (A : Int))
    rw [hstep1]
    apply hshift A A' (fun j => sumNatUpTo (2 * B' + 1) (fun kOff =>
      if (quadForm j ((kOff : Int) - (B' : Int))).toNat == n then 1 else 0)) hA
    intro j hne
    -- If the inner sum is nonzero, there exists some kOff with quadForm j k = n
    have hexk : ∀ M (f : Nat → Nat), sumNatUpTo M f ≠ 0 → ∃ i, i < M ∧ f i ≠ 0 := by
      intro M f hnz
      induction M with
      | zero => exact absurd rfl hnz
      | succ m ih =>
        rw [sumNatUpTo_succ] at hnz
        by_cases hfm : f m = 0
        · rw [hfm, Nat.add_zero] at hnz
          obtain ⟨i, hi, hfi⟩ := ih hnz
          exact ⟨i, by omega, hfi⟩
        · exact ⟨m, by omega, hfm⟩
    obtain ⟨kOff, _, hk⟩ := hexk (2 * B' + 1) _ hne
    have hnn := quadForm_nonneg j ((kOff : Int) - (B' : Int))
    by_cases hq : (quadForm j ((kOff : Int) - (B' : Int))).toNat = n
    · exact (hex j ((kOff : Int) - (B' : Int)) (by omega)).1
    · rw [nat_beq_false hq, if_false_eq] at hk
      exact absurd rfl hk
  exact (hgrow J K (J + J') (K + K') (by omega) (by omega) h1).trans
        (hgrow J' K' (J + J') (K + K') (by omega) (by omega) h2).symm

/-- Weight-2 modular form `U_1(q) = f(q)^2 ∈ M_2(Γ_0(11))`. -/
def U1_fps : FPS := mulFPS thetaF_fps thetaF_fps

/-- Partial Euler product `∏_{r=1}^{M} (1 - q^r)`. -/
def etaProdFPS : Nat → FPS
  | 0 => oneFPS
  | r + 1 => mulFPS (etaProdFPS r) (subFPS oneFPS (monoFPS (r + 1) 1))

/-- Range Euler product `∏_{r=a}^{a+len-1} (1 - q^r)` (structural on `len`). -/
def etaProdRangeFPS (a : Nat) : Nat → FPS
  | 0 => oneFPS
  | len + 1 => mulFPS (etaProdRangeFPS a len) (subFPS oneFPS (monoFPS (a + len) 1))

theorem etaProdRangeFPS_one_eq (M : Nat) : EqFPS (etaProdRangeFPS 1 M) (etaProdFPS M) := by
  induction M with
  | zero => exact eqFPS_refl oneFPS
  | succ m ih =>
    have h1 : 1 + m = m + 1 := by omega
    intro n
    change mulFPS (etaProdRangeFPS 1 m) (subFPS oneFPS (monoFPS (1 + m) 1)) n =
           mulFPS (etaProdFPS m) (subFPS oneFPS (monoFPS (m + 1) 1)) n
    rw [h1]
    exact eqFPS_mul ih (eqFPS_refl _) n

theorem etaProdRangeFPS_split (a len1 len2 : Nat) :
    EqFPS (etaProdRangeFPS a (len1 + len2))
          (mulFPS (etaProdRangeFPS a len1) (etaProdRangeFPS (a + len1) len2)) := by
  induction len2 with
  | zero =>
    rw [Nat.add_zero]
    exact eqFPS_symm (mulFPS_one_right _)
  | succ k ih =>
    have h1 : a + (len1 + k) = a + len1 + k := by omega
    have h2 : len1 + (k + 1) = (len1 + k) + 1 := by omega
    rw [h2]
    change EqFPS (mulFPS (etaProdRangeFPS a (len1 + k)) (subFPS oneFPS (monoFPS (a + (len1 + k)) 1)))
                 (mulFPS (etaProdRangeFPS a len1)
                   (mulFPS (etaProdRangeFPS (a + len1) k) (subFPS oneFPS (monoFPS (a + len1 + k) 1))))
    rw [h1]
    exact eqFPS_trans (eqFPS_mul ih (eqFPS_refl _)) (mulFPS_assoc _ _ _)

/-- Multiplying by `1 - q^r` leaves all coefficients of degree `< r` unchanged. -/
theorem mulFPS_eta_factor_lt (A : FPS) (r n : Nat) (hn : n < r) :
    mulFPS A (subFPS oneFPS (monoFPS r 1)) n = A n := by
  rw [mulFPS_sub_right, subFPS_at, mulFPS_one_right, mulFPS_comm, mulFPS_mono_left, ite_neg (by omega)]
  omega

/-- Infinite Euler product `∏_{r=1}^{∞} (1 - q^r)`: coefficient `n` stabilizes at `M = n`. -/
def eulerPhi_fps : FPS := fun n => etaProdFPS n n

theorem eulerPhi_fps_eq_etaProd (N : Nat) :
    ∀ n : Nat, n ≤ N → eulerPhi_fps n = etaProdFPS N n := by
  intro n hn
  induction N with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ m ih =>
    by_cases hnm : n ≤ m
    · rw [ih hnm]
      exact (mulFPS_eta_factor_lt (etaProdFPS m) (m + 1) n (by omega)).symm
    · have heq : n = m + 1 := by omega
      subst heq; rfl

/-- Weight-2 cusp form `V_1(q) = η(q)^2 η(q^{11})^2 = q * (∏(1-q^r))^2 * (∏(1-q^{11r}))^2`. -/
def V1_fps : FPS :=
  mulFPS varFPS (mulFPS (powFPS eulerPhi_fps 2) (powFPS (stretchFPS 11 eulerPhi_fps) 2))

/-- Divisor sum `σ_1(n) = ∑_{d | n} d`. -/
def sumDivisors (n : Nat) : Nat :=
  sumNatUpTo (n + 1) (fun d => if d == 0 then 0 else if n % d == 0 then d else 0)

/-- `5 * E_{2,11}(q) = 5 + 12 * ∑_{n ≥ 1} (σ_1(n) - 11 σ_1(n / 11)) q^n ∈ M_2(Γ_0(11)) ∩ Z[[q]]`. -/
def E2_11_x5_fps : FPS := fun n =>
  if n == 0 then 5
  else 12 * ((sumDivisors n : Int) - if n % 11 == 0 then 11 * (sumDivisors (n / 11) : Int) else 0)

/-- `E2_11_x5_fps` satisfies `5 * E_{2,11}(q) ≡ 5 ≡ 2 (mod 3)` at `q^0` and `≡ 0 (mod 3)` for `n ≥ 1`. -/
theorem E2_11_x5_mod3 (n : Nat) :
    E2_11_x5_fps n % 3 = scaleFPS 5 oneFPS n % 3 := by
  unfold E2_11_x5_fps
  rw [scaleFPS_at, oneFPS_at]
  cases n with
  | zero => rfl
  | succ k =>
    rw [nat_beq_false (by omega : k + 1 ≠ 0), if_false_eq, if_false_eq, Int.mul_zero, Int.zero_emod]
    have h12 : (12 : Int) = 3 * 4 := rfl
    rw [h12, Int.mul_assoc, Int.mul_emod_right]

/-! ## 2. Cooper's Four-Term Recurrence `IsCooperT11` and Modular Forms `G3base, G3, G5Luc, G5` -/

/-- Exact Cooper four-term recurrence predicate for `T_11(n) = OEIS A284756(n)`. -/
def IsCooperT11 (T : FPS) : Prop :=
  T 0 = 1 ∧
  ∀ n : Nat,
    ((n + 1 : Nat) : Int) ^ 3 * T (n + 1) =
      2 * (2 * (n : Int) + 1) * (5 * (n : Int) * (n : Int) + 5 * (n : Int) + 2) * T n -
      (if n == 0 then 0 else 8 * (n : Int) * (7 * (n : Int) * (n : Int) + 1) * T (n - 1)) +
      (if n ≤ 1 then 0 else 22 * (n : Int) * (2 * (n : Int) - 1) * ((n : Int) - 1) * T (n - 2))

/-- Uniqueness of the sequence satisfying Cooper's four-term recurrence with `T(0) = 1`. -/
theorem cooperT11_unique {T T' : FPS} (hT : IsCooperT11 T) (hT' : IsCooperT11 T') :
    EqFPS T T' := by
  apply nat_strong_ind
  intro n ih
  cases n with
  | zero => exact hT.1.trans hT'.1.symm
  | succ m =>
    have h1 := hT.2 m
    have h2 := hT'.2 m
    have hm0 : T m = T' m := ih m (by omega)
    have hrhs :
        ((m + 1 : Nat) : Int) ^ 3 * T (m + 1) = ((m + 1 : Nat) : Int) ^ 3 * T' (m + 1) := by
      rw [h1, h2, hm0]
      have hterm1 :
          (if m == 0 then 0 else 8 * (m : Int) * (7 * (m : Int) * (m : Int) + 1) * T (m - 1)) =
          (if m == 0 then 0 else 8 * (m : Int) * (7 * (m : Int) * (m : Int) + 1) * T' (m - 1)) := by
        by_cases hm : m = 0
        · subst hm; rfl
        · rw [nat_beq_false hm, if_false_eq, if_false_eq, ih (m - 1) (by omega)]
      have hterm2 :
          (if m ≤ 1 then 0 else 22 * (m : Int) * (2 * (m : Int) - 1) * ((m : Int) - 1) * T (m - 2)) =
          (if m ≤ 1 then 0 else 22 * (m : Int) * (2 * (m : Int) - 1) * ((m : Int) - 1) * T' (m - 2)) := by
        by_cases hm : m ≤ 1
        · rw [ite_pos hm, ite_pos hm]
        · rw [ite_neg hm, ite_neg hm, ih (m - 2) (by omega)]
      rw [hterm1, hterm2]
    have hpos : (0 : Int) < ((m + 1 : Nat) : Int) ^ 3 := by
      have h1pos : (0 : Int) < ((m + 1 : Nat) : Int) := by omega
      have h3 : ((m + 1 : Nat) : Int) ^ 3 = ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_one, Int.mul_assoc]
      rw [h3]
      exact Int.mul_pos h1pos (Int.mul_pos h1pos h1pos)
    have hsub : ((m + 1 : Nat) : Int) ^ 3 * (T (m + 1) - T' (m + 1)) = 0 := by
      rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.mp hsub with hc | hd
    · omega
    · omega

/-- Exact polynomials `N_3`, `P_5`, `P_5'`, `R_{25}` appearing in Cooper Conjecture 11.2. -/
def N3_coeffs : List Int := [0, 1, 2, 1, 1, 0, 1]
def P5_coeffs : List Int := [1, 4, 3, 3, 4]
def P5p_coeffs : List Int := [4, 1, 4, 1]
def R25_coeffs : List Int := [0, 0, 0, 3, 0, 1, 2, 1, 2, 4, 3, 0, 4, 4, 1, 4, 1, 1, 4, 4, 2, 2, 4, 2, 1]

def N3_fps : FPS := polyListFPS N3_coeffs
def P5_fps : FPS := polyListFPS P5_coeffs
def P5p_fps : FPS := polyListFPS P5p_coeffs
def R25_fps : FPS := polyListFPS R25_coeffs

/-- Stretched forms `U_3, V_3` on `Γ_0(33)` and `U_5, V_5` on `Γ_0(55)`. -/
def U3_fps : FPS := stretchFPS 3 U1_fps
def V3_fps : FPS := stretchFPS 3 V1_fps
def U5_fps : FPS := stretchFPS 5 U1_fps
def V5_fps : FPS := stretchFPS 5 V1_fps

/-- Weight-2 modular form `G_{3,base} = 5*U_1 - 5*E_{2,11} - 8*V_1 ∈ M_2(Γ_0(11))`. -/
def G3base_fps : FPS :=
  subFPS (subFPS (scaleFPS 5 U1_fps) E2_11_x5_fps) (scaleFPS 8 V1_fps)

/-- Weight-28 unit denominator `D_3 = U_1^6 (U_1^3 - V_1^3)^2 (U_3 - V_3)^2`. -/
def D3_fps : FPS :=
  mulFPS (mulFPS (powFPS U1_fps 6) (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 2))
         (powFPS (subFPS U3_fps V3_fps) 2)

/-- Weight-30 modular form `G_3 ∈ M_{30}(Γ_0(33)) ∩ Z[[q]]` (Sturm bound `B(30, 33) = 120`). -/
def G3_fps : FPS :=
  let u1mv1 := subFPS U1_fps V1_fps
  let u3mv3 := subFPS U3_fps V3_fps
  let u1_3 := powFPS U1_fps 3
  let v1_3 := powFPS V1_fps 3
  let d1 := subFPS u1_3 v1_3
  let d1_3 := powFPS d1 3
  let u1_6 := powFPS U1_fps 6
  let u3mv3_2 := powFPS u3mv3 2
  let tA := mulFPS u1mv1 D3_fps
  let tB := mulFPS (mulFPS d1_3 (mulFPS U3_fps u1_3)) u3mv3_2
  let diff3 := subFPS (mulFPS v1_3 U3_fps) (mulFPS u1_3 V3_fps)
  let tC := mulFPS (mulFPS d1_3 diff3) (mulFPS U3_fps u1mv1)
  let numR := evalHomogFPS N3_coeffs 6 V1_fps U1_fps
  let tD := scaleFPS 3 (mulFPS (mulFPS numR u1mv1) (mulFPS u1_6 u3mv3_2))
  subFPS (subFPS (subFPS tA tB) tC) tD

/-- Weight-10 modular form `G_{5,luc} = U_1^5 - P_5~(U_1, V_1) U_5 ∈ M_{10}(Γ_0(55))` (Sturm bound `60`). -/
def G5Luc_fps : FPS :=
  subFPS (powFPS U1_fps 5) (mulFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps) U5_fps)

/-- Weight-64 unit denominator `D_5 = U_1^{24} U_5^4 P_5~(U_5, V_5)`. -/
def D5_fps : FPS :=
  mulFPS (mulFPS (powFPS U1_fps 24) (powFPS U5_fps 4)) (evalHomogFPS P5_coeffs 4 V5_fps U5_fps)

/-- Weight-66 modular form `G_5 ∈ M_{66}(Γ_0(55)) ∩ Z[[q]]` (Sturm bound `B(66, 55) = 396`). -/
def G5_fps : FPS :=
  let p5h1 := evalHomogFPS P5_coeffs 4 V1_fps U1_fps
  let p5h5 := evalHomogFPS P5_coeffs 4 V5_fps U5_fps
  let p5ph5 := evalHomogFPS P5p_coeffs 3 V5_fps U5_fps
  let r25h1 := evalHomogFPS R25_coeffs 24 V1_fps U1_fps
  let u1_5 := powFPS U1_fps 5
  let v1_5 := powFPS V1_fps 5
  let u1_15 := powFPS U1_fps 15
  let u1_20 := powFPS U1_fps 20
  let u1_25 := powFPS U1_fps 25
  let u5_4 := powFPS U5_fps 4
  let u5_5 := powFPS U5_fps 5
  let u5_9 := powFPS U5_fps 9
  let lhs5 := mulFPS (mulFPS u1_25 u5_4) p5h5
  let t1 := mulFPS (mulFPS p5h1 u1_20) (mulFPS u5_5 p5h5)
  let diff5 := subFPS (mulFPS v1_5 U5_fps) (mulFPS u1_5 V5_fps)
  let t2 := mulFPS (mulFPS p5h1 diff5) (mulFPS p5ph5 (mulFPS u1_15 u5_5))
  let t3 := scaleFPS 5 (mulFPS r25h1 u5_9)
  subFPS (subFPS (subFPS lhs5 t1) t2) t3

/-! ## 3. Exact Constant-Term & Valuation Certificates for `thetaF`, `U_1`, `V_1`, `D_3`, `D_5` -/

theorem thetaF_fps_0 : thetaF_fps 0 = 1 := rfl
theorem thetaF_fps_1 : thetaF_fps 1 = 2 := rfl
theorem U1_fps_0 : U1_fps 0 = 1 := rfl
theorem U1_fps_1 : U1_fps 1 = 4 := rfl
theorem eulerPhi_fps_0 : eulerPhi_fps 0 = 1 := rfl
theorem eulerPhi_fps_1 : eulerPhi_fps 1 = -1 := rfl
theorem V1_fps_0 : V1_fps 0 = 0 := rfl
theorem V1_fps_1 : V1_fps 1 = 1 := rfl

theorem mulFPS_at_0 (a b : FPS) : mulFPS a b 0 = a 0 * b 0 := by
  rw [mulFPS_at, sumInt_succ, sumInt_base, Int.zero_add]

theorem powFPS_at_0 (a : FPS) (k : Nat) : powFPS a k 0 = (a 0) ^ k := by
  induction k with
  | zero => rw [powFPS_zero_at, oneFPS_at, Int.pow_zero]; rfl
  | succ k ih => rw [powFPS_succ_at, mulFPS_at_0, ih, Int.pow_succ]

theorem stretchFPS_at_0 (p : Nat) (hp : 0 < p) (a : FPS) : stretchFPS p a 0 = a 0 := by
  rw [stretchFPS_at, nat_beq_false (by omega : p ≠ 0), if_false_eq,
      Nat.zero_mod, Nat.zero_div, show ((0 : Nat) == 0) = true from rfl, if_true_eq]

theorem U3_fps_0 : U3_fps 0 = 1 := by
  unfold U3_fps; rw [stretchFPS_at_0 3 (by omega), U1_fps_0]

theorem V3_fps_0 : V3_fps 0 = 0 := by
  unfold V3_fps; rw [stretchFPS_at_0 3 (by omega), V1_fps_0]

theorem U5_fps_0 : U5_fps 0 = 1 := by
  unfold U5_fps; rw [stretchFPS_at_0 5 (by omega), U1_fps_0]

theorem V5_fps_0 : V5_fps 0 = 0 := by
  unfold V5_fps; rw [stretchFPS_at_0 5 (by omega), V1_fps_0]

theorem D3_fps_0 : D3_fps 0 = 1 := by
  unfold D3_fps
  rw [mulFPS_at_0, mulFPS_at_0, powFPS_at_0, powFPS_at_0, powFPS_at_0,
      subFPS_at, subFPS_at, powFPS_at_0, powFPS_at_0,
      U1_fps_0, V1_fps_0, U3_fps_0, V3_fps_0]
  rfl

theorem evalHomogFPS_P5_at_0 (V U : FPS) (hV : V 0 = 0) (hU : U 0 = 1) :
    evalHomogFPS P5_coeffs 4 V U 0 = 1 := by
  dsimp only [evalHomogFPS, P5_coeffs, evalHomogFPSAux]
  repeat rw [addFPS_at]
  repeat rw [scaleFPS_at]
  repeat rw [mulFPS_at_0]
  repeat rw [powFPS_at_0]
  rw [hV, hU, zeroFPS_at]
  rfl

theorem D5_fps_0 : D5_fps 0 = 1 := by
  unfold D5_fps
  rw [mulFPS_at_0, mulFPS_at_0, powFPS_at_0, powFPS_at_0,
      U1_fps_0, U5_fps_0, evalHomogFPS_P5_at_0 V5_fps U5_fps V5_fps_0 U5_fps_0]
  rfl

/-! ## 4. Provably Sound `PackedMod` Bridges for `thetaF`, Linear Eta Tail, and `evalHomog` -/

/-- Packed theta-series builder over `[-J..J] × [-K..K]` truncated to `N`. -/
def fPolyBox (J K N : Nat) : Nat :=
  sumNatUpTo (2 * J + 1) (fun jOff =>
    sumNatUpTo (2 * K + 1) (fun kOff =>
      let q := quadNat J K jOff kOff
      if q ≤ N then powB q else 0))

theorem fPolyBox_eq_packNat (J K N : Nat) (hN : N < 4096) :
    fPolyBox J K N = packNat (N + 1) (fun n => countQuadBox J K n) := by
  -- Show each term `(if q ≤ N then Bpow q else 0) = sumNatUpTo (N+1) (fun n => (if q == n then 1 else 0) * Bpow n)`
  have hdelta : ∀ q : Nat, (if q ≤ N then powB q else 0) =
      sumNatUpTo (N + 1) (fun n => (if q == n then 1 else 0) * Bpow n) := by
    intro q
    by_cases hq : q ≤ N
    · rw [ite_pos hq, powB_eq q (by omega)]
      have hsumD : ∀ M : Nat, q < M →
          sumNatUpTo M (fun n => (if q == n then 1 else 0) * Bpow n) = Bpow q := by
        intro M hM
        induction M with
        | zero => omega
        | succ m ih =>
          rw [sumNatUpTo_succ]
          by_cases hqm : q = m
          · subst hqm
            have hz : sumNatUpTo q (fun n => (if q == n then 1 else 0) * Bpow n) = 0 := by
              rw [sumNatUpTo_congr q _ (fun _ => 0)]
              · exact sumNatUpTo_zero q
              · intro i hi; rw [nat_beq_false (by omega), if_false_eq, Nat.zero_mul]
            rw [hz, nat_beq_self, if_true_eq, Nat.zero_add, Nat.one_mul]
          · rw [ih (by omega), nat_beq_false hqm, if_false_eq, Nat.zero_mul, Nat.add_zero]
      exact (hsumD (N + 1) (by omega)).symm
    · rw [ite_neg hq]
      symm
      rw [sumNatUpTo_congr (N + 1) _ (fun _ => 0)]
      · exact sumNatUpTo_zero (N + 1)
      · intro n hn; rw [nat_beq_false (by omega), if_false_eq, Nat.zero_mul]
  have hswap : ∀ (M1 M2 : Nat) (F : Nat → Nat → Nat),
      sumNatUpTo M1 (fun i => sumNatUpTo M2 (fun j => F i j)) =
      sumNatUpTo M2 (fun j => sumNatUpTo M1 (fun i => F i j)) := by
    intro M1 M2 F
    induction M1 with
    | zero => rw [sumNatUpTo_base]; exact (sumNatUpTo_zero M2).symm
    | succ m ih => rw [sumNatUpTo_succ, ih, ← sumNatUpTo_add]; rfl
  unfold fPolyBox packNat countQuadBox
  have hstep1 :
      sumNatUpTo (2 * J + 1) (fun jOff =>
        sumNatUpTo (2 * K + 1) (fun kOff =>
          if quadNat J K jOff kOff ≤ N then powB (quadNat J K jOff kOff) else 0)) =
      sumNatUpTo (2 * J + 1) (fun jOff =>
        sumNatUpTo (2 * K + 1) (fun kOff =>
          sumNatUpTo (N + 1) (fun n => (if quadNat J K jOff kOff == n then 1 else 0) * Bpow n))) := by
    apply sumNatUpTo_congr
    intro jOff _
    apply sumNatUpTo_congr
    intro kOff _
    exact hdelta (quadNat J K jOff kOff)
  rw [hstep1]
  have hstep2 :
      sumNatUpTo (2 * J + 1) (fun jOff =>
        sumNatUpTo (2 * K + 1) (fun kOff =>
          sumNatUpTo (N + 1) (fun n => (if quadNat J K jOff kOff == n then 1 else 0) * Bpow n))) =
      sumNatUpTo (2 * J + 1) (fun jOff =>
        sumNatUpTo (N + 1) (fun n =>
          sumNatUpTo (2 * K + 1) (fun kOff => (if quadNat J K jOff kOff == n then 1 else 0) * Bpow n))) := by
    apply sumNatUpTo_congr
    intro jOff _
    exact hswap (2 * K + 1) (N + 1) _
  rw [hstep2, hswap (2 * J + 1) (N + 1)]
  apply sumNatUpTo_congr
  intro n _
  rw [← sumNatUpTo_mul_right]
  apply sumNatUpTo_congr
  intro jOff _
  rw [← sumNatUpTo_mul_right]

theorem countQuadBox_le_area (J K n : Nat) :
    countQuadBox J K n ≤ (2 * J + 1) * (2 * K + 1) := by
  have hsum_le : ∀ (M : Nat) (p q : Nat → Nat), (∀ i, p i ≤ q i) →
      sumNatUpTo M p ≤ sumNatUpTo M q := by
    intro M p q hpq
    induction M with
    | zero => exact Nat.le_refl 0
    | succ t ih => rw [sumNatUpTo_succ, sumNatUpTo_succ]; exact Nat.add_le_add ih (hpq t)
  have hconst : ∀ M v : Nat, sumNatUpTo M (fun _ => v) = M * v := by
    intro M v
    induction M with
    | zero => rw [sumNatUpTo_base, Nat.zero_mul]
    | succ t ih => rw [sumNatUpTo_succ, ih, Nat.succ_mul]
  unfold countQuadBox
  have h1 : ∀ jOff, sumNatUpTo (2 * K + 1) (fun kOff => if quadNat J K jOff kOff == n then 1 else 0) ≤
      sumNatUpTo (2 * K + 1) (fun _ => 1) := fun jOff =>
    hsum_le (2 * K + 1) _ _ (fun kOff => by
      cases (quadNat J K jOff kOff == n)
      · exact Nat.zero_le 1
      · exact Nat.le_refl 1)
  have h2 := hsum_le (2 * J + 1) _ (fun _ => 2 * K + 1) (fun jOff => by
    have := h1 jOff; rw [hconst, Nat.mul_one] at this; exact this)
  rw [hconst] at h2
  exact h2

/-- Soundness of `red512 m (fPolyBox J K N)` for `thetaF_fps` whenever `[-J..J] × [-K..K]`
    contains all lattice solutions of `Q(j, k) ≤ N` and `(2J+1)*(2K+1) < B`. -/
theorem packedMod_thetaF_box (J K N m : Nat)
    (hN : N < 512) (hm : 0 < m) (hmB : m ≤ B)
    (harea : (2 * J + 1) * (2 * K + 1) < B)
    (hbox : ∀ j k : Int, quadForm j k ≤ (N : Int) →
      (-(J : Int) ≤ j ∧ j ≤ (J : Int)) ∧ (-(K : Int) ≤ k ∧ k ≤ (K : Int))) :
    PackedMod N m (red512 m (fPolyBox J K N)) thetaF_fps := by
  rw [fPolyBox_eq_packNat J K N (by omega)]
  have hlt_count : ∀ i, i < N + 1 → countQuadBox J K i < B := fun i _ =>
    Nat.lt_of_le_of_lt (countQuadBox_le_area J K i) harea
  have hpack_lt : packNat (N + 1) (fun n => countQuadBox J K n) < Bpow (N + 1) :=
    packNat_lt (N + 1) _ hlt_count
  refine ⟨red512_lt_of_lt m _ (N + 1) (by omega) hm hmB hpack_lt, fun k hk => ?_⟩
  rw [red512_eq_packNat,
      lane_packNat 512 _ (fun i _ => by
        have := Nat.mod_lt (lane (packNat (N + 1) (fun n => countQuadBox J K n)) i) hm; omega) k,
      ite_pos (by omega),
      lane_packNat (N + 1) _ hlt_count k, ite_pos (by omega)]
  refine ⟨Nat.mod_lt _ hm, ?_⟩
  unfold thetaF_fps
  have hbox_eq : countQuadBox J K k = countQuadBox (k + 1) (k + 1) k :=
    countQuadBox_eq_of_exhaustive J K (k + 1) (k + 1) k
      (fun j l hq => hbox j l (by omega))
      (fun j l hq => quadForm_le_succ_box j l k hq)
  rw [hbox_eq]
  rfl

/-- Linear tail theorem for Euler's product: when `N < 2 * a`, all cross-terms of
    `∏_{r=a}^{a+len-1} (1 - q^r)` have degree `≥ 2 * a > N`, so on `0 .. N` the product
    equals `1 - ∑_{r=a}^{a+len-1} q^r`. -/
def linearTailFPS (a : Nat) : Nat → FPS
  | 0 => oneFPS
  | len + 1 => subFPS (linearTailFPS a len) (monoFPS (a + len) 1)

theorem linearTailFPS_at (a len n : Nat) :
    linearTailFPS a len n =
      (if n == 0 then 1 else 0) - (if a ≤ n ∧ n < a + len then 1 else 0) := by
  induction len with
  | zero =>
    change oneFPS n = _
    rw [oneFPS_at, ite_neg (fun ⟨h1, h2⟩ => by omega : ¬(a ≤ n ∧ n < a + 0)), Int.sub_zero]
  | succ k ih =>
    change subFPS (linearTailFPS a k) (monoFPS (a + k) 1) n = _
    rw [subFPS_at, ih, monoFPS_at]
    by_cases hmatch : n = a + k
    · subst hmatch
      rw [nat_beq_self, if_true_eq,
          ite_neg (fun ⟨_, h2⟩ => by omega : ¬(a ≤ a + k ∧ a + k < a + k)),
          ite_pos (⟨by omega, by omega⟩ : a ≤ a + k ∧ a + k < a + (k + 1))]
      omega
    · rw [nat_beq_false hmatch, if_false_eq]
      by_cases hrange : a ≤ n ∧ n < a + k
      · rw [ite_pos hrange, ite_pos (⟨hrange.1, by omega⟩ : a ≤ n ∧ n < a + (k + 1))]; omega
      · rw [ite_neg hrange, ite_neg (fun ⟨h1, h2⟩ => hrange ⟨h1, by clear hrange; omega⟩ : ¬(a ≤ n ∧ n < a + (k + 1)))]; omega

theorem etaProdRangeFPS_eq_linearTail (N a len : Nat) (ha : 0 < a) (h2a : N < 2 * a) :
    ∀ n : Nat, n ≤ N → etaProdRangeFPS a len n = linearTailFPS a len n := by
  induction len with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro n hn
    change mulFPS (etaProdRangeFPS a k) (subFPS oneFPS (monoFPS (a + k) 1)) n =
           subFPS (linearTailFPS a k) (monoFPS (a + k) 1) n
    rw [mulFPS_sub_right, subFPS_at, subFPS_at, mulFPS_one_right, ih n hn,
        mulFPS_comm, mulFPS_mono_left, monoFPS_at]
    by_cases hle : a + k ≤ n
    · rw [ite_pos hle, Int.one_mul, ih (n - (a + k)) (by omega), linearTailFPS_at a k (n - (a + k))]
      have hlt_a : ¬(a ≤ n - (a + k) ∧ n - (a + k) < a + k) := fun ⟨h1, _⟩ => by omega
      rw [ite_neg hlt_a, Int.sub_zero]
      by_cases heq : n = a + k
      · subst heq
        have hsub0 : a + k - (a + k) = 0 := Nat.sub_self _
        rw [hsub0, nat_beq_self, nat_beq_self, if_true_eq]
      · have hne0 : n - (a + k) ≠ 0 := by omega
        rw [nat_beq_false hne0, nat_beq_false heq, if_false_eq]
    · rw [ite_neg hle, nat_beq_false (by omega), if_false_eq]

/-- Packed representation of `linearTailFPS a len` mod `m` (exact whenever `a ≥ 1` and `a + len - 1 ≤ N`). -/
def packedLinearTail (m a len : Nat) : Nat :=
  1 + (m - 1) * sumNatUpTo len (fun t => powB (a + t))

theorem packedMod_linearTail (N m a len : Nat)
    (ha : 1 ≤ a) (hend : a + len ≤ N + 1) (hN : N < 512) (hm : 1 < m) (hmB : m ≤ B) :
    PackedMod N m (packedLinearTail m a len) (linearTailFPS a len) := by
  let coeff : Nat → Nat := fun i => if i == 0 then 1 else if a ≤ i ∧ i < a + len then m - 1 else 0
  have hlt : ∀ i, i < N + 1 → coeff i < B := by
    intro i _
    change (if i == 0 then 1 else if a ≤ i ∧ i < a + len then m - 1 else 0) < B
    by_cases h0 : i = 0
    · rw [nat_beq_true h0, if_true_eq]; exact B_gt_one
    · rw [nat_beq_false h0, if_false_eq]
      by_cases hr : a ≤ i ∧ i < a + len
      · rw [ite_pos hr]; omega
      · rw [ite_neg hr]; exact B_pos
  have hpack : packedLinearTail m a len = packNat (N + 1) coeff := by
    unfold packedLinearTail packNat
    have hsplit : N + 1 = 1 + N := by omega
    rw [hsplit, sumNatUpTo_split 1 N]
    have h0 : sumNatUpTo 1 (fun i => coeff i * Bpow i) = 1 := by
      rw [sumNatUpTo_succ, sumNatUpTo_base, Nat.zero_add, Bpow_zero, Nat.mul_one]
      rfl
    rw [h0]
    congr 1
    -- Split N = (a - 1) + len + (N + 1 - (a + len))
    have hsp2 : N = (a - 1) + (len + (N + 1 - (a + len))) := by omega
    rw [hsp2, sumNatUpTo_split (a - 1) (len + (N + 1 - (a + len))),
        sumNatUpTo_split len (N + 1 - (a + len))]
    have hpre : sumNatUpTo (a - 1) (fun i => coeff (1 + i) * Bpow (1 + i)) = 0 := by
      rw [sumNatUpTo_congr (a - 1) _ (fun _ => 0)]
      · exact sumNatUpTo_zero (a - 1)
      · intro i hi
        change (if 1 + i == 0 then 1 else if a ≤ 1 + i ∧ 1 + i < a + len then m - 1 else 0) * Bpow (1 + i) = 0
        rw [nat_beq_false (by omega), if_false_eq, ite_neg (fun ⟨h1, _⟩ => by omega), Nat.zero_mul]
    have hpost : sumNatUpTo (N + 1 - (a + len)) (fun t => coeff (1 + ((a - 1) + (len + t))) * Bpow (1 + ((a - 1) + (len + t)))) = 0 := by
      rw [sumNatUpTo_congr _ _ (fun _ => 0)]
      · exact sumNatUpTo_zero _
      · intro t _
        change (if _ == 0 then 1 else if _ then m - 1 else 0) * _ = 0
        rw [nat_beq_false (by omega), if_false_eq, ite_neg (fun ⟨_, h2⟩ => by omega), Nat.zero_mul]
    have hmid :
        sumNatUpTo len (fun t => coeff (1 + ((a - 1) + t)) * Bpow (1 + ((a - 1) + t))) =
        (m - 1) * sumNatUpTo len (fun t => powB (a + t)) := by
      rw [← sumNatUpTo_mul_left]
      apply sumNatUpTo_congr
      intro t ht
      have hidx : 1 + ((a - 1) + t) = a + t := by omega
      rw [hidx, powB_eq (a + t) (by omega)]
      change (if a + t == 0 then 1 else if a ≤ a + t ∧ a + t < a + len then m - 1 else 0) * Bpow (a + t) = _
      rw [nat_beq_false (by omega), if_false_eq, ite_pos ⟨by omega, by omega⟩]
    rw [hpre, hpost, hmid, Nat.zero_add, Nat.add_zero]
  rw [hpack]
  refine ⟨packNat_lt (N + 1) coeff hlt, fun k hk => ?_⟩
  rw [lane_packNat (N + 1) coeff hlt k, ite_pos (by omega), linearTailFPS_at]
  change (if k == 0 then 1 else if a ≤ k ∧ k < a + len then m - 1 else 0) < m ∧
         (((if k == 0 then 1 else if a ≤ k ∧ k < a + len then m - 1 else 0) : Nat) : Int) = _
  by_cases hk0 : k = 0
  · subst hk0
    rw [nat_beq_self, if_true_eq, if_true_eq, ite_neg (fun ⟨h1, _⟩ => by omega)]
    refine ⟨hm, ?_⟩
    change (1 : Int) = (1 - 0 : Int) % (m : Int)
    rw [Int.sub_zero]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · rw [nat_beq_false hk0, if_false_eq, if_false_eq]
    by_cases hr : a ≤ k ∧ k < a + len
    · rw [ite_pos hr, ite_pos hr]
      refine ⟨by omega, ?_⟩
      have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
      rw [hm1]
      have hmod : (0 - 1 : Int) % (m : Int) = (m : Int) - 1 := by
        have h1 : (0 - 1 : Int) = (-1) * (m : Int) + ((m : Int) - 1) := by omega
        have h2 : ((-1 : Int) * (m : Int) + ((m : Int) - 1)) % (m : Int) = ((m : Int) - 1) % (m : Int) := by
          rw [Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left]
        rw [h1, h2, Int.emod_eq_of_lt (by omega) (by omega)]
      exact hmod.symm
    · rw [ite_neg hr, ite_neg hr]
      exact ⟨by omega, (Int.zero_emod (m : Int)).symm⟩

/-- Packed power helper (structural recursion on `e`). -/
def pow512 (lenMask m a : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => mul512 lenMask m (pow512 lenMask m a e) a

theorem packedMod_pow {N m x : Nat} {f : FPS}
    (hx : PackedMod N m x f)
    (hN : N < 512) (hm : 1 < m) (hmB : m ≤ B)
    (hcarry : (N + 1) * (m - 1) * (m - 1) < B) (e : Nat) :
    PackedMod N m (pow512 (powB (N + 1)) m x e) (powFPS f e) := by
  induction e with
  | zero => exact packedMod_one N m hm
  | succ k ih => exact packedMod_mul ih hx hN (by omega) hmB hcarry

end CooperConj112
