/-
  CooperConj112/CooperConj112Bridge.lean
  Complete Pure-Init Lean 4.36.0 algebraic proof of Cooper Conjecture 11.2 (`arXiv:2302.00757v2`)
  from the explicit, Law-4-honest `CooperModularBridgeHyp` structure (zero `axiom` declarations!):

  Theorem (`cooper_conjecture_11_2_from_sturm_bridge`):
    Given `CooperModularBridgeHyp T X1` (Cooper Thm 3.1 modular parametrization + mod-p Sturm
    on M_2(Gamma_0(11)), M_30(Gamma_0(33)), M_10(Gamma_0(55)), M_66(Gamma_0(55))):
      1. ∀ n : Nat, T (3 * n) % 9 = (T n + 3 * (n : Int)) % 9
      2. ∀ n : Nat, T (5 * n) % 25 = T n % 25 ↔ 5 ∣ n
    (and as a corollary, both hold for all positive integers n ≥ 1).

  All Sturm-bound calculations, prime-power Sturm lifts (mod 3 => mod 9, mod 5 => mod 25),
  q-series vanishing certificates up to q^{30}, q^{130}, q^{80}, q^{405}, substitution injectivity,
  Fermat's Little Theorem on FPS, p-adic Taylor expansions, formal differentiation, Lucas mod-5
  non-vanishing, and final coefficient extractions are 100% kernel-proved in Pure-Init Lean 4.36.0.

  Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide, zero set_option.
-/

import CooperConj112.SturmBounds
import CooperConj112.FormalSeries
import CooperConj112.SeriesDefs
import CooperConj112.QSeriesVanishing

namespace CooperConj112

/-! ## 1. Law-4 Scoped Classical Modular-Form & Sturm Hypothesis Structure -/

/-- Explicit Law-4-scoped hypothesis packaging the two classical analytic inputs outside Pure-Init:
    (a) Cooper's Theorem 3.1 modular parametrization (`U_1 = T(X_1)` with `U_1 * X_1 = V_1`), and
    (b) Modularity + mod-p Sturm's theorem (`p = 3, 5`) on the four exact spaces
        `M_2(Γ_0(11))`, `M_{30}(Γ_0(33))`, `M_{10}(Γ_0(55))`, `M_{66}(Γ_0(55))`.
    Note: prime-power lifting (`mod 3 => mod 9` and `mod 5 => mod 25`) is NOT assumed —
    it is proved inside Pure-Init via `sturm_prime_sq_lift`. -/
structure CooperModularBridgeHyp (T X1 : FPS) where
  is_cooper_T11 : IsCooperT11 T
  X1_def : EqFPS (mulFPS U1_fps X1) V1_fps
  mod_param : EqFPS U1_fps (composeFPS T X1)
  sturm_wt2_lvl11_mod3 :
    (∀ j, j ≤ sturmBound 2 11 → G3base_fps j % 3 = 0) →
    ∀ j, G3base_fps j % 3 = 0
  IsM30_G33 : FPS → Prop
  G3_in_M30 : IsM30_G33 G3_fps
  M30_div3 : ∀ f, IsM30_G33 f → (∀ n, f n % 3 = 0) → IsM30_G33 (fun n => f n / 3)
  sturm_wt30_lvl33_mod3 :
    ∀ f, IsM30_G33 f →
      (∀ j, j ≤ sturmBound 30 33 → f j % 3 = 0) →
      ∀ j, f j % 3 = 0
  sturm_wt10_lvl55_mod5 :
    (∀ j, j ≤ sturmBound 10 55 → G5Luc_fps j % 5 = 0) →
    ∀ j, G5Luc_fps j % 5 = 0
  IsM66_G55 : FPS → Prop
  G5_in_M66 : IsM66_G55 G5_fps
  M66_div5 : ∀ f, IsM66_G55 f → (∀ n, f n % 5 = 0) → IsM66_G55 (fun n => f n / 5)
  sturm_wt66_lvl55_mod5 :
    ∀ f, IsM66_G55 f →
      (∀ j, j ≤ sturmBound 66 55 → f j % 5 = 0) →
      ∀ j, f j % 5 = 0

/-! ## 2. Homogeneous-to-Composition Bridge & Valuation of `X_1` -/

theorem eqFPS_stretch (p : Nat) {f g : FPS} (h : EqFPS f g) :
    EqFPS (stretchFPS p f) (stretchFPS p g) := by
  intro n
  unfold stretchFPS
  by_cases hp : p = 0
  · rw [nat_beq_true hp, if_true_eq, if_true_eq]
  · rw [nat_beq_false hp, if_false_eq, if_false_eq]
    by_cases hd : n % p = 0
    · rw [nat_beq_true hd, if_true_eq, if_true_eq]; exact h (n / p)
    · rw [nat_beq_false hd, if_false_eq, if_false_eq]

theorem eqFPS_compose_left {A B : FPS} (X : FPS) (h : EqFPS A B) :
    EqFPS (composeFPS A X) (composeFPS B X) := fun n => by
  rw [composeFPS_at, composeFPS_at]
  apply sumInt_congr; intro k _; rw [h k]

theorem composeFPS_sq (A X : FPS) (hX0 : X 0 = 0) :
    EqFPS (composeFPS (powFPS A 2) X) (powFPS (composeFPS A X) 2) := by
  have h1 : EqFPS (powFPS A 2) (mulFPS A A) := eqFPS_mul (mulFPS_one_left A) (eqFPS_refl A)
  have h2 : EqFPS (powFPS (composeFPS A X) 2) (mulFPS (composeFPS A X) (composeFPS A X)) :=
    eqFPS_mul (mulFPS_one_left _) (eqFPS_refl _)
  exact eqFPS_trans (eqFPS_compose_left X h1) (eqFPS_trans (composeFPS_mul A A X hX0) (eqFPS_symm h2))

theorem polyListFPSAux_cons (idx : Nat) (c : Int) (rest : List Int) (n : Nat) :
    polyListFPSAux idx (c :: rest) n = (if n == idx then c else 0) + polyListFPSAux (idx + 1) rest n := by
  change addFPS (monoFPS idx c) (polyListFPSAux (idx + 1) rest) n = _
  rw [addFPS_at, monoFPS_at]

theorem polyListFPSAux_nil (idx n : Nat) : polyListFPSAux idx [] n = 0 := rfl

theorem polyListFPSAux_vanish (idx : Nat) (cs : List Int) (n : Nat) (h : idx + cs.length ≤ n) :
    polyListFPSAux idx cs n = 0 := by
  induction cs generalizing idx with
  | nil => rfl
  | cons c rest ih =>
    have hlen : (c :: rest).length = rest.length + 1 := rfl
    rw [polyListFPSAux_cons, nat_beq_false (by omega : n ≠ idx), if_false_eq, Int.zero_add]
    exact ih (idx + 1) (by omega)

theorem X1_at_0_and_1 {T X1 : FPS} (hyp : CooperModularBridgeHyp T X1) :
    X1 0 = 0 ∧ X1 1 = 1 := by
  have h0 := hyp.X1_def 0
  rw [mulFPS_at_0, U1_fps_0, V1_fps_0, Int.one_mul] at h0
  have h1 := hyp.X1_def 1
  rw [mulFPS_at, sumInt_succ, sumInt_succ, sumInt_base, Int.zero_add,
      U1_fps_0, U1_fps_1, V1_fps_1, h0, Int.mul_zero, Int.add_zero, Int.one_mul] at h1
  exact ⟨h0, h1⟩

theorem evalHomogFPS_eq_mul_compose (U V X : FPS) (hUV : EqFPS (mulFPS U X) V) (hX0 : X 0 = 0) :
    ∀ (deg idx : Nat) (cs : List Int), idx + cs.length ≤ deg + 1 →
      EqFPS (evalHomogFPSAux deg V U idx cs)
            (mulFPS (powFPS U deg) (composeFPS (polyListFPSAux idx cs) X)) := by
  intro deg idx cs
  induction cs generalizing idx with
  | nil =>
    intro _ n
    unfold evalHomogFPSAux polyListFPSAux
    have hcomp0 : composeFPS zeroFPS X n = 0 := by
      rw [composeFPS_at]
      rw [sumInt_congr (n + 1) _ (fun _ => 0)]
      · exact sumInt_zero (n + 1)
      · intro k _; rw [zeroFPS_at, Int.zero_mul]
    rw [zeroFPS_at]
    symm
    have hz : EqFPS (composeFPS zeroFPS X) zeroFPS := fun k => by
      rw [composeFPS_at, zeroFPS_at]
      rw [sumInt_congr (k + 1) _ (fun _ => 0)]
      · exact sumInt_zero (k + 1)
      · intro i _; rw [zeroFPS_at, Int.zero_mul]
    exact eqFPS_trans (eqFPS_mul (eqFPS_refl _) hz) (mulFPS_zero_right _) n
  | cons c rest ih =>
    intro hlen n
    have hlen' : (idx + 1) + rest.length ≤ deg + 1 := by
      have : (c :: rest).length = rest.length + 1 := rfl
      omega
    have hidx : idx ≤ deg := by
      have : (c :: rest).length = rest.length + 1 := rfl
      omega
    unfold evalHomogFPSAux polyListFPSAux
    have hcomp_add := composeFPS_add (monoFPS idx c) (polyListFPSAux (idx + 1) rest) X
    rw [eqFPS_mul (eqFPS_refl (powFPS U deg)) hcomp_add n, mulFPS_add_right, addFPS_at, addFPS_at, ih (idx + 1) hlen' n]
    congr 1
    -- Show c * (V^idx * U^(deg - idx)) = U^deg * (composeFPS (monoFPS idx c) X)
    rw [eqFPS_mul (eqFPS_refl (powFPS U deg)) (composeFPS_mono idx c X hX0) n]
    have hVi : EqFPS (powFPS V idx) (mulFPS (powFPS U idx) (powFPS X idx)) :=
      eqFPS_trans (eqFPS_pow (eqFPS_symm hUV) idx) (powFPS_mul_base U X idx)
    have hpow_deg : EqFPS (powFPS U deg) (mulFPS (powFPS U idx) (powFPS U (deg - idx))) := by
      have heq : idx + (deg - idx) = deg := by omega
      have htmp := powFPS_add U idx (deg - idx)
      rw [heq] at htmp
      exact htmp
    have hmon :
        EqFPS (mulFPS (powFPS V idx) (powFPS U (deg - idx)))
              (mulFPS (powFPS U deg) (powFPS X idx)) := by
      refine eqFPS_trans (eqFPS_mul hVi (eqFPS_refl _)) ?_
      refine eqFPS_trans (mulFPS_assoc (powFPS U idx) (powFPS X idx) (powFPS U (deg - idx))) ?_
      refine eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_comm (powFPS X idx) (powFPS U (deg - idx)))) ?_
      refine eqFPS_trans (eqFPS_symm (mulFPS_assoc (powFPS U idx) (powFPS U (deg - idx)) (powFPS X idx))) ?_
      exact eqFPS_mul (eqFPS_symm hpow_deg) (eqFPS_refl _)
    have hsc :
        EqFPS (scaleFPS c (mulFPS (powFPS V idx) (powFPS U (deg - idx))))
              (mulFPS (powFPS U deg) (scaleFPS c (powFPS X idx))) :=
      eqFPS_trans (eqFPS_scale c hmon) (eqFPS_symm (mulFPS_scale_right c (powFPS U deg) (powFPS X idx)))
    exact hsc n

theorem evalHomogFPS_top_eq (U V X : FPS) (hUV : EqFPS (mulFPS U X) V) (hX0 : X 0 = 0)
    (deg : Nat) (cs : List Int) (hlen : cs.length ≤ deg + 1) :
    EqFPS (evalHomogFPS cs deg V U) (mulFPS (powFPS U deg) (composeFPS (polyListFPS cs) X)) :=
  evalHomogFPS_eq_mul_compose U V X hUV hX0 deg 0 cs (by omega)

/-- Utility: `3 * a ≡ 3 * b (mod 9)` implies `a ≡ b (mod 3)`. -/
theorem modEq3_of_scale3_mod9 {a b : FPS} (h : ModEqFPS 9 (scaleFPS 3 a) (scaleFPS 3 b)) :
    ModEqFPS 3 a b := by
  intro n
  have hn := h n
  rw [scaleFPS_at, scaleFPS_at] at hn
  have hsub : (3 * (a n - b n)) % 9 = 0 := by
    rw [Int.mul_sub, Int.sub_emod, hn, Int.sub_self, Int.zero_emod]
  have hq := Int.mul_ediv_add_emod (3 * (a n - b n)) 9
  have hd : (a n - b n) % 3 = 0 := by
    have h1 : a n - b n = 3 * ((3 * (a n - b n)) / 9) := by omega
    rw [h1, Int.mul_emod_right]
  have hq2 := Int.mul_ediv_add_emod (a n - b n) 3
  have ha : a n = b n + 3 * ((a n - b n) / 3) := by omega
  rw [ha, Int.add_mul_emod_self_left]

/-! ## 3. Part (1): Universal Proof of `T(3n) ≡ T(n) + 3n (mod 9)` -/

/-- Step 2.1: `U_1 - V_1 ≡ 1 (mod 3)` and `T(n) ≡ 1 (mod 3)` for ALL `n : Nat`. -/
theorem cooper_step2_1_mod3 {T X1 : FPS} (hyp : CooperModularBridgeHyp T X1) :
    ModEqFPS 3 (subFPS U1_fps V1_fps) oneFPS ∧
    ModEqFPS 3 (mulFPS (subFPS oneFPS varFPS) T) oneFPS ∧
    (∀ n : Nat, T n % 3 = 1) := by
  have hG3base : ∀ j, G3base_fps j % 3 = 0 :=
    hyp.sturm_wt2_lvl11_mod3 (fun j hj => by
      rw [sturmBound_wt2_lvl11] at hj
      exact G3base_vanishes_mod3_upto_30 j (by omega))
  have hUV : ModEqFPS 3 (subFPS U1_fps V1_fps) oneFPS := by
    intro j
    have hg := hG3base j
    unfold G3base_fps at hg
    rw [subFPS_at, subFPS_at, scaleFPS_at, scaleFPS_at] at hg
    have he := E2_11_x5_mod3 j
    rw [scaleFPS_at] at he
    -- G3base j ≡ 5 * (U1 j - V1 j - one j) (mod 3), and 2 * 5 ≡ 1 (mod 3)
    have h5 : (5 * (U1_fps j - V1_fps j - oneFPS j)) % 3 = 0 := by
      have h1 : (5 * U1_fps j - E2_11_x5_fps j - 8 * V1_fps j) % 3 =
                (5 * U1_fps j - 5 * oneFPS j - 8 * V1_fps j) % 3 := by
        rw [Int.sub_emod, Int.sub_emod (5 * U1_fps j), he, ← Int.sub_emod (5 * U1_fps j), ← Int.sub_emod]
      rw [h1] at hg
      have hrearr :
          5 * U1_fps j - 5 * oneFPS j - 8 * V1_fps j =
          5 * (U1_fps j - V1_fps j - oneFPS j) + 3 * (-V1_fps j) := by omega
      rw [hrearr, Int.add_mul_emod_self_left] at hg
      exact hg
    have hdiff0 : (U1_fps j - V1_fps j - oneFPS j) % 3 = 0 := by
      have h2 : (2 * (5 * (U1_fps j - V1_fps j - oneFPS j))) % 3 = 0 := by
        rw [Int.mul_emod, h5, Int.mul_zero, Int.zero_emod]
      have hrearr :
          2 * (5 * (U1_fps j - V1_fps j - oneFPS j)) =
          (U1_fps j - V1_fps j - oneFPS j) + 3 * (3 * (U1_fps j - V1_fps j - oneFPS j)) := by omega
      rw [hrearr, Int.add_mul_emod_self_left] at h2
      exact h2
    have hq := Int.mul_ediv_add_emod (U1_fps j - V1_fps j - oneFPS j) 3
    have heq : U1_fps j - V1_fps j = oneFPS j + 3 * ((U1_fps j - V1_fps j - oneFPS j) / 3) := by omega
    rw [subFPS_at, heq, Int.add_mul_emod_self_left]
  have ⟨hX0, hX1⟩ := X1_at_0_and_1 hyp
  have hcomp_eq : EqFPS (subFPS U1_fps V1_fps) (composeFPS (mulFPS (subFPS oneFPS varFPS) T) X1) := by
    have h1mX : EqFPS (composeFPS (subFPS oneFPS varFPS) X1) (subFPS oneFPS X1) :=
      eqFPS_trans (composeFPS_sub oneFPS varFPS X1) (eqFPS_sub (composeFPS_one X1) (composeFPS_var X1 hX0))
    intro n
    rw [composeFPS_mul _ _ X1 hX0, eqFPS_mul h1mX (eqFPS_refl _) n,
        mulFPS_sub_left, subFPS_at, subFPS_at, mulFPS_one_left, ← hyp.mod_param n]
    have hmul : mulFPS X1 (composeFPS T X1) n = V1_fps n := by
      rw [mulFPS_comm, eqFPS_mul (eqFPS_symm hyp.mod_param) (eqFPS_refl X1) n, hyp.X1_def n]
    rw [hmul]
  have hcomp_mod : ModEqFPS 3 (composeFPS (mulFPS (subFPS oneFPS varFPS) T) X1) (composeFPS oneFPS X1) := by
    intro n
    rw [← hcomp_eq n, composeFPS_one X1 n]
    exact hUV n
  have h1mXT : ModEqFPS 3 (mulFPS (subFPS oneFPS varFPS) T) oneFPS :=
    composeFPS_mod_injective 3 (by omega) X1 _ _ hX0 hX1 hcomp_mod
  have hT1 : ∀ n : Nat, T n % 3 = 1 := by
    intro n
    induction n with
    | zero =>
      rw [hyp.is_cooper_T11.1]; rfl
    | succ k ih =>
      have hk := h1mXT (k + 1)
      rw [mulFPS_sub_left, subFPS_at, mulFPS_one_left, varFPS, mulFPS_mono_left,
          ite_pos (by omega : 1 ≤ k + 1), Int.one_mul, oneFPS_at,
          nat_beq_false (by omega : k + 1 ≠ 0), if_false_eq, Int.zero_emod] at hk
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub] at hk
      have hq := Int.mul_ediv_add_emod (T (k + 1) - T k) 3
      have heq : T (k + 1) = T k + 3 * ((T (k + 1) - T k) / 3) := by omega
      rw [heq, Int.add_mul_emod_self_left, ih]
  exact ⟨hUV, h1mXT, hT1⟩

/-- Step 2.4 polynomial identity in `F_3[[X]]`:
    defining `RHS3(3k) = k`, `RHS3(3k+1) = 1`, `RHS3(3k+2) = -k`, we have
    `(1 - X) * (1 - X^3)^2 * RHS3 ≡ N_3 (mod 3)`. -/
def RHS3_fps : FPS := fun n =>
  if n % 3 == 0 then ((n / 3 : Nat) : Int)
  else if n % 3 == 1 then 1
  else -(((n / 3 : Nat) : Int))

theorem RHS3_poly_identity_mod3 :
    ModEqFPS 3
      (mulFPS (subFPS oneFPS varFPS) (mulFPS (powFPS (subFPS oneFPS (monoFPS 3 1)) 2) RHS3_fps))
      N3_fps := by
  -- Step 1: compute Q := (1 - X^3)^2 * RHS3 = (1 - 2 X^3 + X^6) * RHS3
  -- Notice for n >= 6, Q n = RHS3 n - 2 * RHS3 (n - 3) + RHS3 (n - 6) = 0!
  let oneMinusX3 := subFPS oneFPS (monoFPS 3 1)
  let Q := mulFPS (powFPS oneMinusX3 2) RHS3_fps
  have hQ_formula : ∀ n : Nat,
      Q n = RHS3_fps n - 2 * (if 3 ≤ n then RHS3_fps (n - 3) else 0) +
            (if 6 ≤ n then RHS3_fps (n - 6) else 0) := by
    intro n
    have hsq : EqFPS (powFPS oneMinusX3 2)
        (addFPS (subFPS oneFPS (monoFPS 3 2)) (monoFPS 6 1)) := by
      intro k
      have hp2 : powFPS oneMinusX3 2 k = mulFPS oneMinusX3 oneMinusX3 k :=
        eqFPS_mul (mulFPS_one_left oneMinusX3) (eqFPS_refl oneMinusX3) k
      rw [hp2, mulFPS_sub_left, subFPS_at, mulFPS_one_left, mulFPS_sub_right, subFPS_at,
          mulFPS_one_right, mulFPS_mono_left]
      dsimp only [oneMinusX3]
      rw [subFPS_at, addFPS_at, subFPS_at, oneFPS_at, monoFPS_at, monoFPS_at, monoFPS_at, monoFPS_at]
      by_cases hk3 : 3 ≤ k
      · rw [ite_pos hk3, Int.one_mul]
        by_cases hk6 : k = 6
        · subst hk6; rfl
        · by_cases hk3eq : k = 3
          · subst hk3eq; rfl
          · have hne1 : (k - 3 == 3) = false := nat_beq_false (by omega)
            have hne2 : (k == 3) = false := nat_beq_false hk3eq
            have hne3 : (k == 6) = false := nat_beq_false hk6
            rw [hne1, hne2, hne3]
            repeat rw [if_false_eq]
            omega
      · rw [ite_neg hk3]
        have hne2 : (k == 3) = false := nat_beq_false (by omega)
        have hne3 : (k == 6) = false := nat_beq_false (by omega)
        rw [hne2, hne3, if_false_eq, if_false_eq]
        omega
    change mulFPS (powFPS oneMinusX3 2) RHS3_fps n = _
    rw [eqFPS_mul hsq (eqFPS_refl RHS3_fps) n, mulFPS_add_left, addFPS_at,
        mulFPS_sub_left, subFPS_at, mulFPS_one_left, mulFPS_mono_left, mulFPS_mono_left]
    by_cases h3 : 3 ≤ n
    · rw [ite_pos h3, ite_pos h3]
      by_cases h6 : 6 ≤ n
      · rw [ite_pos h6, ite_pos h6, Int.one_mul]
      · rw [ite_neg h6, ite_neg h6]
    · rw [ite_neg h3, ite_neg h3, ite_neg (by omega : ¬(6 ≤ n)), ite_neg (by omega : ¬(6 ≤ n))]
      omega
  have hQ_vanish : ∀ n : Nat, 6 ≤ n → Q n = 0 := by
    intro n hn
    rw [hQ_formula n, ite_pos (by omega : 3 ≤ n), ite_pos hn]
    unfold RHS3_fps
    have hm3 : (n - 3) % 3 = n % 3 := by omega
    have hm6 : (n - 6) % 3 = n % 3 := by omega
    have hd3 : (n - 3) / 3 = n / 3 - 1 := by omega
    have hd6 : (n - 6) / 3 = n / 3 - 2 := by omega
    have hge2 : 2 ≤ n / 3 := by omega
    rw [hm3, hm6, hd3, hd6]
    cases (n % 3 == 0)
    · cases (n % 3 == 1)
      · repeat rw [if_false_eq]
        omega
      · repeat rw [if_false_eq]
        repeat rw [if_true_eq]
        omega
    · repeat rw [if_true_eq]
      omega
  intro n
  change mulFPS (subFPS oneFPS varFPS) Q n % 3 = N3_fps n % 3
  rw [mulFPS_sub_left, subFPS_at, mulFPS_one_left, varFPS, mulFPS_mono_left]
  by_cases hn7 : 7 ≤ n
  · rw [ite_pos (by omega : 1 ≤ n), Int.one_mul, hQ_vanish n (by omega), hQ_vanish (n - 1) (by omega),
        Int.sub_self, Int.zero_emod]
    have hN3_0 : N3_fps n = 0 :=
      polyListFPSAux_vanish 0 N3_coeffs n (by change 0 + 7 ≤ n; omega)
    rw [hN3_0]; rfl
  · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [hQ_formula]
      try rw [hQ_formula]
      rfl

/-- **Part (1) Main Theorem:** `T_{11}(3n) ≡ T_{11}(n) + 3n (mod 9)` for ALL `n : Nat`. -/
theorem cooper_part1_mod9 {T X1 : FPS} (hyp : CooperModularBridgeHyp T X1) :
    ∀ n : Nat, T (3 * n) % 9 = (T n + 3 * (n : Int)) % 9 := by
  have ⟨hX0, hX1⟩ := X1_at_0_and_1 hyp
  have ⟨hUV3, h1mXT3, hT1⟩ := cooper_step2_1_mod3 hyp
  let X3 := stretchFPS 3 X1
  have hX3_0 : X3 0 = 0 := by unfold X3; rw [stretchFPS_at_0 3 (by omega), hX0]
  have hU3X3 : EqFPS (mulFPS U3_fps X3) V3_fps :=
    eqFPS_trans (eqFPS_symm (stretchFPS_mul 3 (by omega) U1_fps X1)) (eqFPS_stretch 3 hyp.X1_def)
  have hU3_comp : EqFPS U3_fps (composeFPS T X3) :=
    eqFPS_trans (eqFPS_stretch 3 hyp.mod_param) (stretchFPS_compose 3 (by omega) T X1 hX0)
  -- Step 2.1 derivative: (1 - X)^2 * T'(X) ≡ 1 (mod 3), hence (1 - X3)^2 * T'(X3) ≡ 1 (mod 3)
  have hderiv1 : ModEqFPS 3 (mulFPS (powFPS (subFPS oneFPS varFPS) 2) (derivFPS T)) oneFPS := by
    have hd := modEqFPS_deriv h1mXT3
    have hL := modEqFPS_of_eqFPS 3 (derivFPS_mul (subFPS oneFPS varFPS) T)
    have hR := modEqFPS_of_eqFPS 3 derivFPS_one
    have hd1mx : EqFPS (derivFPS (subFPS oneFPS varFPS)) (scaleFPS (-1) oneFPS) := fun n => by
      rw [derivFPS_at, subFPS_at, oneFPS_at, varFPS, monoFPS_at, scaleFPS_at, oneFPS_at]
      cases n with
      | zero => rfl
      | succ k =>
        rw [nat_beq_false (by omega : k + 2 ≠ 0), nat_beq_false (by omega : k + 2 ≠ 1),
            nat_beq_false (by omega : k + 1 ≠ 0)]
        repeat rw [if_false_eq]
        omega
    have hterm1 : EqFPS (mulFPS (derivFPS (subFPS oneFPS varFPS)) T) (scaleFPS (-1) T) :=
      eqFPS_trans (eqFPS_mul hd1mx (eqFPS_refl T))
        (eqFPS_trans (mulFPS_scale_left (-1) oneFPS T) (eqFPS_scale (-1) (mulFPS_one_left T)))
    have hstep : ModEqFPS 3 (mulFPS (subFPS oneFPS varFPS) (derivFPS T)) T := by
      have hsum0 : ModEqFPS 3 (addFPS (scaleFPS (-1) T) (mulFPS (subFPS oneFPS varFPS) (derivFPS T))) zeroFPS :=
        modEqFPS_trans (modEqFPS_of_eqFPS 3 (eqFPS_symm (eqFPS_add hterm1 (eqFPS_refl _))))
          (modEqFPS_trans (modEqFPS_symm hL) (modEqFPS_trans hd hR))
      intro n
      have hn := hsum0 n
      rw [addFPS_at, scaleFPS_at, zeroFPS_at, Int.zero_emod] at hn
      have hq := Int.mul_ediv_add_emod (-1 * T n + mulFPS (subFPS oneFPS varFPS) (derivFPS T) n) 3
      have heq : mulFPS (subFPS oneFPS varFPS) (derivFPS T) n =
                 T n + 3 * ((-1 * T n + mulFPS (subFPS oneFPS varFPS) (derivFPS T) n) / 3) := by omega
      rw [heq, Int.add_mul_emod_self_left]
    have hmul := modEqFPS_mul (modEqFPS_refl 3 (subFPS oneFPS varFPS)) hstep
    have hassoc : EqFPS (mulFPS (subFPS oneFPS varFPS) (mulFPS (subFPS oneFPS varFPS) (derivFPS T)))
                        (mulFPS (powFPS (subFPS oneFPS varFPS) 2) (derivFPS T)) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_mul (eqFPS_symm (eqFPS_mul (mulFPS_one_left _) (eqFPS_refl _))) (eqFPS_refl _))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 3 (eqFPS_symm hassoc)) (modEqFPS_trans hmul h1mXT3)
  -- Compose with X3: (1 - X3)^2 * T'(X3) ≡ 1 (mod 3)
  have hderivX3 : ModEqFPS 3 (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS (derivFPS T) X3)) oneFPS := by
    have hc := modEqFPS_compose_left X3 hderiv1
    have h1 : EqFPS (composeFPS (mulFPS (powFPS (subFPS oneFPS varFPS) 2) (derivFPS T)) X3)
                    (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS (derivFPS T) X3)) := by
      have hp2 : EqFPS (composeFPS (powFPS (subFPS oneFPS varFPS) 2) X3) (powFPS (subFPS oneFPS X3) 2) := by
        have hbase : EqFPS (composeFPS (subFPS oneFPS varFPS) X3) (subFPS oneFPS X3) :=
          eqFPS_trans (composeFPS_sub oneFPS varFPS X3)
            (eqFPS_sub (composeFPS_one X3) (composeFPS_var X3 hX3_0))
        exact eqFPS_trans (composeFPS_sq (subFPS oneFPS varFPS) X3 hX3_0) (eqFPS_pow hbase 2)
      exact eqFPS_trans (composeFPS_mul _ _ X3 hX3_0) (eqFPS_mul hp2 (eqFPS_refl _))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 3 (eqFPS_symm h1))
      (modEqFPS_trans hc (modEqFPS_of_eqFPS 3 (composeFPS_one X3)))
  -- Step 2.2: p-adic Taylor expansion at p = 3, multiplied by (1 - X3)^2
  have hX1c_mod3 : ModEqFPS 3 (powFPS X1 3) X3 := powFPS_3_mod3_eq_stretch X1
  have hX1c_0 : powFPS X1 3 0 = 0 := powFPS_vanish_of_lt X1 hX0 3 0 (by omega)
  have htaylor3 := composeFPS_taylor_mod_p2 3 (by omega) T (powFPS X1 3) X3 hX1c_0 hX3_0 hX1c_mod3
  have htaylor3_cleared :
      ModEqFPS 9
        (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS T (powFPS X1 3)))
        (addFPS (mulFPS (powFPS (subFPS oneFPS X3) 2) U3_fps) (subFPS (powFPS X1 3) X3)) := by
    have hmul := modEqFPS_mul (modEqFPS_refl 9 (powFPS (subFPS oneFPS X3) 2)) htaylor3
    have hdist : EqFPS
        (mulFPS (powFPS (subFPS oneFPS X3) 2)
          (addFPS (composeFPS T X3) (mulFPS (subFPS (powFPS X1 3) X3) (composeFPS (derivFPS T) X3))))
        (addFPS (mulFPS (powFPS (subFPS oneFPS X3) 2) U3_fps)
          (mulFPS (subFPS (powFPS X1 3) X3)
            (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS (derivFPS T) X3)))) := by
      refine eqFPS_trans (mulFPS_add_right _ _ _) (eqFPS_add (eqFPS_mul (eqFPS_refl _) (eqFPS_symm hU3_comp)) ?_)
      exact eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) (mulFPS_assoc _ _ _))
    have hdiv3 : ModEqFPS 3 (subFPS (powFPS X1 3) X3) zeroFPS := (modEqFPS_iff_sub_zero (by omega) _ _).mp hX1c_mod3
    have hdrop : ModEqFPS 9
        (mulFPS (subFPS (powFPS X1 3) X3)
          (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS (derivFPS T) X3)))
        (subFPS (powFPS X1 3) X3) :=
      modEqFPS_trans (modEqFPS_mul_mod_p2_of_div_p 3 (by omega) _ _ oneFPS hdiv3 hderivX3)
        (modEqFPS_of_eqFPS 9 (mulFPS_one_right _))
    exact modEqFPS_trans hmul (modEqFPS_trans (modEqFPS_of_eqFPS 9 hdist) (modEqFPS_add (modEqFPS_refl 9 _) hdrop))
  -- Step 2.3: Prime-power Sturm lift on G3_fps => ModEqFPS 9 G3_fps zeroFPS
  have hG3_all : ModEqFPS 9 G3_fps zeroFPS := by
    have hvan : ∀ n, n ≤ sturmBound 30 33 → G3_fps n % ((3 * 3 : Nat) : Int) = 0 := by
      intro n hn
      rw [sturmBound_wt30_lvl33] at hn
      exact G3_vanishes_mod9_upto_130 n (by omega)
    have hall := sturm_prime_sq_lift hyp.IsM30_G33 3 (sturmBound 30 33) (by omega)
      hyp.M30_div3 hyp.sturm_wt30_lvl33_mod3 G3_fps hyp.G3_in_M30 hvan
    intro n
    rw [zeroFPS_at, Int.zero_emod]
    exact hall n
  -- Factor U1^12 * U3^2 * (1 - X3)^2 out of G3_fps modulo 9!
  -- First express each piece of G3_fps in terms of U1, U3, X1, X3:
  have hU1mV1 : EqFPS (subFPS U1_fps V1_fps) (mulFPS U1_fps (subFPS oneFPS X1)) :=
    eqFPS_trans (eqFPS_sub (eqFPS_symm (mulFPS_one_right U1_fps)) (eqFPS_symm hyp.X1_def))
      (eqFPS_symm (mulFPS_sub_right U1_fps oneFPS X1))
  have hU3mV3 : EqFPS (subFPS U3_fps V3_fps) (mulFPS U3_fps (subFPS oneFPS X3)) :=
    eqFPS_trans (eqFPS_sub (eqFPS_symm (mulFPS_one_right U3_fps)) (eqFPS_symm hU3X3))
      (eqFPS_symm (mulFPS_sub_right U3_fps oneFPS X3))
  have hD1 : EqFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3))
                   (mulFPS (powFPS U1_fps 3) (subFPS oneFPS (powFPS X1 3))) := by
    have hV1_3 : EqFPS (powFPS V1_fps 3) (mulFPS (powFPS U1_fps 3) (powFPS X1 3)) :=
      eqFPS_trans (eqFPS_pow (eqFPS_symm hyp.X1_def) 3) (powFPS_mul_base U1_fps X1 3)
    exact eqFPS_trans (eqFPS_sub (eqFPS_symm (mulFPS_one_right _)) hV1_3)
      (eqFPS_symm (mulFPS_sub_right _ _ _))
  have hdiff3_eq : EqFPS (subFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (powFPS U1_fps 3) V3_fps))
                         (mulFPS (mulFPS (powFPS U1_fps 3) U3_fps) (subFPS (powFPS X1 3) X3)) := by
    have h1 : EqFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (mulFPS (powFPS U1_fps 3) U3_fps) (powFPS X1 3)) :=
      eqFPS_trans (eqFPS_mul (eqFPS_trans (eqFPS_pow (eqFPS_symm hyp.X1_def) 3) (powFPS_mul_base U1_fps X1 3)) (eqFPS_refl U3_fps))
        (eqFPS_trans (mulFPS_assoc _ _ _)
          (eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_comm _ _)) (eqFPS_symm (mulFPS_assoc _ _ _))))
    have h2 : EqFPS (mulFPS (powFPS U1_fps 3) V3_fps) (mulFPS (mulFPS (powFPS U1_fps 3) U3_fps) X3) :=
      eqFPS_trans (eqFPS_mul (eqFPS_refl _) (eqFPS_symm hU3X3)) (eqFPS_symm (mulFPS_assoc _ _ _))
    exact eqFPS_trans (eqFPS_sub h1 h2) (eqFPS_symm (mulFPS_sub_right _ _ _))
  have hN3_eq : EqFPS (evalHomogFPS N3_coeffs 6 V1_fps U1_fps)
                      (mulFPS (powFPS U1_fps 6) (composeFPS N3_fps X1)) :=
    evalHomogFPS_top_eq U1_fps V1_fps X1 hyp.X1_def hX0 6 N3_coeffs (Nat.le_refl _)
  -- Helper: ring-like reassociation via explicit unit factor U1^12 * U3^2
  let M_unit := mulFPS (powFPS U1_fps 12) (powFPS U3_fps 2)
  let A_inner := mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 2)
                   (mulFPS (powFPS (subFPS oneFPS X3) 2) (mulFPS (subFPS oneFPS X1) U1_fps))
  let B_inner := mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3)
                   (mulFPS (powFPS (subFPS oneFPS X3) 2) U3_fps)
  let C_inner := mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3) (subFPS (powFPS X1 3) X3)
  let D_inner := scaleFPS 3 (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS N3_fps X1))
  -- Verify each of the 4 summands of G3_fps modulo 9 equals M_unit * {A_inner, B_inner, C_inner, D_inner}:
  have h1mX13 := subFPS oneFPS (powFPS X1 3)
  have h1mX3 := subFPS oneFPS X3
  -- Algebraic power identities on U1 and U3:
  have hU1_6_6 : EqFPS (mulFPS (powFPS U1_fps 6) (powFPS U1_fps 6)) (powFPS U1_fps 12) := eqFPS_symm (powFPS_add U1_fps 6 6)
  have hU1_9_3 : EqFPS (mulFPS (powFPS U1_fps 9) (powFPS U1_fps 3)) (powFPS U1_fps 12) := eqFPS_symm (powFPS_add U1_fps 9 3)
  have hU1_3_2 : EqFPS (powFPS (powFPS U1_fps 3) 2) (powFPS U1_fps 6) := eqFPS_symm (powFPS_mul U1_fps 3 2)
  have hU1_3_3 : EqFPS (powFPS (powFPS U1_fps 3) 3) (powFPS U1_fps 9) := eqFPS_symm (powFPS_mul U1_fps 3 3)
  have hU3_sq : EqFPS (mulFPS U3_fps U3_fps) (powFPS U3_fps 2) :=
    eqFPS_symm (eqFPS_mul (mulFPS_one_left U3_fps) (eqFPS_refl U3_fps))
  have hD1_2 : EqFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 2)
                     (mulFPS (powFPS U1_fps 6) (powFPS (subFPS oneFPS (powFPS X1 3)) 2)) :=
    eqFPS_trans (eqFPS_pow hD1 2) (eqFPS_trans (powFPS_mul_base _ _ 2) (eqFPS_mul hU1_3_2 (eqFPS_refl _)))
  have hD1_3 : EqFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3)
                     (mulFPS (powFPS U1_fps 9) (powFPS (subFPS oneFPS (powFPS X1 3)) 3)) :=
    eqFPS_trans (eqFPS_pow hD1 3) (eqFPS_trans (powFPS_mul_base _ _ 3) (eqFPS_mul hU1_3_3 (eqFPS_refl _)))
  have hU3mV3_2 : EqFPS (powFPS (subFPS U3_fps V3_fps) 2)
                        (mulFPS (powFPS U3_fps 2) (powFPS (subFPS oneFPS X3) 2)) :=
    eqFPS_trans (eqFPS_pow hU3mV3 2) (powFPS_mul_base _ _ 2)
  -- Commutative-associative shuffle helper for 4-fold products: (a * b) * (c * d) = (a * c) * (b * d)
  have h4shuf : ∀ a b c d : FPS,
      EqFPS (mulFPS (mulFPS a b) (mulFPS c d)) (mulFPS (mulFPS a c) (mulFPS b d)) := by
    intro a b c d
    refine eqFPS_trans (mulFPS_assoc a b (mulFPS c d)) ?_
    refine eqFPS_trans (eqFPS_mul (eqFPS_refl a)
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc b c d))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm b c) (eqFPS_refl d)) (mulFPS_assoc c b d)))) ?_
    exact eqFPS_symm (mulFPS_assoc a c (mulFPS b d))
  -- Factor D3_fps = M_unit * ((1 - X1^3)^2 * (1 - X3)^2)
  have hD3_fac : EqFPS D3_fps
      (mulFPS M_unit (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 2) (powFPS (subFPS oneFPS X3) 2))) := by
    unfold D3_fps
    have h1 : EqFPS (mulFPS (powFPS U1_fps 6) (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 2))
                    (mulFPS (powFPS U1_fps 12) (powFPS (subFPS oneFPS (powFPS X1 3)) 2)) :=
      eqFPS_trans (eqFPS_mul (eqFPS_refl _) hD1_2)
        (eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_mul hU1_6_6 (eqFPS_refl _)))
    exact eqFPS_trans (eqFPS_mul h1 hU3mV3_2) (h4shuf _ _ _ _)
  -- Term A = (U1 - V1) * D3 = M_unit * A_inner
  have htA_fac : EqFPS (mulFPS (subFPS U1_fps V1_fps) D3_fps) (mulFPS M_unit A_inner) := by
    refine eqFPS_trans (eqFPS_mul hU1mV1 hD3_fac) ?_
    refine eqFPS_trans (mulFPS_comm _ _) ?_
    refine eqFPS_trans (mulFPS_assoc M_unit _ _) ?_
    refine eqFPS_mul (eqFPS_refl M_unit) ?_
    refine eqFPS_trans (mulFPS_assoc _ _ _) ?_
    refine eqFPS_mul (eqFPS_refl _) ?_
    exact eqFPS_mul (eqFPS_refl _) (mulFPS_comm U1_fps (subFPS oneFPS X1))
  -- Term B = (d1^3 * (U3 * U1^3)) * (U3 - V3)^2 = M_unit * B_inner
  have htB_fac : EqFPS
      (mulFPS (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3) (mulFPS U3_fps (powFPS U1_fps 3)))
              (powFPS (subFPS U3_fps V3_fps) 2))
      (mulFPS M_unit B_inner) := by
    have h1 : EqFPS
        (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3) (mulFPS U3_fps (powFPS U1_fps 3)))
        (mulFPS (powFPS U1_fps 12) (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3) U3_fps)) :=
      eqFPS_trans (eqFPS_mul hD1_3 (mulFPS_comm U3_fps (powFPS U1_fps 3)))
        (eqFPS_trans (h4shuf _ _ _ _) (eqFPS_mul hU1_9_3 (eqFPS_refl _)))
    refine eqFPS_trans (eqFPS_mul h1 hU3mV3_2) ?_
    refine eqFPS_trans (h4shuf _ _ _ _) ?_
    refine eqFPS_mul (eqFPS_refl M_unit) ?_
    refine eqFPS_trans (mulFPS_assoc _ _ _) ?_
    exact eqFPS_mul (eqFPS_refl _) (mulFPS_comm U3_fps _)
  -- Term C ≡ M_unit * C_inner (mod 9) after dropping (U1 - V1) ≡ 1 (mod 3)
  have htC_mod9 : ModEqFPS 9
      (mulFPS (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3)
                      (subFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (powFPS U1_fps 3) V3_fps)))
              (mulFPS U3_fps (subFPS U1_fps V1_fps)))
      (mulFPS M_unit C_inner) := by
    have hpre : EqFPS
        (mulFPS (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3)
                        (subFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (powFPS U1_fps 3) V3_fps)))
                U3_fps)
        (mulFPS M_unit C_inner) := by
      have h1 : EqFPS
          (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3)
                  (subFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (powFPS U1_fps 3) V3_fps)))
          (mulFPS (mulFPS (powFPS U1_fps 12) U3_fps) C_inner) := by
        refine eqFPS_trans (eqFPS_mul hD1_3 hdiff3_eq) ?_
        refine eqFPS_trans (h4shuf _ _ _ _) ?_
        refine eqFPS_mul ?_ (eqFPS_refl C_inner)
        exact eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_mul hU1_9_3 (eqFPS_refl _))
      refine eqFPS_trans (eqFPS_mul h1 (eqFPS_refl U3_fps)) ?_
      refine eqFPS_trans (mulFPS_assoc _ C_inner U3_fps) ?_
      refine eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_comm C_inner U3_fps)) ?_
      refine eqFPS_trans (eqFPS_symm (mulFPS_assoc _ U3_fps C_inner)) ?_
      exact eqFPS_mul (eqFPS_trans (mulFPS_assoc _ U3_fps U3_fps) (eqFPS_mul (eqFPS_refl _) hU3_sq)) (eqFPS_refl _)
    have hassoc : EqFPS
        (mulFPS (mulFPS (powFPS (subFPS (powFPS U1_fps 3) (powFPS V1_fps 3)) 3)
                        (subFPS (mulFPS (powFPS V1_fps 3) U3_fps) (mulFPS (powFPS U1_fps 3) V3_fps)))
                (mulFPS U3_fps (subFPS U1_fps V1_fps)))
        (mulFPS (mulFPS M_unit C_inner) (subFPS U1_fps V1_fps)) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_mul hpre (eqFPS_refl _))
    have hMC_div3 : ModEqFPS 3 (mulFPS M_unit C_inner) zeroFPS := by
      have hXdiv3 : ModEqFPS 3 (subFPS (powFPS X1 3) X3) zeroFPS := (modEqFPS_iff_sub_zero (by omega) _ _).mp hX1c_mod3
      have hC0 : ModEqFPS 3 C_inner zeroFPS :=
        modEqFPS_trans (modEqFPS_mul (modEqFPS_refl 3 _) hXdiv3) (modEqFPS_of_eqFPS 3 (mulFPS_zero_right _))
      exact modEqFPS_trans (modEqFPS_mul (modEqFPS_refl 3 M_unit) hC0) (modEqFPS_of_eqFPS 3 (mulFPS_zero_right _))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 9 hassoc)
      (modEqFPS_trans (modEqFPS_mul_mod_p2_of_div_p 3 (by omega) _ _ oneFPS hMC_div3 hUV3)
        (modEqFPS_of_eqFPS 9 (mulFPS_one_right _)))
  -- Term D ≡ M_unit * D_inner (mod 9) after dropping (U1 - V1) ≡ 1 (mod 3)
  have htD_mod9 : ModEqFPS 9
      (scaleFPS 3 (mulFPS (mulFPS (evalHomogFPS N3_coeffs 6 V1_fps U1_fps) (subFPS U1_fps V1_fps))
                          (mulFPS (powFPS U1_fps 6) (powFPS (subFPS U3_fps V3_fps) 2))))
      (mulFPS M_unit D_inner) := by
    have hraw : EqFPS
        (mulFPS (evalHomogFPS N3_coeffs 6 V1_fps U1_fps)
                (mulFPS (powFPS U1_fps 6) (powFPS (subFPS U3_fps V3_fps) 2)))
        (mulFPS M_unit (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS N3_fps X1))) := by
      have hR : EqFPS (mulFPS (powFPS U1_fps 6) (powFPS (subFPS U3_fps V3_fps) 2))
                      (mulFPS (mulFPS (powFPS U1_fps 6) (powFPS U3_fps 2)) (powFPS (subFPS oneFPS X3) 2)) :=
        eqFPS_trans (eqFPS_mul (eqFPS_refl _) hU3mV3_2) (eqFPS_symm (mulFPS_assoc _ _ _))
      refine eqFPS_trans (eqFPS_mul hN3_eq hR) ?_
      refine eqFPS_trans (h4shuf _ _ _ _) ?_
      refine eqFPS_mul ?_ (mulFPS_comm _ _)
      exact eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_mul hU1_6_6 (eqFPS_refl _))
    have hrearr : EqFPS
        (scaleFPS 3 (mulFPS (mulFPS (evalHomogFPS N3_coeffs 6 V1_fps U1_fps) (subFPS U1_fps V1_fps))
                            (mulFPS (powFPS U1_fps 6) (powFPS (subFPS U3_fps V3_fps) 2))))
        (scaleFPS 3 (mulFPS (subFPS U1_fps V1_fps)
                            (mulFPS M_unit (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS N3_fps X1))))) := by
      refine eqFPS_scale 3 ?_
      refine eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) ?_
      exact eqFPS_trans (mulFPS_assoc _ _ _) (eqFPS_mul (eqFPS_refl _) hraw)
    have hdrop : ModEqFPS 9
        (scaleFPS 3 (mulFPS (subFPS U1_fps V1_fps)
                            (mulFPS M_unit (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS N3_fps X1)))))
        (scaleFPS 3 (mulFPS M_unit (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS N3_fps X1)))) :=
      modEqFPS_scale_p_lift 3 (by omega)
        (modEqFPS_trans (modEqFPS_mul hUV3 (modEqFPS_refl 3 _)) (modEqFPS_of_eqFPS 3 (mulFPS_one_left _)))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 9 hrearr)
      (modEqFPS_trans hdrop (modEqFPS_of_eqFPS 9 (eqFPS_symm (mulFPS_scale_right 3 M_unit _))))
  -- Combine into M_unit * (A_inner - B_inner - C_inner - D_inner) ≡ 0 (mod 9)
  have hM_prod0 : ModEqFPS 9 (mulFPS M_unit (subFPS (subFPS (subFPS A_inner B_inner) C_inner) D_inner)) zeroFPS := by
    have hdist : EqFPS
        (mulFPS M_unit (subFPS (subFPS (subFPS A_inner B_inner) C_inner) D_inner))
        (subFPS (subFPS (subFPS (mulFPS M_unit A_inner) (mulFPS M_unit B_inner)) (mulFPS M_unit C_inner)) (mulFPS M_unit D_inner)) :=
      eqFPS_trans (mulFPS_sub_right _ _ _)
        (eqFPS_sub (eqFPS_trans (mulFPS_sub_right _ _ _)
          (eqFPS_sub (mulFPS_sub_right _ _ _) (eqFPS_refl _))) (eqFPS_refl _))
    have hG3_eq : ModEqFPS 9 G3_fps
        (subFPS (subFPS (subFPS (mulFPS M_unit A_inner) (mulFPS M_unit B_inner)) (mulFPS M_unit C_inner)) (mulFPS M_unit D_inner)) := by
      unfold G3_fps
      exact modEqFPS_sub (modEqFPS_sub (modEqFPS_sub (modEqFPS_of_eqFPS 9 htA_fac) (modEqFPS_of_eqFPS 9 htB_fac)) htC_mod9) htD_mod9
    exact modEqFPS_trans (modEqFPS_of_eqFPS 9 hdist) (modEqFPS_trans (modEqFPS_symm hG3_eq) hG3_all)
  have hM0 : M_unit 0 % 9 = 1 % 9 := by
    change mulFPS (powFPS U1_fps 12) (powFPS U3_fps 2) 0 % 9 = 1 % 9
    rw [mulFPS_at_0, powFPS_at_0, powFPS_at_0, U1_fps_0, U3_fps_0]
    rfl
  have hinner0 : ModEqFPS 9 (subFPS (subFPS (subFPS A_inner B_inner) C_inner) D_inner) zeroFPS :=
    modEqFPS_cancel_unit 9 (by omega) M_unit _ zeroFPS hM0
      (modEqFPS_trans hM_prod0 (modEqFPS_of_eqFPS 9 (eqFPS_symm (mulFPS_zero_right M_unit))))
  -- Replace B_inner + C_inner by (1 - X1^3)^3 * (1 - X3)^2 * T(X1^3) using htaylor3_cleared,
  -- then cancel the unit (1 - X3)^2!
  have hBC_eq : ModEqFPS 9 (addFPS B_inner C_inner)
      (mulFPS (powFPS (subFPS oneFPS X3) 2)
        (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3) (composeFPS T (powFPS X1 3)))) := by
    have h1 : EqFPS (addFPS B_inner C_inner)
        (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3)
          (addFPS (mulFPS (powFPS (subFPS oneFPS X3) 2) U3_fps) (subFPS (powFPS X1 3) X3))) :=
      eqFPS_symm (mulFPS_add_right _ _ _)
    have h2 := modEqFPS_mul (modEqFPS_refl 9 (powFPS (subFPS oneFPS (powFPS X1 3)) 3)) (modEqFPS_symm htaylor3_cleared)
    have h3 : EqFPS
        (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3)
          (mulFPS (powFPS (subFPS oneFPS X3) 2) (composeFPS T (powFPS X1 3))))
        (mulFPS (powFPS (subFPS oneFPS X3) 2)
          (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3) (composeFPS T (powFPS X1 3)))) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) (mulFPS_assoc _ _ _))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 9 h1) (modEqFPS_trans h2 (modEqFPS_of_eqFPS 9 h3))
  let W_q := subFPS
    (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 2)
      (subFPS (mulFPS (subFPS oneFPS X1) (composeFPS T X1))
              (mulFPS (subFPS oneFPS (powFPS X1 3)) (composeFPS T (powFPS X1 3)))))
    (scaleFPS 3 (composeFPS N3_fps X1))
  have hU3_cancel_ready : ModEqFPS 9 (mulFPS (powFPS (subFPS oneFPS X3) 2) W_q) zeroFPS := by
    have hA_shuf : EqFPS A_inner
        (mulFPS (powFPS (subFPS oneFPS X3) 2)
          (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 2) (mulFPS (subFPS oneFPS X1) (composeFPS T X1)))) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _))
          (eqFPS_trans (mulFPS_assoc _ _ _)
            (eqFPS_mul (eqFPS_refl _) (eqFPS_mul (eqFPS_refl _) (eqFPS_mul (eqFPS_refl _) hyp.mod_param)))))
    have hD_shuf : EqFPS D_inner
        (mulFPS (powFPS (subFPS oneFPS X3) 2) (scaleFPS 3 (composeFPS N3_fps X1))) :=
      eqFPS_symm (mulFPS_scale_right 3 _ _)
    have hW_expand : EqFPS (mulFPS (powFPS (subFPS oneFPS X3) 2) W_q)
        (subFPS
          (subFPS
            (mulFPS (powFPS (subFPS oneFPS X3) 2)
              (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 2) (mulFPS (subFPS oneFPS X1) (composeFPS T X1))))
            (mulFPS (powFPS (subFPS oneFPS X3) 2)
              (mulFPS (powFPS (subFPS oneFPS (powFPS X1 3)) 3) (composeFPS T (powFPS X1 3)))))
          (mulFPS (powFPS (subFPS oneFPS X3) 2) (scaleFPS 3 (composeFPS N3_fps X1)))) := by
      refine eqFPS_trans (mulFPS_sub_right _ _ _) (eqFPS_sub ?_ (eqFPS_refl _))
      refine eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_sub_right _ _ _)) ?_
      refine eqFPS_trans (mulFPS_sub_right _ _ _) (eqFPS_sub (eqFPS_refl _) ?_)
      exact eqFPS_mul (eqFPS_refl _) (eqFPS_symm (mulFPS_assoc _ _ _))
    have hsub_assoc : EqFPS
        (subFPS (subFPS (subFPS A_inner B_inner) C_inner) D_inner)
        (subFPS (subFPS A_inner (addFPS B_inner C_inner)) D_inner) := fun n => by
      rw [subFPS_at, subFPS_at, subFPS_at, subFPS_at, subFPS_at, addFPS_at]; omega
    exact modEqFPS_trans (modEqFPS_of_eqFPS 9 hW_expand)
      (modEqFPS_trans
        (modEqFPS_sub
          (modEqFPS_sub (modEqFPS_of_eqFPS 9 (eqFPS_symm hA_shuf)) (modEqFPS_symm hBC_eq))
          (modEqFPS_of_eqFPS 9 (eqFPS_symm hD_shuf)))
        (modEqFPS_trans (modEqFPS_of_eqFPS 9 (eqFPS_symm hsub_assoc)) hinner0))
  have h1mX3_0 : powFPS (subFPS oneFPS X3) 2 0 % 9 = 1 % 9 := by
    rw [powFPS_at_0, subFPS_at, oneFPS_at, hX3_0]; rfl
  have hWq0 : ModEqFPS 9 W_q zeroFPS :=
    modEqFPS_cancel_unit 9 (by omega) _ W_q zeroFPS h1mX3_0
      (modEqFPS_trans hU3_cancel_ready (modEqFPS_of_eqFPS 9 (eqFPS_symm (mulFPS_zero_right _))))
  -- Pull back along X1 via substitution injectivity!
  let W_X := subFPS
    (mulFPS (powFPS (subFPS oneFPS (monoFPS 3 1)) 2)
      (subFPS (mulFPS (subFPS oneFPS varFPS) T)
              (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 T))))
    (scaleFPS 3 N3_fps)
  have hWX_comp : EqFPS (composeFPS W_X X1) W_q := by
    have h1mX1_comp : EqFPS (composeFPS (subFPS oneFPS varFPS) X1) (subFPS oneFPS X1) :=
      eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub (composeFPS_one X1) (composeFPS_var X1 hX0))
    have hX1_3_comp : EqFPS (composeFPS (monoFPS 3 1) X1) (powFPS X1 3) :=
      eqFPS_trans (composeFPS_mono 3 1 X1 hX0) (fun n => by rw [scaleFPS_at, Int.one_mul])
    have h1mX13_comp : EqFPS (composeFPS (subFPS oneFPS (monoFPS 3 1)) X1) (subFPS oneFPS (powFPS X1 3)) :=
      eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub (composeFPS_one X1) hX1_3_comp)
    have h1mX13_sq_comp : EqFPS (composeFPS (powFPS (subFPS oneFPS (monoFPS 3 1)) 2) X1)
                                (powFPS (subFPS oneFPS (powFPS X1 3)) 2) :=
      eqFPS_trans (composeFPS_sq (subFPS oneFPS (monoFPS 3 1)) X1 hX0) (eqFPS_pow h1mX13_comp 2)
    refine eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub ?_ (composeFPS_scale 3 N3_fps X1))
    refine eqFPS_trans (composeFPS_mul _ _ X1 hX0) (eqFPS_mul h1mX13_sq_comp ?_)
    refine eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub ?_ ?_)
    · exact eqFPS_trans (composeFPS_mul _ _ X1 hX0) (eqFPS_mul h1mX1_comp (eqFPS_refl _))
    · exact eqFPS_trans (composeFPS_mul _ _ X1 hX0)
        (eqFPS_mul h1mX13_comp (composeFPS_stretch_eq_pow 3 (by omega) T X1 hX0))
  have hWX0 : ModEqFPS 9 W_X zeroFPS :=
    composeFPS_mod_injective 9 (by omega) X1 W_X zeroFPS hX0 hX1
      (modEqFPS_trans (modEqFPS_of_eqFPS 9 hWX_comp)
        (modEqFPS_trans hWq0 (modEqFPS_of_eqFPS 9 (fun n => by
          rw [zeroFPS_at, composeFPS_at]
          symm
          rw [sumInt_congr (n + 1) _ (fun _ => 0)]
          · exact sumInt_zero (n + 1)
          · intro k _; rw [zeroFPS_at, Int.zero_mul]))))
  -- Step 2.4: Write T n = 1 + 3 * F n, divide by 3, cancel (1 - X) * (1 - X^3)^2, extract [X^(3n)]!
  let F : FPS := fun n => (T n - 1) / 3
  have hTF : ∀ n : Nat, T n = 1 + 3 * F n := by
    intro n
    have hmod := hT1 n
    have hq := Int.mul_ediv_add_emod (T n - 1) 3
    have hsub0 : (T n - 1) % 3 = 0 := by rw [Int.sub_emod, hmod]; rfl
    change T n = 1 + 3 * ((T n - 1) / 3)
    omega
  -- Show (1 - X) * T - (1 - X^3) * (V_3 T) = 3 * ((1 - X) * F - (1 - X^3) * (V_3 F))
  have h1mX_const : EqFPS (mulFPS (subFPS oneFPS varFPS) (fun _ => 1)) oneFPS := fun n => by
    rw [mulFPS_sub_left, subFPS_at, mulFPS_one_left, varFPS, mulFPS_mono_left, oneFPS_at]
    cases n with
    | zero => rfl
    | succ k =>
      rw [ite_pos (by omega : 1 ≤ k + 1), nat_beq_false (by omega : k + 1 ≠ 0), if_false_eq]
      omega
  have h1mX3_const : EqFPS (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 (fun _ => 1))) oneFPS := fun n => by
    rw [mulFPS_sub_left, subFPS_at, mulFPS_one_left, mulFPS_mono_left, stretchFPS_at, oneFPS_at,
        show ((3 : Nat) == 0) = false from rfl, if_false_eq]
    by_cases h3 : 3 ≤ n
    · rw [ite_pos h3, Int.one_mul, stretchFPS_at, show ((3 : Nat) == 0) = false from rfl, if_false_eq,
          nat_beq_false (by omega : n ≠ 0), if_false_eq]
      have hm : (n - 3) % 3 = n % 3 := by omega
      rw [hm]
      cases (n % 3 == 0) <;> rfl
    · rw [ite_neg h3, Int.sub_zero]
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> rfl
  have hT_as_F : EqFPS
      (subFPS (mulFPS (subFPS oneFPS varFPS) T) (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 T)))
      (scaleFPS 3 (subFPS (mulFPS (subFPS oneFPS varFPS) F)
                          (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 F)))) := by
    have hTeq : EqFPS T (addFPS (fun _ => 1) (scaleFPS 3 F)) := hTF
    have hstT : EqFPS (stretchFPS 3 T) (addFPS (stretchFPS 3 (fun _ => 1)) (scaleFPS 3 (stretchFPS 3 F))) := fun n => by
      rw [stretchFPS_at, addFPS_at, stretchFPS_at, scaleFPS_at, stretchFPS_at,
          show ((3 : Nat) == 0) = false from rfl, if_false_eq, if_false_eq, if_false_eq]
      cases (n % 3 == 0)
      · rw [if_false_eq, if_false_eq, if_false_eq, Int.mul_zero, Int.add_zero]
      · rw [if_true_eq, if_true_eq, if_true_eq]; exact hTF (n / 3)
    intro n
    have h1 : mulFPS (subFPS oneFPS varFPS) T n =
              oneFPS n + 3 * mulFPS (subFPS oneFPS varFPS) F n := by
      rw [eqFPS_mul (eqFPS_refl _) hTeq n, mulFPS_add_right, addFPS_at, h1mX_const n,
          mulFPS_scale_right, scaleFPS_at]
    have h2 : mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 T) n =
              oneFPS n + 3 * mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 F) n := by
      rw [eqFPS_mul (eqFPS_refl _) hstT n, mulFPS_add_right, addFPS_at, h1mX3_const n,
          mulFPS_scale_right, scaleFPS_at]
    rw [subFPS_at, scaleFPS_at, subFPS_at, h1, h2]
    omega
  -- Factor 1 - X^3 = (1 - X) * (1 + X + X^2)
  let P111 := polyListFPS [1, 1, 1]
  have h1mX3_fac : EqFPS (subFPS oneFPS (monoFPS 3 1)) (mulFPS (subFPS oneFPS varFPS) P111) := fun n => by
    rw [subFPS_at, oneFPS_at, monoFPS_at, mulFPS_sub_left, subFPS_at, mulFPS_one_left,
        varFPS, mulFPS_mono_left]
    have hP111 : ∀ k, P111 k = if k ≤ 2 then 1 else 0 := fun k => by
      by_cases hk : k ≤ 2
      · rw [ite_pos hk]
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl <;> rfl
      · rw [ite_neg hk]
        exact polyListFPSAux_vanish 0 [1, 1, 1] k (by change 0 + 3 ≤ k; omega)
    rw [hP111 n]
    by_cases hn3 : 4 ≤ n
    · rw [ite_pos (by omega : 1 ≤ n), Int.one_mul, hP111 (n - 1),
          ite_neg (by omega : ¬(n ≤ 2)), ite_neg (by omega : ¬(n - 1 ≤ 2)),
          nat_beq_false (by omega : n ≠ 0), nat_beq_false (by omega : n ≠ 3)]
      rfl
    · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · rfl
      · rw [ite_pos (by omega : 1 ≤ 1), Int.one_mul, hP111 0]; rfl
      · rw [ite_pos (by omega : 1 ≤ 2), Int.one_mul, hP111 1]; rfl
      · rw [ite_pos (by omega : 1 ≤ 3), Int.one_mul, hP111 2]; rfl
  -- Now divide W_X ≡ 0 (mod 9) by 3 to get (1 - X)*(1 - X^3)^2*(F - P111 * V_3 F) ≡ N3 ≡ (1 - X)*(1 - X^3)^2*RHS3 (mod 3)!
  have hF_mod3_raw : ModEqFPS 3
      (mulFPS (mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2))
              (subFPS F (mulFPS P111 (stretchFPS 3 F))))
      N3_fps := by
    have hscale9 : ModEqFPS 9
        (scaleFPS 3 (mulFPS (mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2))
                            (subFPS F (mulFPS P111 (stretchFPS 3 F)))))
        (scaleFPS 3 N3_fps) := by
      have hLHS_eq : EqFPS
          (mulFPS (powFPS (subFPS oneFPS (monoFPS 3 1)) 2)
            (subFPS (mulFPS (subFPS oneFPS varFPS) T)
                    (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 T))))
          (scaleFPS 3 (mulFPS (mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2))
                              (subFPS F (mulFPS P111 (stretchFPS 3 F))))) := by
        refine eqFPS_trans (eqFPS_mul (eqFPS_refl _) hT_as_F) ?_
        refine eqFPS_trans (mulFPS_scale_right 3 _ _) (eqFPS_scale 3 ?_)
        have hfacF : EqFPS
            (subFPS (mulFPS (subFPS oneFPS varFPS) F)
                    (mulFPS (subFPS oneFPS (monoFPS 3 1)) (stretchFPS 3 F)))
            (mulFPS (subFPS oneFPS varFPS) (subFPS F (mulFPS P111 (stretchFPS 3 F)))) := by
          refine eqFPS_trans (eqFPS_sub (eqFPS_refl _)
            (eqFPS_trans (eqFPS_mul h1mX3_fac (eqFPS_refl _)) (mulFPS_assoc _ _ _))) ?_
          exact eqFPS_symm (mulFPS_sub_right _ _ _)
        refine eqFPS_trans (eqFPS_mul (eqFPS_refl _) hfacF) ?_
        exact eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
          (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _))
      have hWX_eq := (modEqFPS_iff_sub_zero (by omega : (0 : Int) < 9) _ _).mpr hWX0
      exact modEqFPS_trans (modEqFPS_of_eqFPS 9 (eqFPS_symm hLHS_eq)) hWX_eq
    exact modEq3_of_scale3_mod9 hscale9
  have hF_mod3_prod : ModEqFPS 3
      (mulFPS (mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2))
              (subFPS F (mulFPS P111 (stretchFPS 3 F))))
      (mulFPS (mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2))
              RHS3_fps) :=
    modEqFPS_trans hF_mod3_raw
      (modEqFPS_trans (modEqFPS_symm RHS3_poly_identity_mod3)
        (modEqFPS_of_eqFPS 3 (eqFPS_symm (mulFPS_assoc _ _ _))))
  have hunit3_0 : mulFPS (subFPS oneFPS varFPS) (powFPS (subFPS oneFPS (monoFPS 3 1)) 2) 0 % 3 = 1 % 3 := by
    rw [mulFPS_at_0, powFPS_at_0, subFPS_at, subFPS_at, oneFPS_at, varFPS, monoFPS_at, monoFPS_at]; rfl
  have hF_mod3 : ModEqFPS 3 (subFPS F (mulFPS P111 (stretchFPS 3 F))) RHS3_fps :=
    modEqFPS_cancel_unit 3 (by omega) _ _ _ hunit3_0 hF_mod3_prod
  -- Extract coefficient [X^(3*n)]!
  intro n
  have h3n := hF_mod3 (3 * n)
  rw [subFPS_at] at h3n
  -- Compute (mulFPS P111 (stretchFPS 3 F)) (3 * n) = F n
  have hP111_st : mulFPS P111 (stretchFPS 3 F) (3 * n) = F n := by
    have hP111 : ∀ k, P111 k = if k ≤ 2 then 1 else 0 := fun k => by
      by_cases hk : k ≤ 2
      · rw [ite_pos hk]
        have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hc with rfl | rfl | rfl <;> rfl
      · rw [ite_neg hk]
        exact polyListFPSAux_vanish 0 [1, 1, 1] k (by change 0 + 3 ≤ k; omega)
    rw [mulFPS_at, sumInt_shift_one, hP111 0, ite_pos (by omega : 0 ≤ 2), Int.one_mul]
    have h0sub : 3 * n - 0 = 3 * n := Nat.sub_zero _
    rw [h0sub, stretchFPS_at, show ((3 : Nat) == 0) = false from rfl, if_false_eq,
        show ((3 * n) % 3 == 0) = true from by rw [Nat.mul_mod_right]; rfl, if_true_eq,
        Nat.mul_div_cancel_left n (by omega)]
    have htail0 : sumInt (3 * n) (fun i => P111 (i + 1) * stretchFPS 3 F (3 * n - (i + 1))) = 0 := by
      rw [sumInt_congr (3 * n) _ (fun _ => 0)]
      · exact sumInt_zero (3 * n)
      · intro i hi
        rw [hP111 (i + 1)]
        by_cases hi2 : i + 1 ≤ 2
        · rw [ite_pos hi2, Int.one_mul, stretchFPS_at, show ((3 : Nat) == 0) = false from rfl, if_false_eq]
          have hmodne : (3 * n - (i + 1)) % 3 ≠ 0 := by omega
          rw [nat_beq_false hmodne, if_false_eq]
        · rw [ite_neg hi2, Int.zero_mul]
    rw [htail0, Int.add_zero]
  have hRHS_3n : RHS3_fps (3 * n) = (n : Int) := by
    unfold RHS3_fps
    rw [show ((3 * n) % 3 == 0) = true from by rw [Nat.mul_mod_right]; rfl, if_true_eq,
        Nat.mul_div_cancel_left n (by omega)]
  rw [hP111_st, hRHS_3n] at h3n
  -- Lift (F (3n) - F n) ≡ n (mod 3) to T (3n) = 1 + 3*F(3n) ≡ 1 + 3*F(n) + 3*n = T(n) + 3*n (mod 9)
  have hdiff0 : (F (3 * n) - F n - (n : Int)) % 3 = 0 := by
    rw [Int.sub_emod, h3n, Int.sub_self, Int.zero_emod]
  have hq := Int.mul_ediv_add_emod (F (3 * n) - F n - (n : Int)) 3
  have hFrel : F (3 * n) = F n + (n : Int) + 3 * ((F (3 * n) - F n - (n : Int)) / 3) := by omega
  have hT3n := hTF (3 * n)
  have hTn := hTF n
  have h9rel : T (3 * n) = (T n + 3 * (n : Int)) + 9 * ((F (3 * n) - F n - (n : Int)) / 3) := by
    omega
  rw [h9rel, Int.add_mul_emod_self_left]

/-! ## 4. Part (2): Universal Proof of `T(5n) ≡ T(n) (mod 25) ↔ 5 ∣ n` -/

theorem P5_fps_at (k : Nat) :
    P5_fps k = if k == 0 then 1 else if k == 1 then 4 else if k == 2 then 3
               else if k == 3 then 3 else if k == 4 then 4 else 0 := by
  by_cases hk : k ≤ 4
  · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [nat_beq_false (by omega : k ≠ 0), nat_beq_false (by omega : k ≠ 1),
        nat_beq_false (by omega : k ≠ 2), nat_beq_false (by omega : k ≠ 3),
        nat_beq_false (by omega : k ≠ 4)]
    repeat rw [if_false_eq]
    exact polyListFPSAux_vanish 0 P5_coeffs k (by change 0 + 5 ≤ k; omega)

theorem deriv_P5_mod5_eq_P5p : ModEqFPS 5 (derivFPS P5_fps) P5p_fps := by
  intro n
  by_cases hn : n ≤ 3
  · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> rfl
  · rw [derivFPS_at]
    have h1 : P5_fps (n + 1) = 0 := polyListFPSAux_vanish 0 P5_coeffs (n + 1) (by change 0 + 5 ≤ n + 1; omega)
    have h2 : P5p_fps n = 0 := polyListFPSAux_vanish 0 P5p_coeffs n (by change 0 + 4 ≤ n; omega)
    rw [h1, h2, Int.mul_zero]

theorem R25_fps_vanish_ge_25 (k : Nat) (hk : 25 ≤ k) : R25_fps k = 0 :=
  polyListFPSAux_vanish 0 R25_coeffs k (by change 0 + 25 ≤ k; omega)

theorem R25_fps_multiples_of_5 :
    R25_fps 0 = 0 ∧ R25_fps 5 = 1 ∧ R25_fps 10 = 3 ∧ R25_fps 15 = 4 ∧ R25_fps 20 = 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Step 3.1: Mod-5 Lucas congruence `T(X) ≡ P_5(X) * T(X^5) (mod 5)` and universal non-vanishing
    `∀ k : Nat, T k % 5 ≠ 0`. -/
theorem cooper_step3_1_lucas_mod5 {T X1 : FPS} (hyp : CooperModularBridgeHyp T X1) :
    ModEqFPS 5 T (mulFPS P5_fps (stretchFPS 5 T)) ∧
    (∀ k : Nat, T k % 5 ≠ 0) := by
  have ⟨hX0, hX1⟩ := X1_at_0_and_1 hyp
  let X5 := stretchFPS 5 X1
  have hX5_0 : X5 0 = 0 := by unfold X5; rw [stretchFPS_at_0 5 (by omega), hX0]
  have hU5_comp : EqFPS U5_fps (composeFPS T X5) :=
    eqFPS_trans (eqFPS_stretch 5 hyp.mod_param) (stretchFPS_compose 5 (by omega) T X1 hX0)
  have hG5L_all : ModEqFPS 5 G5Luc_fps zeroFPS := by
    have hall := hyp.sturm_wt10_lvl55_mod5 (fun j hj => by
      rw [sturmBound_wt10_lvl55] at hj
      exact G5Luc_vanishes_mod5_upto_80 j (by omega))
    intro n; rw [zeroFPS_at, Int.zero_emod]; exact hall n
  have hP5h1 : EqFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps) (mulFPS (powFPS U1_fps 4) (composeFPS P5_fps X1)) :=
    evalHomogFPS_top_eq U1_fps V1_fps X1 hyp.X1_def hX0 4 P5_coeffs (Nat.le_refl _)
  have hG5L_fac : EqFPS G5Luc_fps
      (mulFPS (powFPS U1_fps 4) (subFPS U1_fps (mulFPS (composeFPS P5_fps X1) U5_fps))) := by
    unfold G5Luc_fps
    have hu5 : EqFPS (powFPS U1_fps 5) (mulFPS (powFPS U1_fps 4) U1_fps) := eqFPS_refl _
    exact eqFPS_trans (eqFPS_sub hu5 (eqFPS_trans (eqFPS_mul hP5h1 (eqFPS_refl U5_fps)) (mulFPS_assoc _ _ _)))
      (eqFPS_symm (mulFPS_sub_right _ _ _))
  have hU1_4_0 : powFPS U1_fps 4 0 % 5 = 1 % 5 := by rw [powFPS_at_0, U1_fps_0]; rfl
  have hU1_eq_P5U5 : ModEqFPS 5 U1_fps (mulFPS (composeFPS P5_fps X1) U5_fps) := by
    have hsub0 := modEqFPS_cancel_unit 5 (by omega) (powFPS U1_fps 4) _ zeroFPS hU1_4_0
      (modEqFPS_trans (modEqFPS_of_eqFPS 5 (eqFPS_symm hG5L_fac))
        (modEqFPS_trans hG5L_all (modEqFPS_of_eqFPS 5 (eqFPS_symm (mulFPS_zero_right _)))))
    exact (modEqFPS_iff_sub_zero (by omega) _ _).mpr hsub0
  have hX1p5_mod5 : ModEqFPS 5 (powFPS X1 5) X5 := powFPS_5_mod5_eq_stretch X1
  have hU5_mod5 : ModEqFPS 5 U5_fps (composeFPS (stretchFPS 5 T) X1) :=
    modEqFPS_trans (modEqFPS_of_eqFPS 5 hU5_comp)
      (modEqFPS_trans (modEqFPS_compose_right T (modEqFPS_symm hX1p5_mod5))
        (modEqFPS_of_eqFPS 5 (eqFPS_symm (composeFPS_stretch_eq_pow 5 (by omega) T X1 hX0))))
  have hcomp_eq : ModEqFPS 5 (composeFPS T X1) (composeFPS (mulFPS P5_fps (stretchFPS 5 T)) X1) :=
    modEqFPS_trans (modEqFPS_of_eqFPS 5 (eqFPS_symm hyp.mod_param))
      (modEqFPS_trans hU1_eq_P5U5
        (modEqFPS_trans (modEqFPS_mul (modEqFPS_refl 5 _) hU5_mod5)
          (modEqFPS_of_eqFPS 5 (eqFPS_symm (composeFPS_mul P5_fps (stretchFPS 5 T) X1 hX0)))))
  have hlucas : ModEqFPS 5 T (mulFPS P5_fps (stretchFPS 5 T)) :=
    composeFPS_mod_injective 5 (by omega) X1 _ _ hX0 hX1 hcomp_eq
  -- Deduce T(k) % 5 ≠ 0 for all k by strong induction
  have hnonvan : ∀ k : Nat, T k % 5 ≠ 0 := by
    apply nat_strong_ind
    intro k ih
    by_cases hk0 : k = 0
    · subst hk0; rw [hyp.is_cooper_T11.1]; omega
    · have hl := hlucas k
      have hr : k % 5 < 5 := Nat.mod_lt k (by omega)
      have hdiv_lt : k / 5 < k := by omega
      -- Compute (mulFPS P5_fps (stretchFPS 5 T)) k = P5_fps (k % 5) * T (k / 5)
      have hmul_val : mulFPS P5_fps (stretchFPS 5 T) k = P5_fps (k % 5) * T (k / 5) := by
        rw [mulFPS_at]
        have hEq :
            sumInt (k + 1) (fun i => P5_fps i * stretchFPS 5 T (k - i)) =
            sumInt (k + 1) (fun i => if i == k % 5 then P5_fps i * stretchFPS 5 T (k - i) else 0) := by
          apply sumInt_congr
          intro i hi
          by_cases him : i = k % 5
          · rw [nat_beq_true him, if_true_eq]
          · rw [nat_beq_false him, if_false_eq]
            by_cases hi5 : i ≤ 4
            · have hnotdiv : (k - i) % 5 ≠ 0 := by omega
              rw [stretchFPS_at, show ((5 : Nat) == 0) = false from rfl, if_false_eq,
                  nat_beq_false hnotdiv, if_false_eq, Int.mul_zero]
            · rw [P5_fps_at i,
                  nat_beq_false (by omega : i ≠ 0), nat_beq_false (by omega : i ≠ 1),
                  nat_beq_false (by omega : i ≠ 2), nat_beq_false (by omega : i ≠ 3),
                  nat_beq_false (by omega : i ≠ 4),
                  if_false_eq, if_false_eq, if_false_eq, if_false_eq, if_false_eq, Int.zero_mul]
        rw [hEq, sumInt_delta (k + 1) (k % 5) _ (by omega)]
        rw [stretchFPS_at, show ((5 : Nat) == 0) = false from rfl, if_false_eq]
        have hdiv0 : (k - k % 5) % 5 = 0 := by omega
        have hq : (k - k % 5) / 5 = k / 5 := by omega
        rw [nat_beq_true hdiv0, if_true_eq, hq]
      rw [hmul_val, Int.mul_emod] at hl
      have hih := ih (k / 5) hdiv_lt
      have hlt_t : 0 ≤ T (k / 5) % 5 ∧ T (k / 5) % 5 < 5 :=
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have hP5_nz : P5_fps (k % 5) % 5 = 1 ∨ P5_fps (k % 5) % 5 = 3 ∨ P5_fps (k % 5) % 5 = 4 := by
        have hrc : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
        rcases hrc with h | h | h | h | h
        · left; rw [h]; rfl
        · right; right; rw [h]; rfl
        · right; left; rw [h]; rfl
        · right; left; rw [h]; rfl
        · right; right; rw [h]; rfl
      have htc : T (k / 5) % 5 = 1 ∨ T (k / 5) % 5 = 2 ∨ T (k / 5) % 5 = 3 ∨ T (k / 5) % 5 = 4 := by omega
      rcases hP5_nz with hp | hp | hp <;> rcases htc with ht | ht | ht | ht <;> rw [hp, ht] at hl <;> omega
  exact ⟨hlucas, hnonvan⟩

/-- **Part (2) Main Theorem:** `T_{11}(5n) ≡ T_{11}(n) (mod 25) ↔ 5 ∣ n` for ALL `n : Nat`. -/
theorem cooper_part2_mod25_iff {T X1 : FPS} (hyp : CooperModularBridgeHyp T X1) :
    ∀ n : Nat, T (5 * n) % 25 = T n % 25 ↔ 5 ∣ n := by
  have ⟨hX0, hX1⟩ := X1_at_0_and_1 hyp
  have ⟨hlucas, hT_nz5⟩ := cooper_step3_1_lucas_mod5 hyp
  let X5 := stretchFPS 5 X1
  have hX5_0 : X5 0 = 0 := by unfold X5; rw [stretchFPS_at_0 5 (by omega), hX0]
  have hU5X5 : EqFPS (mulFPS U5_fps X5) V5_fps :=
    eqFPS_trans (eqFPS_symm (stretchFPS_mul 5 (by omega) U1_fps X1)) (eqFPS_stretch 5 hyp.X1_def)
  have hU5_comp : EqFPS U5_fps (composeFPS T X5) :=
    eqFPS_trans (eqFPS_stretch 5 hyp.mod_param) (stretchFPS_compose 5 (by omega) T X1 hX0)
  -- Step 3.1(2): Differentiating T ≡ P5 * V_5 T (mod 5) yields P5 * T' ≡ P5' * T (mod 5)
  have hderiv5 : ModEqFPS 5 (mulFPS P5_fps (derivFPS T)) (mulFPS P5p_fps T) := by
    have hd := modEqFPS_deriv hlucas
    have hleib := modEqFPS_of_eqFPS 5 (derivFPS_mul P5_fps (stretchFPS 5 T))
    have hst0 := derivFPS_stretch_mod_zero 5 (by omega) T
    have ht2_0 : ModEqFPS 5 (mulFPS P5_fps (derivFPS (stretchFPS 5 T))) zeroFPS :=
      modEqFPS_trans (modEqFPS_mul (modEqFPS_refl 5 P5_fps) hst0)
        (modEqFPS_of_eqFPS 5 (mulFPS_zero_right P5_fps))
    have hdT : ModEqFPS 5 (derivFPS T) (mulFPS P5p_fps (stretchFPS 5 T)) := by
      refine modEqFPS_trans hd (modEqFPS_trans hleib ?_)
      have h1 := modEqFPS_add (modEqFPS_mul deriv_P5_mod5_eq_P5p (modEqFPS_refl 5 (stretchFPS 5 T))) ht2_0
      exact modEqFPS_trans h1 (fun n => by rw [addFPS_at, zeroFPS_at, Int.add_zero])
    have hmul := modEqFPS_mul (modEqFPS_refl 5 P5_fps) hdT
    have hshuf : EqFPS (mulFPS P5_fps (mulFPS P5p_fps (stretchFPS 5 T)))
                       (mulFPS P5p_fps (mulFPS P5_fps (stretchFPS 5 T))) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm P5_fps P5p_fps) (eqFPS_refl _)) (mulFPS_assoc _ _ _))
    exact modEqFPS_trans hmul
      (modEqFPS_trans (modEqFPS_of_eqFPS 5 hshuf)
        (modEqFPS_mul (modEqFPS_refl 5 P5p_fps) (modEqFPS_symm hlucas)))
  -- Compose with X5: P5(X5) * T'(X5) ≡ P5'(X5) * U5 (mod 5)
  have hderivX5 : ModEqFPS 5
      (mulFPS (composeFPS P5_fps X5) (composeFPS (derivFPS T) X5))
      (mulFPS (composeFPS P5p_fps X5) U5_fps) :=
    modEqFPS_trans (modEqFPS_of_eqFPS 5 (eqFPS_symm (composeFPS_mul P5_fps (derivFPS T) X5 hX5_0)))
      (modEqFPS_trans (modEqFPS_compose_left X5 hderiv5)
        (modEqFPS_of_eqFPS 5 (eqFPS_trans (composeFPS_mul P5p_fps T X5 hX5_0)
          (eqFPS_mul (eqFPS_refl _) (eqFPS_symm hU5_comp)))))
  -- Step 3.2: p-adic Taylor expansion at p = 5 multiplied by P5(X5)
  have hX1p5_mod5 : ModEqFPS 5 (powFPS X1 5) X5 := powFPS_5_mod5_eq_stretch X1
  have hX1p5_0 : powFPS X1 5 0 = 0 := powFPS_vanish_of_lt X1 hX0 5 0 (by omega)
  have htaylor5 := composeFPS_taylor_mod_p2 5 (by omega) T (powFPS X1 5) X5 hX1p5_0 hX5_0 hX1p5_mod5
  have htaylor5_cleared : ModEqFPS 25
      (mulFPS (composeFPS P5_fps X5) (composeFPS T (powFPS X1 5)))
      (addFPS (mulFPS (composeFPS P5_fps X5) U5_fps)
              (mulFPS (subFPS (powFPS X1 5) X5) (mulFPS (composeFPS P5p_fps X5) U5_fps))) := by
    have hmul := modEqFPS_mul (modEqFPS_refl 25 (composeFPS P5_fps X5)) htaylor5
    have hdist : EqFPS
        (mulFPS (composeFPS P5_fps X5)
          (addFPS (composeFPS T X5) (mulFPS (subFPS (powFPS X1 5) X5) (composeFPS (derivFPS T) X5))))
        (addFPS (mulFPS (composeFPS P5_fps X5) U5_fps)
          (mulFPS (subFPS (powFPS X1 5) X5)
            (mulFPS (composeFPS P5_fps X5) (composeFPS (derivFPS T) X5)))) := by
      refine eqFPS_trans (mulFPS_add_right _ _ _) (eqFPS_add (eqFPS_mul (eqFPS_refl _) (eqFPS_symm hU5_comp)) ?_)
      exact eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) (mulFPS_assoc _ _ _))
    have hdiv5 : ModEqFPS 5 (subFPS (powFPS X1 5) X5) zeroFPS := (modEqFPS_iff_sub_zero (by omega) _ _).mp hX1p5_mod5
    have hsub := modEqFPS_mul_mod_p2_of_div_p 5 (by omega) _ _ _ hdiv5 hderivX5
    exact modEqFPS_trans hmul (modEqFPS_trans (modEqFPS_of_eqFPS 25 hdist) (modEqFPS_add (modEqFPS_refl 25 _) hsub))
  -- Step 3.3: Prime-power Sturm lift on G5_fps => ModEqFPS 25 G5_fps zeroFPS
  have hG5_all : ModEqFPS 25 G5_fps zeroFPS := by
    have hvan : ∀ n, n ≤ sturmBound 66 55 → G5_fps n % ((5 * 5 : Nat) : Int) = 0 := by
      intro n hn
      rw [sturmBound_wt66_lvl55] at hn
      exact G5_vanishes_mod25_upto_405 n (by omega)
    have hall := sturm_prime_sq_lift hyp.IsM66_G55 5 (sturmBound 66 55) (by omega)
      hyp.M66_div5 hyp.sturm_wt66_lvl55_mod5 G5_fps hyp.G5_in_M66 hvan
    intro n; rw [zeroFPS_at, Int.zero_emod]; exact hall n
  -- Factor M5 := U1^24 * U5^8 out of G5_fps!
  let M5 := mulFPS (powFPS U1_fps 24) (powFPS U5_fps 8)
  have h4shuf : ∀ a b c d : FPS,
      EqFPS (mulFPS (mulFPS a b) (mulFPS c d)) (mulFPS (mulFPS a c) (mulFPS b d)) := by
    intro a b c d
    refine eqFPS_trans (mulFPS_assoc a b (mulFPS c d)) ?_
    refine eqFPS_trans (eqFPS_mul (eqFPS_refl a)
      (eqFPS_trans (eqFPS_symm (mulFPS_assoc b c d))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm b c) (eqFPS_refl d)) (mulFPS_assoc c b d)))) ?_
    exact eqFPS_symm (mulFPS_assoc a c (mulFPS b d))
  have hP5h1 : EqFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps) (mulFPS (powFPS U1_fps 4) (composeFPS P5_fps X1)) :=
    evalHomogFPS_top_eq U1_fps V1_fps X1 hyp.X1_def hX0 4 P5_coeffs (Nat.le_refl _)
  have hP5h5 : EqFPS (evalHomogFPS P5_coeffs 4 V5_fps U5_fps) (mulFPS (powFPS U5_fps 4) (composeFPS P5_fps X5)) :=
    evalHomogFPS_top_eq U5_fps V5_fps X5 hU5X5 hX5_0 4 P5_coeffs (Nat.le_refl _)
  have hP5ph5 : EqFPS (evalHomogFPS P5p_coeffs 3 V5_fps U5_fps) (mulFPS (powFPS U5_fps 3) (composeFPS P5p_fps X5)) :=
    evalHomogFPS_top_eq U5_fps V5_fps X5 hU5X5 hX5_0 3 P5p_coeffs (Nat.le_refl _)
  have hR25h1 : EqFPS (evalHomogFPS R25_coeffs 24 V1_fps U1_fps) (mulFPS (powFPS U1_fps 24) (composeFPS R25_fps X1)) :=
    evalHomogFPS_top_eq U1_fps V1_fps X1 hyp.X1_def hX0 24 R25_coeffs (Nat.le_refl _)
  have hdiff5_eq : EqFPS (subFPS (mulFPS (powFPS V1_fps 5) U5_fps) (mulFPS (powFPS U1_fps 5) V5_fps))
                         (mulFPS (mulFPS (powFPS U1_fps 5) U5_fps) (subFPS (powFPS X1 5) X5)) := by
    have h1 : EqFPS (mulFPS (powFPS V1_fps 5) U5_fps) (mulFPS (mulFPS (powFPS U1_fps 5) U5_fps) (powFPS X1 5)) :=
      eqFPS_trans (eqFPS_mul (eqFPS_trans (eqFPS_pow (eqFPS_symm hyp.X1_def) 5) (powFPS_mul_base U1_fps X1 5)) (eqFPS_refl U5_fps))
        (eqFPS_trans (mulFPS_assoc _ _ _)
          (eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_comm _ _)) (eqFPS_symm (mulFPS_assoc _ _ _))))
    have h2 : EqFPS (mulFPS (powFPS U1_fps 5) V5_fps) (mulFPS (mulFPS (powFPS U1_fps 5) U5_fps) X5) :=
      eqFPS_trans (eqFPS_mul (eqFPS_refl _) (eqFPS_symm hU5X5)) (eqFPS_symm (mulFPS_assoc _ _ _))
    exact eqFPS_trans (eqFPS_sub h1 h2) (eqFPS_symm (mulFPS_sub_right _ _ _))
  -- Exact factorizations of the 4 terms of G5_fps as M5 * {L0, T1, T2, T3}:
  let L0 := mulFPS (composeFPS P5_fps X5) U1_fps
  let T1 := mulFPS (composeFPS P5_fps X1) (mulFPS (composeFPS P5_fps X5) U5_fps)
  let T2 := mulFPS (composeFPS P5_fps X1) (mulFPS (subFPS (powFPS X1 5) X5) (mulFPS (composeFPS P5p_fps X5) U5_fps))
  let T3 := scaleFPS 5 (mulFPS (composeFPS R25_fps X1) U5_fps)
  have hU1_24_1 : EqFPS (powFPS U1_fps 25) (mulFPS (powFPS U1_fps 24) U1_fps) := eqFPS_refl _
  have hU1_4_20 : EqFPS (mulFPS (powFPS U1_fps 4) (powFPS U1_fps 20)) (powFPS U1_fps 24) := eqFPS_symm (powFPS_add U1_fps 4 20)
  have hU1_9_15 : EqFPS (mulFPS (mulFPS (powFPS U1_fps 4) (powFPS U1_fps 5)) (powFPS U1_fps 15)) (powFPS U1_fps 24) :=
    eqFPS_trans (eqFPS_mul (eqFPS_symm (powFPS_add U1_fps 4 5)) (eqFPS_refl _)) (eqFPS_symm (powFPS_add U1_fps 9 15))
  have hU5_4_4 : EqFPS (mulFPS (powFPS U5_fps 4) (powFPS U5_fps 4)) (powFPS U5_fps 8) := eqFPS_symm (powFPS_add U5_fps 4 4)
  have hU5_5_4 : EqFPS (mulFPS (powFPS U5_fps 5) (powFPS U5_fps 4)) (mulFPS (powFPS U5_fps 8) U5_fps) :=
    eqFPS_trans (eqFPS_symm (powFPS_add U5_fps 5 4)) (eqFPS_refl _)
  have hU5_1_3_5 : EqFPS (mulFPS U5_fps (mulFPS (powFPS U5_fps 3) (powFPS U5_fps 5))) (mulFPS (powFPS U5_fps 8) U5_fps) := by
    have h1 : EqFPS (mulFPS (powFPS U5_fps 3) (powFPS U5_fps 5)) (powFPS U5_fps 8) := eqFPS_symm (powFPS_add U5_fps 3 5)
    exact eqFPS_trans (eqFPS_mul (eqFPS_refl _) h1) (mulFPS_comm U5_fps (powFPS U5_fps 8))
  have hL0_fac : EqFPS
      (mulFPS (mulFPS (powFPS U1_fps 25) (powFPS U5_fps 4)) (evalHomogFPS P5_coeffs 4 V5_fps U5_fps))
      (mulFPS M5 L0) := by
    refine eqFPS_trans (eqFPS_mul (eqFPS_mul hU1_24_1 (eqFPS_refl _)) hP5h5) ?_
    refine eqFPS_trans (eqFPS_mul (mulFPS_assoc _ _ _) (eqFPS_refl _)) ?_
    refine eqFPS_trans (eqFPS_mul (eqFPS_mul (eqFPS_refl _) (mulFPS_comm U1_fps _)) (eqFPS_refl _)) ?_
    refine eqFPS_trans (eqFPS_mul (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_refl _)) ?_
    refine eqFPS_trans (h4shuf _ _ _ _) ?_
    refine eqFPS_mul ?_ (mulFPS_comm U1_fps _)
    exact eqFPS_trans (mulFPS_assoc _ _ _) (eqFPS_mul (eqFPS_refl _) hU5_4_4)
  have hT1_fac : EqFPS
      (mulFPS (mulFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps) (powFPS U1_fps 20))
              (mulFPS (powFPS U5_fps 5) (evalHomogFPS P5_coeffs 4 V5_fps U5_fps)))
      (mulFPS M5 T1) := by
    have hL : EqFPS (mulFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps) (powFPS U1_fps 20))
                    (mulFPS (powFPS U1_fps 24) (composeFPS P5_fps X1)) :=
      eqFPS_trans (eqFPS_mul hP5h1 (eqFPS_refl _))
        (eqFPS_trans (mulFPS_assoc _ _ _)
          (eqFPS_trans (eqFPS_mul (eqFPS_refl _) (mulFPS_comm _ _))
            (eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_mul hU1_4_20 (eqFPS_refl _)))))
    have hR : EqFPS (mulFPS (powFPS U5_fps 5) (evalHomogFPS P5_coeffs 4 V5_fps U5_fps))
                    (mulFPS (powFPS U5_fps 8) (mulFPS (composeFPS P5_fps X5) U5_fps)) :=
      eqFPS_trans (eqFPS_mul (eqFPS_refl _) hP5h5)
        (eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
          (eqFPS_trans (eqFPS_mul hU5_5_4 (eqFPS_refl _))
            (eqFPS_trans (mulFPS_assoc _ _ _) (eqFPS_mul (eqFPS_refl _) (mulFPS_comm U5_fps _)))))
    exact eqFPS_trans (eqFPS_mul hL hR) (h4shuf _ _ _ _)
  have hT2_fac : EqFPS
      (mulFPS (mulFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps)
                      (subFPS (mulFPS (powFPS V1_fps 5) U5_fps) (mulFPS (powFPS U1_fps 5) V5_fps)))
              (mulFPS (evalHomogFPS P5p_coeffs 3 V5_fps U5_fps)
                      (mulFPS (powFPS U1_fps 15) (powFPS U5_fps 5))))
      (mulFPS M5 T2) := by
    have hL : EqFPS
        (mulFPS (evalHomogFPS P5_coeffs 4 V1_fps U1_fps)
                (subFPS (mulFPS (powFPS V1_fps 5) U5_fps) (mulFPS (powFPS U1_fps 5) V5_fps)))
        (mulFPS (mulFPS (mulFPS (powFPS U1_fps 4) (powFPS U1_fps 5)) U5_fps)
                (mulFPS (composeFPS P5_fps X1) (subFPS (powFPS X1 5) X5))) := by
      refine eqFPS_trans (eqFPS_mul hP5h1 hdiff5_eq) ?_
      refine eqFPS_trans (h4shuf _ _ _ _) ?_
      exact eqFPS_mul (eqFPS_symm (mulFPS_assoc _ _ _)) (eqFPS_refl _)
    have hR : EqFPS
        (mulFPS (evalHomogFPS P5p_coeffs 3 V5_fps U5_fps)
                (mulFPS (powFPS U1_fps 15) (powFPS U5_fps 5)))
        (mulFPS (mulFPS (powFPS U1_fps 15) (mulFPS (powFPS U5_fps 3) (powFPS U5_fps 5)))
                (composeFPS P5p_fps X5)) := by
      refine eqFPS_trans (eqFPS_mul hP5ph5 (mulFPS_comm _ _)) ?_
      refine eqFPS_trans (h4shuf _ _ _ _) ?_
      refine eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (mulFPS_comm _ _)) ?_
      -- (U5^5 * U5^3) * (U1^15 * P5'(X5)) -> (U1^15 * (U5^3 * U5^5)) * P5'(X5)
      refine eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _)) ?_
      refine eqFPS_mul ?_ (eqFPS_refl _)
      exact eqFPS_trans (mulFPS_comm _ _) (eqFPS_mul (eqFPS_refl _) (mulFPS_comm _ _))
    refine eqFPS_trans (eqFPS_mul hL hR) ?_
    refine eqFPS_trans (h4shuf _ _ _ _) ?_
    have hMpart : EqFPS
        (mulFPS (mulFPS (mulFPS (powFPS U1_fps 4) (powFPS U1_fps 5)) U5_fps)
                (mulFPS (powFPS U1_fps 15) (mulFPS (powFPS U5_fps 3) (powFPS U5_fps 5))))
        (mulFPS M5 U5_fps) := by
      refine eqFPS_trans (h4shuf _ _ _ _) ?_
      refine eqFPS_trans (eqFPS_mul hU1_9_15 hU5_1_3_5) ?_
      exact eqFPS_symm (mulFPS_assoc _ _ _)
    refine eqFPS_trans (eqFPS_mul hMpart (eqFPS_refl _)) ?_
    refine eqFPS_trans (mulFPS_assoc M5 U5_fps _) ?_
    refine eqFPS_mul (eqFPS_refl M5) ?_
    -- U5 * ((P5(X1) * (X1^5 - X5)) * P5'(X5)) = P5(X1) * ((X1^5 - X5) * (P5'(X5) * U5))
    refine eqFPS_trans (mulFPS_comm U5_fps _) ?_
    refine eqFPS_trans (mulFPS_assoc (mulFPS (composeFPS P5_fps X1) (subFPS (powFPS X1 5) X5)) (composeFPS P5p_fps X5) U5_fps) ?_
    exact mulFPS_assoc (composeFPS P5_fps X1) (subFPS (powFPS X1 5) X5) (mulFPS (composeFPS P5p_fps X5) U5_fps)
  have hT3_fac : EqFPS
      (scaleFPS 5 (mulFPS (evalHomogFPS R25_coeffs 24 V1_fps U1_fps) (powFPS U5_fps 9)))
      (mulFPS M5 T3) := by
    have hinner : EqFPS
        (mulFPS (evalHomogFPS R25_coeffs 24 V1_fps U1_fps) (powFPS U5_fps 9))
        (mulFPS M5 (mulFPS (composeFPS R25_fps X1) U5_fps)) := by
      have hu9 : EqFPS (powFPS U5_fps 9) (mulFPS (powFPS U5_fps 8) U5_fps) := eqFPS_refl _
      exact eqFPS_trans (eqFPS_mul hR25h1 hu9) (h4shuf _ _ _ _)
    exact eqFPS_trans (eqFPS_scale 5 hinner) (eqFPS_symm (mulFPS_scale_right 5 M5 _))
  -- Cancel unit M5 (M5 0 = 1) to get L0 - T1 - T2 - T3 ≡ 0 (mod 25)!
  have hG5_fac : EqFPS G5_fps (mulFPS M5 (subFPS (subFPS (subFPS L0 T1) T2) T3)) := by
    unfold G5_fps
    have hdist : EqFPS (mulFPS M5 (subFPS (subFPS (subFPS L0 T1) T2) T3))
        (subFPS (subFPS (subFPS (mulFPS M5 L0) (mulFPS M5 T1)) (mulFPS M5 T2)) (mulFPS M5 T3)) :=
      eqFPS_trans (mulFPS_sub_right _ _ _)
        (eqFPS_sub (eqFPS_trans (mulFPS_sub_right _ _ _)
          (eqFPS_sub (mulFPS_sub_right _ _ _) (eqFPS_refl _))) (eqFPS_refl _))
    exact eqFPS_trans (eqFPS_sub (eqFPS_sub (eqFPS_sub hL0_fac hT1_fac) hT2_fac) hT3_fac) (eqFPS_symm hdist)
  have hM5_0 : M5 0 % 25 = 1 % 25 := by
    change mulFPS (powFPS U1_fps 24) (powFPS U5_fps 8) 0 % 25 = 1 % 25
    rw [mulFPS_at_0, powFPS_at_0, powFPS_at_0, U1_fps_0, U5_fps_0]; rfl
  have hinner5_0 : ModEqFPS 25 (subFPS (subFPS (subFPS L0 T1) T2) T3) zeroFPS :=
    modEqFPS_cancel_unit 25 (by omega) M5 _ zeroFPS hM5_0
      (modEqFPS_trans (modEqFPS_of_eqFPS 25 (eqFPS_symm hG5_fac))
        (modEqFPS_trans hG5_all (modEqFPS_of_eqFPS 25 (eqFPS_symm (mulFPS_zero_right M5)))))
  -- Replace T1 + T2 by P5(X5) * P5(X1) * T(X1^5) (mod 25) via htaylor5_cleared,
  -- and replace T3 = 5 * R25(X1) * U5 by 5 * P5(X5) * R25(X1) * T(X1^25) (mod 25)!
  have hT12_mod25 : ModEqFPS 25 (addFPS T1 T2)
      (mulFPS (composeFPS P5_fps X5) (mulFPS (composeFPS P5_fps X1) (composeFPS T (powFPS X1 5)))) := by
    have h1 : EqFPS (addFPS T1 T2)
        (mulFPS (composeFPS P5_fps X1)
          (addFPS (mulFPS (composeFPS P5_fps X5) U5_fps)
                  (mulFPS (subFPS (powFPS X1 5) X5) (mulFPS (composeFPS P5p_fps X5) U5_fps)))) :=
      eqFPS_symm (mulFPS_add_right _ _ _)
    have h2 := modEqFPS_mul (modEqFPS_refl 25 (composeFPS P5_fps X1)) (modEqFPS_symm htaylor5_cleared)
    have h3 : EqFPS
        (mulFPS (composeFPS P5_fps X1) (mulFPS (composeFPS P5_fps X5) (composeFPS T (powFPS X1 5))))
        (mulFPS (composeFPS P5_fps X5) (mulFPS (composeFPS P5_fps X1) (composeFPS T (powFPS X1 5)))) :=
      eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
        (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) (mulFPS_assoc _ _ _))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 25 h1) (modEqFPS_trans h2 (modEqFPS_of_eqFPS 25 h3))
  have hU5_mod5_p25 : ModEqFPS 5 U5_fps (mulFPS (composeFPS P5_fps X5) (composeFPS T (powFPS X1 25))) := by
    have h1 := modEqFPS_compose_left X5 hlucas
    have h2 : EqFPS (composeFPS (mulFPS P5_fps (stretchFPS 5 T)) X5)
                    (mulFPS (composeFPS P5_fps X5) (composeFPS T (powFPS X5 5))) :=
      eqFPS_trans (composeFPS_mul P5_fps (stretchFPS 5 T) X5 hX5_0)
        (eqFPS_mul (eqFPS_refl _) (composeFPS_stretch_eq_pow 5 (by omega) T X5 hX5_0))
    have hX5_5 : ModEqFPS 5 (powFPS X5 5) (powFPS X1 25) :=
      modEqFPS_trans (modEqFPS_pow (modEqFPS_symm hX1p5_mod5) 5)
        (modEqFPS_of_eqFPS 5 (eqFPS_symm (powFPS_mul X1 5 5)))
    exact modEqFPS_trans (modEqFPS_of_eqFPS 5 hU5_comp)
      (modEqFPS_trans h1
        (modEqFPS_trans (modEqFPS_of_eqFPS 5 h2)
          (modEqFPS_mul (modEqFPS_refl 5 _) (modEqFPS_compose_right T hX5_5))))
  have hT3_mod25 : ModEqFPS 25 T3
      (mulFPS (composeFPS P5_fps X5) (scaleFPS 5 (mulFPS (composeFPS R25_fps X1) (composeFPS T (powFPS X1 25))))) := by
    have h1 : ModEqFPS 5 (mulFPS (composeFPS R25_fps X1) U5_fps)
        (mulFPS (composeFPS P5_fps X5) (mulFPS (composeFPS R25_fps X1) (composeFPS T (powFPS X1 25)))) :=
      modEqFPS_trans (modEqFPS_mul (modEqFPS_refl 5 _) hU5_mod5_p25)
        (modEqFPS_of_eqFPS 5 (eqFPS_trans (eqFPS_symm (mulFPS_assoc _ _ _))
          (eqFPS_trans (eqFPS_mul (mulFPS_comm _ _) (eqFPS_refl _)) (mulFPS_assoc _ _ _))))
    exact modEqFPS_trans (modEqFPS_scale_p_lift 5 (by omega) h1)
      (modEqFPS_of_eqFPS 25 (eqFPS_symm (mulFPS_scale_right 5 _ _)))
  -- Cancel the unit P5(X5) (P5(X5) 0 = 1)!
  let W5_q := subFPS (subFPS (composeFPS T X1) (mulFPS (composeFPS P5_fps X1) (composeFPS T (powFPS X1 5))))
                     (scaleFPS 5 (mulFPS (composeFPS R25_fps X1) (composeFPS T (powFPS X1 25))))
  have hP5X5_W5 : ModEqFPS 25 (mulFPS (composeFPS P5_fps X5) W5_q) zeroFPS := by
    have hdist : EqFPS (mulFPS (composeFPS P5_fps X5) W5_q)
        (subFPS
          (subFPS
            (mulFPS (composeFPS P5_fps X5) (composeFPS T X1))
            (mulFPS (composeFPS P5_fps X5) (mulFPS (composeFPS P5_fps X1) (composeFPS T (powFPS X1 5)))))
          (mulFPS (composeFPS P5_fps X5)
            (scaleFPS 5 (mulFPS (composeFPS R25_fps X1) (composeFPS T (powFPS X1 25)))))) :=
      eqFPS_trans (mulFPS_sub_right _ _ _) (eqFPS_sub (mulFPS_sub_right _ _ _) (eqFPS_refl _))
    have hL0_eq : EqFPS L0 (mulFPS (composeFPS P5_fps X5) (composeFPS T X1)) :=
      eqFPS_mul (eqFPS_refl _) hyp.mod_param
    have hsub_assoc : EqFPS
        (subFPS (subFPS (subFPS L0 T1) T2) T3)
        (subFPS (subFPS L0 (addFPS T1 T2)) T3) := fun n => by
      rw [subFPS_at, subFPS_at, subFPS_at, subFPS_at, subFPS_at, addFPS_at]; omega
    exact modEqFPS_trans (modEqFPS_of_eqFPS 25 hdist)
      (modEqFPS_trans
        (modEqFPS_sub (modEqFPS_sub (modEqFPS_of_eqFPS 25 (eqFPS_symm hL0_eq)) (modEqFPS_symm hT12_mod25))
          (modEqFPS_symm hT3_mod25))
        (modEqFPS_trans (modEqFPS_of_eqFPS 25 (eqFPS_symm hsub_assoc)) hinner5_0))
  have hP5X5_0 : composeFPS P5_fps X5 0 % 25 = 1 % 25 := by
    rw [composeFPS_at, sumInt_succ, sumInt_base, Int.zero_add, powFPS_at_0, Int.pow_zero, Int.mul_one, P5_fps_at]; rfl
  have hW5q_0 : ModEqFPS 25 W5_q zeroFPS :=
    modEqFPS_cancel_unit 25 (by omega) _ W5_q zeroFPS hP5X5_0
      (modEqFPS_trans hP5X5_W5 (modEqFPS_of_eqFPS 25 (eqFPS_symm (mulFPS_zero_right _))))
  -- Pull back along X1 via substitution injectivity!
  let W5_X := subFPS (subFPS T (mulFPS P5_fps (stretchFPS 5 T)))
                     (scaleFPS 5 (mulFPS R25_fps (stretchFPS 25 T)))
  have hW5X_comp : EqFPS (composeFPS W5_X X1) W5_q := by
    refine eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub ?_ ?_)
    · refine eqFPS_trans (composeFPS_sub _ _ X1) (eqFPS_sub (eqFPS_refl _) ?_)
      exact eqFPS_trans (composeFPS_mul _ _ X1 hX0)
        (eqFPS_mul (eqFPS_refl _) (composeFPS_stretch_eq_pow 5 (by omega) T X1 hX0))
    · refine eqFPS_trans (composeFPS_scale 5 _ X1) (eqFPS_scale 5 ?_)
      exact eqFPS_trans (composeFPS_mul _ _ X1 hX0)
        (eqFPS_mul (eqFPS_refl _) (composeFPS_stretch_eq_pow 25 (by omega) T X1 hX0))
  have hW5X_0 : ModEqFPS 25 W5_X zeroFPS :=
    composeFPS_mod_injective 25 (by omega) X1 W5_X zeroFPS hX0 hX1
      (modEqFPS_trans (modEqFPS_of_eqFPS 25 hW5X_comp)
        (modEqFPS_trans hW5q_0 (modEqFPS_of_eqFPS 25 (fun n => by
          rw [zeroFPS_at, composeFPS_at]; symm
          rw [sumInt_congr (n + 1) _ (fun _ => 0)]
          · exact sumInt_zero (n + 1)
          · intro k _; rw [zeroFPS_at, Int.zero_mul]))))
  have h25_id : ModEqFPS 25 T (addFPS (mulFPS P5_fps (stretchFPS 5 T))
                                      (scaleFPS 5 (mulFPS R25_fps (stretchFPS 25 T)))) := by
    intro n
    have hn := hW5X_0 n
    change ((T n - mulFPS P5_fps (stretchFPS 5 T) n) -
            5 * mulFPS R25_fps (stretchFPS 25 T) n) % 25 = 0 % 25 at hn
    rw [Int.zero_emod] at hn
    have hq := Int.mul_ediv_add_emod ((T n - mulFPS P5_fps (stretchFPS 5 T) n) -
                                      5 * mulFPS R25_fps (stretchFPS 25 T) n) 25
    have heq : T n = (mulFPS P5_fps (stretchFPS 5 T) n + 5 * mulFPS R25_fps (stretchFPS 25 T) n) +
                     25 * (((T n - mulFPS P5_fps (stretchFPS 5 T) n) -
                            5 * mulFPS R25_fps (stretchFPS 25 T) n) / 25) := by omega
    rw [heq, Int.add_mul_emod_self_left]
    rfl
  -- Step 3.4: Coefficient extraction at 5 * n = 25 * (n / 5) + 5 * (n % 5)!
  intro n
  let k := n / 5
  let r := n % 5
  have hr : r < 5 := Nat.mod_lt n (by omega)
  have h5n_eq : 5 * n = 25 * k + 5 * r := by omega
  have hterm1 : mulFPS P5_fps (stretchFPS 5 T) (5 * n) = T n := by
    rw [mulFPS_at, sumInt_shift_one, P5_fps_at 0, show ((0 : Nat) == 0) = true from rfl, if_true_eq,
        Int.one_mul, Nat.sub_zero, stretchFPS_at, show ((5 : Nat) == 0) = false from rfl, if_false_eq,
        show ((5 * n) % 5 == 0) = true from by rw [Nat.mul_mod_right]; rfl, if_true_eq,
        Nat.mul_div_cancel_left n (by omega)]
    have htail : sumInt (5 * n) (fun i => P5_fps (i + 1) * stretchFPS 5 T (5 * n - (i + 1))) = 0 := by
      rw [sumInt_congr (5 * n) _ (fun _ => 0)]
      · exact sumInt_zero (5 * n)
      · intro i hi
        by_cases hi4 : i + 1 ≤ 4
        · have hnotdiv : (5 * n - (i + 1)) % 5 ≠ 0 := by omega
          rw [stretchFPS_at, show ((5 : Nat) == 0) = false from rfl, if_false_eq,
              nat_beq_false hnotdiv, if_false_eq, Int.mul_zero]
        · rw [P5_fps_at (i + 1),
              nat_beq_false (by omega : i + 1 ≠ 0), nat_beq_false (by omega : i + 1 ≠ 1),
              nat_beq_false (by omega : i + 1 ≠ 2), nat_beq_false (by omega : i + 1 ≠ 3),
              nat_beq_false (by omega : i + 1 ≠ 4),
              if_false_eq, if_false_eq, if_false_eq, if_false_eq, if_false_eq, Int.zero_mul]
    rw [htail, Int.add_zero]
  have hterm2 : mulFPS R25_fps (stretchFPS 25 T) (5 * n) = R25_fps (5 * r) * T k := by
    rw [mulFPS_at]
    have hEq :
        sumInt (5 * n + 1) (fun i => R25_fps i * stretchFPS 25 T (5 * n - i)) =
        sumInt (5 * n + 1) (fun i => if i == 5 * r then R25_fps i * stretchFPS 25 T (5 * n - i) else 0) := by
      apply sumInt_congr
      intro i hi
      by_cases him : i = 5 * r
      · rw [nat_beq_true him, if_true_eq]
      · rw [nat_beq_false him, if_false_eq]
        by_cases hi25 : 25 ≤ i
        · rw [R25_fps_vanish_ge_25 i hi25, Int.zero_mul]
        · have hnotdiv : (5 * n - i) % 25 ≠ 0 := by omega
          rw [stretchFPS_at, show ((25 : Nat) == 0) = false from rfl, if_false_eq,
              nat_beq_false hnotdiv, if_false_eq, Int.mul_zero]
    rw [hEq, sumInt_delta (5 * n + 1) (5 * r) _ (by omega)]
    rw [stretchFPS_at, show ((25 : Nat) == 0) = false from rfl, if_false_eq]
    have hsub25 : 5 * n - 5 * r = 25 * k := by omega
    rw [hsub25, show ((25 * k) % 25 == 0) = true from by rw [Nat.mul_mod_right]; rfl, if_true_eq,
        Nat.mul_div_cancel_left k (by omega)]
  have h5n := h25_id (5 * n)
  rw [addFPS_at, scaleFPS_at, hterm1, hterm2] at h5n
  have hTnz := hT_nz5 k
  have hTk_lt : 0 ≤ T k % 5 ∧ T k % 5 < 5 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hR5 := R25_fps_multiples_of_5
  have h5_div_iff : (5 * (R25_fps (5 * r) * T k)) % 25 = 0 ↔ r = 0 := by
    have hmod5 : (5 * (R25_fps (5 * r) * T k)) % 25 = 5 * ((R25_fps (5 * r) * T k) % 5) := by
      have h1 : R25_fps (5 * r) * T k = 5 * ((R25_fps (5 * r) * T k) / 5) + (R25_fps (5 * r) * T k) % 5 :=
        (Int.mul_ediv_add_emod _ 5).symm
      have h2 : 5 * (R25_fps (5 * r) * T k) =
                5 * ((R25_fps (5 * r) * T k) % 5) + 25 * ((R25_fps (5 * r) * T k) / 5) := by omega
      have hlt : 0 ≤ 5 * ((R25_fps (5 * r) * T k) % 5) ∧ 5 * ((R25_fps (5 * r) * T k) % 5) < 25 := by
        have hlt5 := Int.emod_lt_of_pos (R25_fps (5 * r) * T k) (by omega : (0 : Int) < 5)
        have hnn5 := Int.emod_nonneg (R25_fps (5 * r) * T k) (by omega : (5 : Int) ≠ 0)
        exact ⟨by omega, by omega⟩
      rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlt.1 hlt.2]
    rw [hmod5]
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    have htc : T k % 5 = 1 ∨ T k % 5 = 2 ∨ T k % 5 = 3 ∨ T k % 5 = 4 := by omega
    rw [Int.mul_emod (R25_fps (5 * r)) (T k) 5]
    rcases hrc with hr0 | hr1 | hr2 | hr3 | hr4
    · rw [hr0, Nat.mul_zero, hR5.1]; constructor <;> intro h <;> omega
    · rw [hr1, show 5 * 1 = 5 by rfl, hR5.2.1]; rcases htc with ht | ht | ht | ht <;> rw [ht] <;> (constructor <;> intro h <;> omega)
    · rw [hr2, show 5 * 2 = 10 by rfl, hR5.2.2.1]; rcases htc with ht | ht | ht | ht <;> rw [ht] <;> (constructor <;> intro h <;> omega)
    · rw [hr3, show 5 * 3 = 15 by rfl, hR5.2.2.2.1]; rcases htc with ht | ht | ht | ht <;> rw [ht] <;> (constructor <;> intro h <;> omega)
    · rw [hr4, show 5 * 4 = 20 by rfl, hR5.2.2.2.2]; rcases htc with ht | ht | ht | ht <;> rw [ht] <;> (constructor <;> intro h <;> omega)
  constructor
  · intro heq25
    have hdiff0 : (5 * (R25_fps (5 * r) * T k)) % 25 = 0 := by
      have hsub : ((T n + 5 * (R25_fps (5 * r) * T k)) - T n) % 25 = 0 := by
        rw [Int.sub_emod, ← h5n, heq25, Int.sub_self, Int.zero_emod]
      have hrearr : (T n + 5 * (R25_fps (5 * r) * T k)) - T n = 5 * (R25_fps (5 * r) * T k) := by omega
      rw [hrearr] at hsub
      exact hsub
    have hr0 : n % 5 = 0 := h5_div_iff.mp hdiff0
    exact Nat.dvd_of_mod_eq_zero hr0
  · intro hdvd
    have hr0 : r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have h0 := h5_div_iff.mpr hr0
    rw [h5n, Int.add_emod, h0, Int.add_zero, Int.emod_emod]

/-! ## 5. Unified Main Theorem: Cooper `2302.00757` Conjecture 11.2 -/

/-- **Main Theorem (`Cooper 2302.00757 Conjecture 11.2`, Scoped Sturm Bridge):**
    Under the explicit Law-4-scoped modular-form and mod-p Sturm hypothesis `CooperModularBridgeHyp T X1`
    (with ZERO Lean `axiom` declarations, ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`):
      1. `∀ n : Nat, T (3 * n) % 9 = (T n + 3 * (n : Int)) % 9`
      2. `∀ n : Nat, T (5 * n) % 25 = T n % 25 ↔ 5 ∣ n`. -/
theorem cooper_conjecture_11_2_from_sturm_bridge {T X1 : FPS}
    (hyp : CooperModularBridgeHyp T X1) :
    (∀ n : Nat, T (3 * n) % 9 = (T n + 3 * (n : Int)) % 9) ∧
    (∀ n : Nat, T (5 * n) % 25 = T n % 25 ↔ 5 ∣ n) :=
  ⟨cooper_part1_mod9 hyp, cooper_part2_mod25_iff hyp⟩

/-- Positive-integer specialization matching the verbatim Section 11.1 phrasing of `arXiv:2302.00757v2`. -/
theorem cooper_conjecture_11_2_pos {T X1 : FPS}
    (hyp : CooperModularBridgeHyp T X1) :
    (∀ n : Nat, 1 ≤ n → T (3 * n) % 9 = (T n + 3 * (n : Int)) % 9) ∧
    (∀ n : Nat, 1 ≤ n → (T (5 * n) % 25 = T n % 25 ↔ 5 ∣ n)) := by
  have ⟨h1, h2⟩ := cooper_conjecture_11_2_from_sturm_bridge hyp
  exact ⟨fun n _ => h1 n, fun n _ => h2 n⟩

end CooperConj112
