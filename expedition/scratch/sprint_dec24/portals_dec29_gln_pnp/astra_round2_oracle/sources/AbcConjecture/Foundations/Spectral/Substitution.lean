module

public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire
public import AbcConjecture.Foundations.Spectral.Plane
import AbcConjecture.Foundations.Spectral.Substitution.PartialFractions
import AbcConjecture.Foundations.Spectral.Substitution.Powers

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {X Y : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

def PFun.RealApprox {P : Type} (F : PFun P) (x : (∀ v, X v) → ℚ) (y : Λ → P) (s H c : ℝ) : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ θ : ℝ, ∃ (D : (∀ v, Fin l → X v) → ℚ) (Z : (∀ v, Fin l → X v) → ℤ),
    (∀ z, |θ * pw l x z - D z - Z z| ≤ Real.exp (-c * l)) ∧ (∀ z, |(D z : ℝ)| ≤ Real.exp (H * l)) ∧
      F.val (at' D y) ≤ s * l

private theorem tensorPow_wires (Q : Type) [DecidableEq Q] (l : ℕ) : pw l (crossingWiresTensor Q) = crossingWiresTensor (Fin l → Q) := by
  funext z
  simp only [pw, crossingWiresTensor, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff]
  exact if_congr forall_comm rfl rfl

private theorem wire_approximant_lower_bound_axisEnd (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MonotoneModOne → ∀ s : ℝ,
      F.Near (crossingWiresTensor Q) axisEnd (1 / 2) (1 / (Fintype.card Q : ℝ) ^ 6) ((Fintype.card Q : ℝ) ^ K) s →
      8 * ((4 - ε) * Real.log (Fintype.card Q)) ≤ s := by
  obtain ⟨q₀, hq₀⟩ := crossing_wires_not_shortened K ε hε
  refine ⟨q₀, fun Q _ _ hQ F hF s ⟨D, Z, h1, h2, h3⟩ => ?_⟩
  obtain ⟨G, hG, hmod⟩ := F.exists_similar (fun p => !₂[0, -3] + (8 : ℝ) • p) (c := 8) (by norm_num) fun p q => by
    rw [dist_add_left, dist_smul₀]
    norm_num
  have hpos : (fun p : E2 => !₂[0, -3] + (8 : ℝ) • p) ∘ unitEnd = axisEnd := funext fun l => by
    ext i
    by_cases hi : i = l.1 <;> cases hl : l.2 <;> simp [unitEnd, axisEnd, hi, hl]
  have hval := hG (at' D unitEnd)
  rw [PFun.comap_val, hpos] at hval
  have := hq₀ Q hQ G (hmod _ hF) D Z (fun z => by simpa only [one_div_mul_eq_div] using h1 z) h2
  linarith

private theorem near_tensorPow_wires (F : Flat) (pos : Λ → E2) (e : Leg → Λ) {Q : Type} [Fintype Q] [DecidableEq Q]
    [Nonempty Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ} (hb : Integral b) {B s H c η acc : ℝ} {l J : ℕ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hη : 0 ≤ η) (hJ : (J : ℝ) ≤ Real.exp (η * l))
    (h : ApproxMod1 (1 / 2) acc J (pw l (push e (crossingWiresTensor Q))) (pw l (kr x b)))
    (ha : ∀ θ, F.Near (pw l x) pos θ (Real.exp (-c * l)) (Real.exp (H * l)) (s * l)) :
    F.Near (crossingWiresTensor (Fin l → Q)) (pos ∘ e) (1 / 2) (acc + Real.exp ((η + 3 * B - c) * l))
      (Real.exp ((η + 3 * B + H) * l)) ((s + F.val (at' b pos) + F.g pos * η) * l) := by
  have hcard := Subst.card_pi_fin_prod_le_exp hX hY l
  have hlog : Real.log J ≤ η * l := by
    rcases J.eq_zero_or_pos with rfl | hJ0
    · simpa using mul_nonneg hη l.cast_nonneg
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.2 hJ0)).2 hJ
  have hgrow : ∀ a : ℝ, J * (Fintype.card (∀ v, Fin l → X v × Y v) * (Real.exp (a * l) * Real.exp B ^ l)) ≤
      Real.exp ((η + 3 * B + a) * l) := fun a => by
    calc _ ≤ Real.exp (η * l) * (Real.exp (2 * B * l) * (Real.exp (a * l) * Real.exp B ^ l)) := by gcongr
      _ = _ := by
        simp only [← Real.exp_nat_mul, ← Real.exp_add]
        ring_nf
  have h1 := PFun.Near.of_approxMod1 h fun θ => (ha θ).near_tensorPow_kronecker hb hb'
  have h2 := h1.sub (S := push e (crossingWiresTensor (Fin l → Q))) (fun _ w i leg => w leg i) fun z => by
    rw [← tensorPow_wires]
    rfl
  refine (h2.of_push e fun _ _ => Classical.arbitrary Q).mono ?_ (hgrow H) ?_
  · simpa only [sub_eq_add_neg] using add_le_add_right (hgrow (-c)) acc
  · linarith [mul_le_mul_of_nonneg_left hlog (F.g_nonneg pos)]

theorem Flat.subst (F : Flat) (hF : F.MonotoneModOne) (pos : Λ → E2) (e : Leg → Λ) (he : ∀ l, pos (e l) = axisEnd l)
    {Q : Type} [Fintype Q] [DecidableEq Q] [Nontrivial Q] {x : (∀ v, X v) → ℚ} {b : (∀ v, Y v) → ℚ}
    (hb : Integral b) (h : TensorLeModOne ThresholdClass.any (push e (crossingWiresTensor Q)) (kr x b)) {B s H c : ℝ}
    (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B)
    (hb' : ∀ z, |(b z : ℝ)| ≤ Real.exp B) (hQ : Real.log (Fintype.card Q) ≤ B) (hc : 10 * B ≤ c)
    (ha : F.RealApprox x pos s H c) : 32 * Real.log (Fintype.card Q) ≤ s + F.val (at' b pos) := by
  have hQ2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.one_lt_card
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : Real.log 2 ≤ Real.log (Fintype.card Q) := Real.log_le_log two_pos hQ2
  have hg := F.g_nonneg pos
  have key : ∀ η, 0 < η → η ≤ Real.log 2 / 2 →
      8 * ((4 - η) * Real.log (Fintype.card Q)) ≤ s + F.val (at' b pos) + F.g pos * η := fun η hη hη' => by
    obtain ⟨q₀, hq₀⟩ := wire_approximant_lower_bound_axisEnd (|η + 3 * B + H| / Real.log 2) η hη
    obtain ⟨n₀, -, hn₀⟩ := h η hη
    obtain ⟨l, hl, hl2, hlq, hln⟩ := (ha.and_eventually ((eventually_ge_atTop 2).and ((eventually_ge_atTop q₀).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (n₀ (7 * B + 1)))))).exists
    obtain ⟨J, hJ, hrel⟩ := hn₀ (7 * B + 1) (by linarith) l hln (1 / 2)
    have hl2' : (2 : ℝ) ≤ l := by exact_mod_cast hl2
    have hcard : (Fintype.card (Fin l → Q) : ℝ) = Real.exp (Real.log (Fintype.card Q) * l) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
      simp
    have hnear := near_tensorPow_wires F pos e hb hX hY hb' hη.le hJ hrel hl
    rw [show pos ∘ e = axisEnd from funext he] at hnear
    have hmain := hq₀ (Fin l → Q) ?_ F hF _ (hnear.mono ?_ ?_ le_rfl)
    · rw [hcard, Real.log_exp] at hmain
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < l)
      linarith
    · rw [Fintype.card_fun, Fintype.card_fin]
      exact hlq.trans (Nat.lt_pow_self Fintype.one_lt_card).le
    ·
      have hhalf : ∀ a : ℝ, a ≤ η - 7 * B → Real.exp (a * l) ≤ 1 / (Fintype.card (Fin l → Q) : ℝ) ^ 6 / 2 := by
        intro a ha
        rw [hcard, ← Real.exp_nat_mul, one_div, ← Real.exp_neg, ← Real.exp_log two_pos, ← Real.exp_sub,
          Real.exp_le_exp]
        push_cast
        have h1 : (a + 6 * Real.log (Fintype.card Q)) * l ≤ -(Real.log 2 / 2) * l := by gcongr; linarith
        nlinarith
      linarith [hhalf (-(7 * B + 1)) (by linarith), hhalf (η + 3 * B - c) (by linarith)]
    · rw [hcard, ← Real.exp_mul, Real.exp_le_exp, mul_right_comm]
      gcongr
      refine (le_abs_self _).trans ?_
      rw [← mul_div_assoc, le_div_iff₀ hlog2, mul_comm]
      gcongr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < 8 * Real.log (Fintype.card Q) + F.g pos := by linarith
  have h1 := key (min (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos))) (by positivity) (min_le_left ..)
  have h2 := (le_div_iff₀ hA).1 (min_le_right (Real.log 2 / 2) (ε / (8 * Real.log (Fintype.card Q) + F.g pos)))
  linarith

private theorem eventually_le_mul (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, A ≤ ε * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop A

theorem Flat.Approximable.realApprox {F : Flat} {x : Placed E2} {S : Finset ℕ} {s H c : ℝ}
    (h : F.Approximable x S s H c) (hx : Integral x.T) (hS : ∀ p ∈ S, p.Prime) {ε : ℝ} (hε : 0 < ε) :
    F.RealApprox x.T x.y (max s 0 + ε) (H + ε) c := by
  refine (Frequently.and_eventually h ((eventually_le_mul (Real.log #S) hε).and
    (eventually_le_mul (F.g x.y * Real.log #S) hε))).mono ?_
  rintro m ⟨⟨b, w, hw, hprod⟩, hS1, hS2⟩ θ
  have hs0 : 0 ≤ max s 0 * m := mul_nonneg (le_max_right ..) m.cast_nonneg
  have key := PFun.Near.approx_of_coprime_congruences (F := F.toPFun) (y := x.y) (δ := Real.exp (-c * m)) S (q := fun p => p ^ b p)
    (fun p hp => pow_pos (hS p hp).pos _)
    (fun p hp p' hp' hne => Nat.coprime_pow_primes _ _ (hS p hp) (hS p' hp') hne) (hx.pw m)
    (fun p hp z => by simpa only [Nat.cast_pow] using (hw p hp).2.2.1 z) (fun p hp => (hw p hp).2.1) hs0
    (fun p hp => ?_) (fun z => ?_) θ
  · refine key.mono le_rfl ?_ (by linarith)
    rw [add_mul, Real.exp_add, mul_comm]
    gcongr
    exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hS1)
  · by_cases h0 : w p = 0
    · rwa [h0, F.zero]
    · exact ((hw p hp).2.2.2 h0).trans (mul_le_mul_of_nonneg_right (le_max_left ..) m.cast_nonneg)
  · rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
    simpa only [Nat.cast_pow] using hprod z

theorem PFun.RealApprox.restrict {P : Type} {F : PFun P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c : ℝ}
    (h : F.RealApprox x y s H c) (A : ∀ v, Finset (X v)) :
    F.RealApprox (fun z : ∀ v, A v => x fun v => z v) y s H c :=
  Frequently.mono h fun _ hl θ => PFun.Near.sub (hl θ) (fun _ w i => w i) fun _ => rfl

theorem PFun.RealApprox.move {P : Type} {F : PFun P} {x : (∀ v, X v) → ℚ} {y : Λ → P} {s H c N r : ℝ}
    (h : F.RealApprox x y s H c) (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (y' : Λ → P) (hr : 0 ≤ r)
    (hy : ∀ v, F.d (y v) (y' v) ≤ r) : F.RealApprox x y' (s + r * N) H c :=
  Frequently.mono h fun l hl θ =>
    (PFun.Near.move (hl θ) (Subst.sum_log_card_fin_fun_le hN l) y' hr hy).mono le_rfl le_rfl (le_of_eq (by ring))

theorem PFun.RealApprox.push {P Λ' : Type} [Fintype Λ'] [DecidableEq Λ'] {F : PFun P} {x : (∀ v, X v) → ℚ}
    (f : Λ → Λ') {y : Λ' → P} {s H c : ℝ} (h : F.RealApprox x (y ∘ f) s H c) :
    F.RealApprox (AbcFoundations.push f x) y s H c :=
  Frequently.mono h fun _ hl θ => PFun.Near.reads f (hl θ) (fun v w i => w i v) fun _ => rfl

theorem PFun.RealApprox.pw {P : Type} {F : PFun P} {x : (∀ v, X v) → ℚ} (hx : Integral x) {y : Λ → P} {s H c : ℝ}
    (h : F.RealApprox x y s H c) {ϱ : ℕ} (hϱ : 0 < ϱ) {ε : ℝ} (hε : 0 < ε) :
    F.RealApprox (AbcFoundations.pw ϱ x) y (ϱ * s + ε) (ϱ * H + ε) (ϱ * c - ε) := by
  obtain ⟨A, hA, hxA⟩ := Subst.exists_abs_le_exp x
  set K := ϱ * (|s| + |H| + |c| + A + F.val (at' x y)) with hK
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (eventually_le_mul K hε)
  refine frequently_atTop.2 fun L => ?_
  obtain ⟨m, hm, hnear⟩ := frequently_atTop.1 h (max L L₀ * ϱ)
  obtain ⟨l, r, hr, hmr⟩ : ∃ l r, r ≤ ϱ ∧ m + r = l * ϱ :=
    ⟨m / ϱ + 1, ϱ - m % ϱ, Nat.sub_le .., by
      have := Nat.mod_lt m hϱ
      have := Nat.div_add_mod' m ϱ
      rw [add_mul]
      omega⟩
  have hl : max L L₀ ≤ l := Nat.le_of_mul_le_mul_right (hm.trans (Nat.le.intro hmr)) hϱ
  have hKl := hL₀ l (le_of_max_le_right hl)
  have hm' : (m : ℝ) = l * ϱ - r := eq_sub_of_add_eq (by exact_mod_cast hmr)
  have hF := F.nonneg (at' x y)
  have hrK : r * (|s| + |H| + |c| + A + F.val (at' x y)) ≤ K := by
    rw [hK]
    gcongr
  have hpad : ∀ a : ℝ, a ≤ |s| + |H| + |c| + A + F.val (at' x y) → r * a ≤ ε * l := fun a ha =>
    (mul_le_mul_of_nonneg_left ha r.cast_nonneg).trans (hrK.trans hKl)
  have hs := abs_nonneg s
  have hH := abs_nonneg H
  have hc := abs_nonneg c
  refine ⟨l, le_of_max_le_left hl, fun θ => (PFun.Near.pad (hnear θ) hx hxA hmr).mono ?_ ?_ ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (c + A) (by linarith [le_abs_self c])]
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, hm']
    linarith [hpad (-H + A) (by linarith [neg_le_abs H])]
  · rw [hm']
    linarith [hpad (-s + F.val (at' x y)) (by linarith [neg_le_abs s])]

end AbcFoundations
