import PCurvature.ZeroEstimate.Tangent.TrivialDeformation
import PCurvature.ZeroEstimate.Tangent.Laurent
import Mathlib.Data.Nat.Choose.Lucas

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial
open HahnSeries (single)
open scoped LaurentSeries PowerSeries

variable {κ A ι : Type} [Field κ] [CommRing A] [Fintype ι] [DecidableEq ι] {p c : ℕ}

structure Inverse (c : ℕ) (H J : Matrix ι ι A⸨X⸩) : Prop where
  left : Ord (-c) H
  right : Ord (-c) J
  mul : Ord (4 * c + 1) (H * J - 1)
  mul' : Ord (4 * c + 1) (J * H - 1)

variable {H J : Matrix ι ι κ⸨X⸩}

theorem Inverse.ord_succ (inv : Inverse c H J) (φ : κ →+* A) (l : Aˣ) {ν : ℤ} (hl : ∀ j, ν - 2 * c ≤ j → j < 0 → l ^ j ≠ 1)
    (hν : ν + 2 * c < 0) {v : Matrix ι ι κ⸨X⸩} (hv : Ord ν v) {M : Matrix ι ι A⸨X⸩}
    (hM : Ord (4 * c + 1) (M - H.map (scale φ l) * J.map (lmap φ)))
    (h : Ord (ν + (4 * c + 1)) (v.map (scale φ l) * M - M * v.map (lmap φ))) : Ord (ν + 1) v := by
  have hw := (inv.right.mul hv).mul inv.left
  have h1 := (h.sub ((hv.scale φ l).mul hM)).add (hM.mul (hv.lmap φ)).mono
  have h2 : Ord (ν + 2 * c + 1) ((J * v * H).map (scale φ l) - (J * v * H).map (lmap φ)) := by
    convert (((((inv.right.scale φ l).mul h1).mul (inv.left.lmap φ)).mono (b := ν + 2 * c + 1)).sub
      ((hw.scale φ l).mul (inv.mul'.lmap φ)).mono).add ((inv.mul'.scale φ l).mul (hw.lmap φ)).mono using 1
    simp only [← RingHom.mapMatrix_apply, map_mul, map_sub, map_one]
    noncomm_ring
  have h3 : Ord (ν + 2 * c + 1) (J * v * H) := fun a b j hj => by
    by_contra h0
    have := mt (hw a b j) h0
    refine hl j (by omega) (by omega) (Units.ext (((Ne.isUnit h0).map φ).mul_left_injective ?_))
    simpa only [Matrix.sub_apply, Matrix.map_apply, HahnSeries.coeff_sub, coeff_scale, coeff_lmap, sub_eq_zero, Units.val_one, one_mul]
      using h2 a b j hj
  convert ((((inv.left.mul h3).mul inv.right).mono (b := ν + 1)).sub (((inv.mul.mul hv).mul inv.left).mul inv.right).mono).sub
    (hv.mul inv.mul).mono using 1
  noncomm_ring

theorem sq_dvd [CharP κ p] (hp : p.Prime) {n : ℕ} (h : (PowerSeries.X : κ⟦X⟧) ^ (p + 1) ∣ (1 + PowerSeries.X) ^ n - 1) : p ^ 2 ∣ n := by
  have := Fact.mk hp
  have h' (i : ℕ) (h0 : i ≠ 0) (hi : i ≤ p) : p ∣ n.choose i := by
    have := PowerSeries.X_pow_dvd_iff.1 h i (by omega)
    rw [show (1 + PowerSeries.X : κ⟦X⟧) ^ n = ((1 + X) ^ n : κ[X]) by simp, map_sub, coeff_coe, coeff_one_add_X_pow] at this
    simpa [h0, CharP.cast_eq_zero_iff κ p] using this
  obtain ⟨m, rfl⟩ : p ∣ n := by simpa using h' 1 one_ne_zero hp.one_le
  have := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * m) (k := p)
  rw [sq]
  exact mul_dvd_mul_left _ (by simpa [hp.pos] using (this.dvd_iff dvd_rfl).1 (h' p hp.ne_zero le_rfl))

def Bounded (p : ℕ) (q : κ[X]) (G G' : ℕ → Matrix ι ι κ[X]) (s : κ) (e : ℤ) (C : ℕ) : Prop :=
  ∀ (f : Matrix ι ι κ[X]) (g : κ[X]) (D : ℕ), g ≠ 0 → g.natDegree ≤ D → (∀ a b, (f a b).natDegree ≤ D) → e.natAbs * D + C < p ^ 2 →
    Exact p q G G' f g → ∀ a b, f a b ≠ 0 → e * mult s e g ≤ e * mult s e (f a b) + C

variable [CharP κ p] {q : κ[X]} {G G' : ℕ → Matrix ι ι κ[X]} {s : κ} {e : ℤ}

theorem Inverse.bounded (inv : Inverse c H J) (hp : p.Prime) (he : e ≠ 0) {ρ : κ⸨X⸩} (hρ : ρ * loc s e q = single e 1) (l : κ⟦X⟧ˣ)
    (hl : (l ^ e).val = 1 + PowerSeries.X) {C' : ℕ}
    (hG : ∀ i ≤ p, Ord (4 * c + 1) (ρ ^ i • (G i).map (loc s e) - H.map (twist (.id κ) fun n => PowerSeries.coeff i (l ^ n).val) * J))
    (hG' : ∀ i ≤ p, Ord (-C') (ρ ^ i • (G' i).map (loc s e))) : Bounded p q G G' s e (C' + 4 * c) := by
  intro f g D g0 hg hf hD ex
  obtain ⟨A, _, π, hπ⟩ : ∃ (A : Type) (_ : CommRing A) (π : κ⟦X⟧ →+* A), ∀ y, π y = 0 ↔ PowerSeries.X ^ (p + 1) ∣ y :=
    ⟨_, _, Ideal.Quotient.mk (.span {PowerSeries.X ^ (p + 1)}), fun y => Ideal.Quotient.eq_zero_iff_dvd _ _⟩
  let φ := π.comp PowerSeries.C
  let u := Units.map π.toMonoidHom l
  have hu (n : ℤ) : (u ^ n).val = π (l ^ n).val := by rw [← map_zpow]; rfl
  let ev : κ[X][X] →+* A⸨X⸩ := eval₂RingHom ((lmap φ).comp (loc s e)) (single 0 (π PowerSeries.X) * lmap φ ρ)
  have evC (k : κ[X]) : ev (C k) = lmap φ (loc s e k) := eval₂_C ..
  have evX : ev X = single 0 (π PowerSeries.X) * lmap φ ρ := eval₂_X ..
  have evS (k : κ[X]) : ev (shift q k) = scale φ u (loc s e k) := by
    refine RingHom.congr_fun (ringHom_ext (by simp [shift, evC]) ?_ : ev.comp (shift q) = (scale φ u).comp (loc s e)) k
    rw [RingHom.comp_apply, show shift q X = C q * X + C X by simp [shift], map_add, map_mul, evC, evC, evX, mul_comm, mul_assoc, ← map_mul, hρ]
    simp [hu, hl]; abel
  let sum (M : ℕ → Matrix ι ι κ⸨X⸩) := ∑ i ∈ Finset.range (p + 1), (single 0 (π PowerSeries.X ^ i) : A⸨X⸩) • (M i).map (lmap φ)
  have ord {M : ℕ → Matrix ι ι κ⸨X⸩} {n : ℤ} (h : ∀ i ≤ p, Ord n (M i)) : Ord n (sum M) :=
    Finset.sum_induction _ _ (fun _ _ => Ord.add) Ord.zero fun i hi =>
      (((h i (Finset.mem_range_succ_iff.1 hi)).lmap φ).smul (van_single 0 _)).mono
  have evT (G : ℕ → Matrix ι ι κ[X]) : (transport p G).map ev = sum fun i => ρ ^ i • (G i).map (loc s e) := Matrix.ext fun a b => by
    simp only [transport, sum, Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← C_mul_X_pow_eq_monomial, map_mul, map_pow, evC, evX, mul_pow, HahnSeries.single_pow, nsmul_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hH : H.map (scale φ u) = sum fun i => H.map (twist (.id κ) fun n => PowerSeries.coeff i (l ^ n).val) := by
    have (y : κ⟦X⟧) : π y = π (∑ i ∈ Finset.range (p + 1), PowerSeries.X ^ i * PowerSeries.C (PowerSeries.coeff i y)) := by
      rw [← sub_eq_zero, ← map_sub, hπ, PowerSeries.X_pow_dvd_iff]
      intro i hi
      simp [PowerSeries.coeff_X_pow, Nat.le_of_lt_succ hi]
    ext a b n
    rw [Matrix.map_apply, coeff_scale, hu, this]
    simp [sum, Matrix.sum_apply, Finset.sum_mul, φ, mul_assoc]
  have hM : Ord (4 * c + 1) ((transport p G).map ev - H.map (scale φ u) * J.map (lmap φ)) := by
    convert ord hG using 1
    simp only [evT, hH, sum, map_sub', Matrix.map_mul, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Matrix.smul_mul]
  obtain ⟨l0, og⟩ := order_loc s he g0
  obtain ⟨v, hv⟩ : ∃ v : Matrix ι ι κ⸨X⸩, ∀ a b, loc s e (f a b) = loc s e g * v a b :=
    ⟨fun a b => loc s e (f a b) / loc s e g, fun a b => (mul_div_cancel₀ _ l0).symm⟩
  have key : v.map (scale φ u) * (transport p G).map ev - (transport p G).map ev * v.map (lmap φ) = (transport p G').map ev := by
    have h0 : (defect p q G G' f g).map ev = 0 := Matrix.ext fun a b => by
      obtain ⟨w, hw⟩ := ex a b
      have : π PowerSeries.X ^ (p + 1) = 0 := by rw [← map_pow, hπ]
      rw [Matrix.map_apply, hw, map_mul, map_pow, evX, mul_pow, HahnSeries.single_pow, this]; simp
    have h1 : (f.map (shift q)).map ev = scale φ u (loc s e g) • v.map (scale φ u) := Matrix.ext fun a b => by simp [evS, hv]
    have h2 : (f.map C).map ev = lmap φ (loc s e g) • v.map (lmap φ) := Matrix.ext fun a b => by simp [evC, hv]
    rw [← sub_eq_zero, ← ((l0.isUnit.map (lmap φ)).mul (l0.isUnit.map (scale φ u))).smul_eq_zero, ← h0]
    simp only [defect, map_sub', map_smul', Matrix.map_mul, h1, h2, map_mul, evC, evS, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul,
      mul_comm (scale φ u _)]
  have ov {a b : ι} (h : f a b ≠ 0) : v a b ≠ 0 ∧ e * mult s e (f a b) = e * mult s e g + (v a b).order := by
    obtain ⟨h1, h2⟩ := order_loc s he h
    rw [hv] at h1 h2
    exact ⟨right_ne_zero_of_mul h1, by rw [← h2, HahnSeries.order_mul l0 (right_ne_zero_of_mul h1), og]⟩
  have start : Ord (-(e.natAbs * D : ℕ)) v := fun a b => by
    by_cases h : f a b = 0
    · obtain h : v a b = 0 := by simpa [h, l0] using hv a b
      simp [Van, h]
    have h1 := (mult_le s e g).trans hg
    have h2 := (mult_le s e (f a b)).trans (hf a b)
    have : (v a b).order.natAbs ≤ e.natAbs * D := by
      rw [show (v a b).order = e * (mult s e (f a b) - mult s e g) by linarith [(ov h).2], Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (van_order _).mono (by omega)
  generalize e.natAbs * D = N at start hD
  have all (n : ℕ) : n + C' + 4 * c ≤ N → Ord (n - N) v := by
    induction n with
    | zero => exact fun _ => start.mono
    | succ n ih =>
      refine fun hn => (inv.ord_succ φ u (fun j h1 h2 h => ?_) (by omega) (ih (by omega)) hM ?_).mono
      · have : (u ^ e) ^ j.natAbs = 1 := by rw [pow_natAbs_eq_one, zpow_comm, h, one_zpow]
        have := congr_arg Units.val this
        rw [Units.val_pow_eq_pow_val, hu, hl, ← map_pow, Units.val_one, ← π.map_one, ← sub_eq_zero, ← map_sub, hπ] at this
        have := Nat.le_of_dvd (by omega) (sq_dvd hp this)
        omega
      · rw [key, evT]; exact (ord hG').mono
  have final : Ord (-(C' + 4 * c : ℕ)) v := by
    by_cases h : C' + 4 * c ≤ N
    exacts [(all (N - (C' + 4 * c)) (by omega)).mono, start.mono]
  exact fun a b h => by linarith [(final a b).le_order (ov h).1, (ov h).2]

theorem bounded_ordinary (hp : p.Prime) (hq : q.eval s ≠ 0) (h0 : G 0 = 1) : Bounded p q G G' s 1 0 := by
  obtain ⟨l0, oq⟩ := order_loc s one_ne_zero (P := q) (by rintro rfl; simp at hq)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * loc s 1 q = single 1 1 := ⟨_, div_mul_cancel₀ _ l0⟩
  have van : Van 1 ρ := (van_order ρ).mono <| by
    have := HahnSeries.order_mul (left_ne_zero_of_mul (hρ ▸ HahnSeries.single_ne_zero one_ne_zero)) l0
    rw [hρ, oq, HahnSeries.order_single one_ne_zero] at this
    simpa [mult, rootMultiplicity_eq_zero hq] using this.le
  have ord (M : Matrix ι ι κ[X]) : Ord 0 (M.map (loc s 1)) := fun a b => (van_loc s 1 _).mono (by omega)
  have one : Ord (-(0 : ℕ)) (1 : Matrix ι ι κ⸨X⸩) := by simpa using ord 1
  have unit : IsUnit (1 + PowerSeries.X : κ⟦X⟧) := by simp [PowerSeries.isUnit_iff_constantCoeff]
  refine Inverse.bounded (C' := 0) ⟨one, one, by simp [Ord.zero], by simp [Ord.zero]⟩ hp one_ne_zero hρ unit.unit (by simp) (fun i _ => ?_)
    fun i _ => ((ord _).smul (van.pow i)).mono
  have : (1 : Matrix ι ι κ⸨X⸩).map (twist (.id κ) fun n => PowerSeries.coeff i (unit.unit ^ n).val) = if i = 0 then 1 else 0 := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_map (map_zero _), ← HahnSeries.single_zero_one, twist_single]
    split_ifs <;> simp [*]
  rw [this]
  split_ifs with hi
  · simp [hi, h0, Ord.zero]
  · rw [zero_mul, sub_zero]; exact ((ord _).smul (van.pow i)).mono

end PCurvatureTheory.Zero.Tangent
