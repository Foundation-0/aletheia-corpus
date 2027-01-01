import Erdos1183.TerminalGroup

/-! Order of a weight modulo a dominant step and exact lower bounds
for the number of multipliers landing in a short initial arc. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {d u q D : ℕ}

/-- Additive order of u modulo d. -/
def period (d u : ℕ) : ℕ := d / Nat.gcd d u

theorem period_mul (d u : ℕ) : period d u * Nat.gcd d u = d :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left d u)

theorem period_pos (hd : 0 < d) (u : ℕ) : 0 < period d u :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

theorem period_zero (d u : ℕ) : d ∣ period d u * u := by
  obtain ⟨t,ht⟩ := Nat.gcd_dvd_right d u
  refine ⟨t,?_⟩
  calc
    period d u * u = period d u * (Nat.gcd d u * t) := congrArg (period d u * ·) ht
    _ = d*t := by rw [← Nat.mul_assoc,period_mul]

theorem period_dvd (hd : 0 < d) (h : d ∣ q*u) : period d u ∣ q := by
  have he : q*u ≡ 0*u [MOD d] := by rw [Nat.zero_mul]; exact h.modEq_zero_nat
  exact Nat.modEq_zero_iff_dvd.mp (he.cancel_right_div_gcd hd)

theorem period_iff (hd : 0 < d) : period d u ∣ q ↔ d ∣ q*u := by
  refine ⟨?_,period_dvd hd⟩
  rintro ⟨r,rfl⟩
  rw [Nat.mul_right_comm]
  exact dvd_mul_of_dvd_left (period_zero _ _) _

def arc (d D u : ℕ) : Finset ℕ :=
  (range d).filter fun j => 0 < (j*u)%d ∧ D*((j*u)%d) ≤ d

@[simp] theorem mem_arc {j : ℕ} :
    j ∈ arc d D u ↔ j < d ∧ 0 < (j*u)%d ∧ D*((j*u)%d) ≤ d := by
  simp [arc]

theorem arc_embedding (hd : 0 < d) (hD : 1 < D) :
    Nat.gcd d u * (period d u / D) ≤ (arc d D u).card := by
  let b := period d u
  let c := Nat.gcd d u
  let N := b/D
  have hb : 0 < b := period_pos hd u
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hd
  have hb' : b*c = d := period_mul d u
  have hD' : 0 < D := by omega
  have hlt : N < b := Nat.div_lt_self hb hD
  have hle : D*N ≤ b := Nat.mul_div_le _ _
  have ht : ∀ i < N, ∃ j < b, j*u ≡ (i+1)*c [MOD d] := by
    intro i _
    exact lift_multiple hb (period_zero d u) (dvd_mul_left _ _)
  choose! w hw he using ht
  let F := range c ×ˢ range N
  let f := fun p : ℕ × ℕ => p.1*b+w p.2
  have hrem : ∀ p ∈ F, f p * u % d = (p.2+1)*c := by
    intro p hp
    have hi := mem_range.mp (mem_product.mp hp).2
    have hm : (p.2+1)*c < d := by
      rw [← hb']
      exact Nat.mul_lt_mul_of_pos_right (by omega) hc
    have hh : d ∣ p.1*b*u := by
      rw [Nat.mul_assoc]
      exact dvd_mul_of_dvd_right (period_zero d u) _
    have hh' := hh.modEq_zero_nat.add (he _ hi)
    rw [Nat.zero_add,← Nat.add_mul] at hh'
    exact Eq.trans hh' (Nat.mod_eq_of_lt hm)
  have hsize : F.card ≤ (arc d D u).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro p hp
      have hi := mem_range.mp (mem_product.mp hp).2
      have hr := mem_range.mp (mem_product.mp hp).1
      apply mem_arc.mpr
      rw [hrem p hp]
      refine ⟨?_,Nat.mul_pos (Nat.succ_pos _) hc,?_⟩
      · have hm := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hr)
        rw [Nat.succ_mul,Nat.mul_comm c b,hb'] at hm
        have hwi := hw _ hi
        unfold f
        omega
      · rw [← Nat.mul_assoc,← hb']
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left D (Nat.succ_le_of_lt hi)).trans hle)
    · intro p hp z hz heq
      have he := (hrem p hp).symm.trans ((congrArg (fun y => y*u%d) heq).trans (hrem z hz))
      have he' : p.2 = z.2 := Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hc he)
      unfold f at heq
      rw [he'] at heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hb (Nat.add_right_cancel heq)) he'
  simpa only [F,card_product,card_range] using hsize

theorem arc_count (hd : 0 < d) (hD : 1 < D) (hu : 2*D ≤ period d u) :
    d ≤ 2*D*(arc d D u).card := by
  have hp : 0 < D := by omega
  have h : 1 ≤ period d u / D := Nat.div_pos (by omega) hp
  have hl : period d u ≤ 2*D*(period d u/D) := by
    have hh : period d u < (period d u/D+1)*D :=
      lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((Nat.le_div_iff_mul_le hp).mpr h))
    calc
      period d u ≤ (period d u/D+1)*D := hh.le
      _ ≤ (2*(period d u/D))*D := Nat.mul_le_mul_right _ (by omega)
      _ = 2*D*(period d u/D) := by ac_rfl
  calc
    d = period d u * Nat.gcd d u := (period_mul d u).symm
    _ ≤ (2*D*(period d u/D))*Nat.gcd d u := Nat.mul_le_mul_right _ hl
    _ = 2*D*(Nat.gcd d u * (period d u/D)) := by ac_rfl
    _ ≤ 2*D*(arc d D u).card := Nat.mul_le_mul_left _ (arc_embedding hd hD)


variable {α : Type*} [DecidableEq α] {X : Finset α} {wt : α → ℕ} {m C j : ℕ}

omit [DecidableEq α] in
theorem arc_select (hd : 0 < d) (hD : 1 < D) (hm : 0 < m)
    (hu : ∀ x ∈ X, 2*D ≤ period d (wt x)) (hx : 2*D*m ≤ X.card) :
    ∃ j < d, ∃ Z ⊆ X, Z.card = m ∧ ∀ x ∈ Z, j ∈ arc d D (wt x) := by
  let R := fun j => X.filter fun x => j ∈ arc d D (wt x)
  have hsum : (∑ j ∈ range d, (R j).card) = ∑ x ∈ X, (arc d D (wt x)).card := by
    calc
      (∑ j ∈ range d, (R j).card) =
          ∑ j ∈ range d, ∑ x ∈ X, if j ∈ arc d D (wt x) then 1 else 0 := by
        simp [R]
      _ = ∑ x ∈ X, ∑ j ∈ range d, if j ∈ arc d D (wt x) then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        have he : (range d).filter (· ∈ arc d D (wt x)) = arc d D (wt x) := by
          ext y
          simp
        rw [← sum_filter,he]
        simp
  have hl : d*m ≤ ∑ j ∈ range d, (R j).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*D by omega)
    calc
      2*D*(d*m) = 2*D*m*d := by ac_rfl
      _ ≤ X.card*d := Nat.mul_le_mul_right _ hx
      _ = ∑ _x ∈ X, d := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, 2*D*(arc d D (wt x)).card :=
        sum_le_sum (fun x hx => arc_count hd hD (hu x hx))
      _ = 2*D*∑ j ∈ range d, (R j).card := by rw [hsum,Finset.mul_sum]
  have hex : ∃ j ∈ range d, m ≤ (R j).card := by
    by_contra! hn
    have hle : (∑ j ∈ range d, (R j).card) ≤ d*(m-1) := by
      calc
        _ ≤ ∑ _j ∈ range d, (m-1) := sum_le_sum (fun j hj => by have := hn j hj; omega)
        _ = d*(m-1) := by rw [sum_const,card_range,Nat.nsmul_eq_mul]
    have := Nat.le_of_mul_le_mul_left (hl.trans hle) hd
    omega
  obtain ⟨j,hj,hc⟩ := hex
  obtain ⟨Z,hz,hz'⟩ := exists_subset_card_eq hc
  exact ⟨j,mem_range.mp hj,Z,hz.trans (filter_subset _ _),hz',fun _ h => (mem_filter.mp (hz h)).2⟩

theorem residue_sum (wt : α → ℕ) (d j : ℕ) (X : Finset α) :
    j*weight wt X ≡ weight (fun x => j*wt x % d) X [MOD d] := by
  induction X using Finset.induction_on with
  | empty => simp [weight,Nat.ModEq]
  | @insert x X hx ih =>
    unfold weight at *
    rw [sum_insert hx,sum_insert hx,Nat.mul_add]
    exact (Nat.mod_modEq _ _).symm.add ih

theorem large_period_sum (hd : 0 < d) (hm : 0 < m) (hn : X.Nonempty) (hx : X.card ≤ m)
    (hu : ∀ x ∈ X, j ∈ arc d (m*(C+1)) (wt x)) : C < period d (weight wt X) := by
  let r := fun x => j*wt x % d
  have hr : 0 < weight r X := by
    obtain ⟨x,hx⟩ := hn
    have hp : 0 < r x := (mem_arc.mp (hu x hx)).2.1
    exact hp.trans_le (by simpa [weight] using weight_mono r (singleton_subset_iff.mpr hx))
  have hbound : (C+1)*weight r X ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m*((C+1)*weight r X) = ∑ x ∈ X, (m*(C+1))*r x := by
        rw [weight,← Finset.mul_sum,Nat.mul_assoc]
      _ ≤ ∑ _x ∈ X, d := sum_le_sum (fun x hx => (mem_arc.mp (hu x hx)).2.2)
      _ = X.card*d := by rw [sum_const,Nat.nsmul_eq_mul]
      _ ≤ m*d := Nat.mul_le_mul_right _ hx
  let b := period d (weight wt X)
  have hb : d ∣ b * weight r X := by
    have h0 : d ∣ b * (j * weight wt X) := by
      rw [Nat.mul_left_comm]
      exact dvd_mul_of_dvd_right (period_zero _ _) _
    exact Nat.modEq_zero_iff_dvd.mp
      (((residue_sum wt d j X).symm.mul_left b).trans h0.modEq_zero_nat)
  have hle : d ≤ b * weight r X :=
    Nat.le_of_dvd (Nat.mul_pos (period_pos hd _) hr) hb
  exact Nat.le_of_mul_le_mul_right (hbound.trans hle) hr

end Erdos1183.Terminal
