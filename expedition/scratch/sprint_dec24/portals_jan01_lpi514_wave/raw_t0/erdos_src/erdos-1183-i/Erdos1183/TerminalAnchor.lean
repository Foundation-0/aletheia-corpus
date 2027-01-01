import Erdos1183.TerminalSweep

/-! Arithmetic of allowed steps and overlapping progressions. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {d e Q A a b n m R q u i j T : ℕ} {S : Finset ℕ}

/-- Steps e=d/q with integral q dividing Q. -/
structure Step (d Q e : ℕ) : Prop where
  pos : 0 < e
  divisor : e ∣ d
  multiple : d ∣ Q*e

theorem Step.initial (hd : 0 < d) (Q : ℕ) : Step d Q d :=
  ⟨hd,dvd_refl _,dvd_mul_left _ _⟩

theorem Step.weight (h : Step d Q e) (hu : d ∣ Q*u) : e ∣ Q*u :=
  dvd_trans h.divisor hu

theorem Step.ratio (h : Step d Q e) (hd : 0 < d) (hQ : 0 < Q) :
    0 < d/e ∧ d/e ≤ Q ∧ d = d/e*e := by
  have heq : d = d/e*e := (Nat.div_mul_cancel h.divisor).symm
  have hle := Nat.le_of_dvd (Nat.mul_pos hQ h.pos) h.multiple
  have hratio : d/e ≤ Q := Nat.le_of_mul_le_mul_right (heq ▸ hle) h.pos
  refine ⟨?_,hratio,heq⟩
  by_contra! h0
  have hn : d/e = 0 := Nat.eq_zero_of_le_zero h0
  rw [hn,Nat.zero_mul] at heq
  omega

theorem Step.refine (h : Step d Q e) (hu : d ∣ Q*u) : Step d Q (Nat.gcd e u) :=
  ⟨Nat.gcd_pos_of_pos_left _ h.pos,dvd_trans (Nat.gcd_dvd_left _ _) h.divisor,
    divisor_refine h.multiple hu⟩

theorem Step.increase (h : Step d Q e) (hd : 0 < d) (hQ : 0 < Q)
    (hu : d ∣ Q*u) (hne : ¬e ∣ u) :
    d/e < d/(Nat.gcd e u) := by
  have hlt : Nat.gcd e u < e := by
    refine lt_of_le_of_ne (Nat.le_of_dvd h.pos (Nat.gcd_dvd_left _ _)) ?_
    intro heq
    exact hne (heq ▸ Nat.gcd_dvd_right e u)
  obtain ⟨hp,-,he⟩ := h.ratio hd hQ
  obtain ⟨-,-,he'⟩ := (h.refine hu).ratio hd hQ
  have hl := Nat.mul_lt_mul_of_pos_left hlt hp
  refine Nat.lt_of_mul_lt_mul_right (show d/e * Nat.gcd e u < d/(Nat.gcd e u) * Nat.gcd e u from ?_)
  omega

def RowBound (S : Finset ℕ) (e A : ℕ) : Prop :=
  ∀ ⦃a n⦄, row a e n ⊆ S → n ≤ A

def Caps (S : Finset ℕ) (d Q A : ℕ) : Prop :=
  ∀ ⦃e⦄, Step d Q e → RowBound S e A

theorem RowBound.cross (h : RowBound S e A) (ha : row a e n ⊆ S)
    (hb : row b e m ⊆ S) (hi : i ≤ n) (heq : a + i*e = b + j*e) :
    i + m ≤ A + j := by
  by_cases hji : j ≤ i
  · have he : b = a + (i-j)*e := by
      have hu : i*e = (i-j)*e+j*e := by rw [← Nat.add_mul,Nat.sub_add_cancel hji]
      omega
    have hu := row_union (show i-j ≤ n by omega) (m := m) he
    have := h (hu.trans (union_subset ha hb))
    omega
  · have := h hb
    omega

theorem row_columns (hr : q ≤ R) (hc : ∀ i ≤ n, row (a + i*q*e) e R ⊆ S) :
    row a e (n*q + R) ⊆ S := by
  induction n with
  | zero => simpa using hc 0 le_rfl
  | succ n ih =>
    have h₁ := ih (fun i hi => hc i (Nat.le_succ_of_le hi))
    have h₂ := hc (n+1) le_rfl
    have hj : (n+1)*q ≤ n*q+R := by rw [Nat.succ_mul]; omega
    exact (row_union hj rfl).trans (union_subset h₁ h₂)

variable {α : Type*} [DecidableEq α] {wt : α → ℕ} {P X H : Finset α}

omit [DecidableEq α] in
theorem weight_upper (hw : ∀ x ∈ X, wt x ≤ u) :
    weight wt X ≤ X.card * u :=
  (sum_le_sum hw).trans_eq (by rw [sum_const,Nat.nsmul_eq_mul])

theorem row_refine (he : 0 < e) (hQ : 0 < Q) (hu : e ∣ Q*u)
    (he' : e = q * Nat.gcd e u) (hH : H.card = Q)
    (hw : ∀ x ∈ H, wt x ≡ u [MOD e]) (ht : ∀ x ∈ H, wt x ≤ T * e)
    (hr : Q*T ≤ R) (hc : ∀ X ⊆ H, row (a + weight wt X) e R ⊆ S) :
    row (a + Q*T*e) (Nat.gcd e u) ((R-Q*T)*q) ⊆ S := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hz
  let v := Q*T*e+i*Nat.gcd e u
  have hv : Nat.gcd e u ∣ v :=
    dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left e u) _) (dvd_mul_left _ _)
  obtain ⟨X,hx,hm⟩ := represents_steps hQ hu hH.ge hw hv
  have hw' : weight wt H ≤ Q*T*e := by
    rw [← hH,Nat.mul_assoc]
    exact weight_upper ht
  have hx' : weight wt X ≤ v :=
    (weight_mono wt hx).trans (hw'.trans (Nat.le_add_right _ _))
  have hv' : v ≤ R*e := by
    have hi' := Nat.mul_le_mul_right (Nat.gcd e u) hi
    rw [Nat.mul_assoc, ← he'] at hi'
    have hk : (R-Q*T)*e+Q*T*e = R*e := by rw [← Nat.add_mul,Nat.sub_add_cancel hr]
    dsimp [v]
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hx').mp hm
  rw [Nat.mul_comm e j] at hj
  have hj' : j ≤ R := Nat.le_of_mul_le_mul_right (by omega : j*e ≤ R*e) he
  apply hc X hx
  refine mem_row.mpr ⟨j,hj',?_⟩
  rw [Nat.add_assoc,← hj,Nat.add_assoc]


variable [PartialOrder α] {U : Finset α} {k : ℕ}

omit [DecidableEq α] in
theorem Sweep.forward (h : Sweep wt e n P U k)
    (hc : ∀ X, DownIn P X → row (a + weight wt X) e n ⊆ S) :
    row (a + weight wt U) e (k+n) ⊆ S := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  obtain ⟨X,l,b,hx,hw,-,hb,rfl⟩ := h.cover _ hj
  apply hc X hx
  exact mem_row.mpr ⟨b,hb,by rw [hw,Nat.add_mul]; simp only [Nat.add_assoc]⟩

theorem Sweep.backward (h : Sweep wt e n P U k)
    (hc : ∀ X, DownIn P X → row (a + weight wt (P \ X)) e n ⊆ S) :
    row a e (k+n) ⊆ S := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
  obtain ⟨X,l,b,hx,hw,-,hb,rfl⟩ := h.reverse_cover _ hj
  have hm := weight_sdiff_add wt hx.sub
  have hX : weight wt (P \ X) = l * e := by omega
  apply hc X hx
  exact mem_row.mpr ⟨b,hb,by rw [hX,Nat.add_mul,Nat.add_assoc]⟩

/-- Completely fill a light box from one anchored row per ideal. -/
theorem fill_light (P : Finset α) (he : 0 < e)
    (hd : ∀ x ∈ P, e ∣ wt x) (hw : ∀ x ∈ P, wt x ≤ n*e)
    (hc : ∀ X, DownIn P X → row (a + weight wt X) e n ⊆ S) :
    ∃ k, weight wt P = k*e ∧ row a e (k+n) ⊆ S := by
  obtain ⟨U,k,h,hU⟩ := modular_sweep P he (Q := 1) (wt := wt) (N := n) (by decide)
    (fun x hx => by rw [Nat.one_mul]; exact hd x hx)
    (fun x hx => by rw [Nat.one_mul]; exact hw x hx)
  have hu : U = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨y,hy,-⟩ := rim_cover hx
    have hp := card_pos.mpr (show (rim U).Nonempty from ⟨y,hy⟩)
    omega
  refine ⟨k,?_,?_⟩
  · simpa [hu,weight] using h.total
  · simpa [hu,weight] using h.forward hc

end Erdos1183.Terminal
