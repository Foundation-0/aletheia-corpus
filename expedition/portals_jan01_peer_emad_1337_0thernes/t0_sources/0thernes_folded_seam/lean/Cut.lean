module
public import Std

@[expose] public section


/-! Deterministic interval slicing of a finite AP-free indicator.
The loss bound is exact, expressed without division: N * old <= 2*P * new. -/
namespace IntervalCut

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_add (f : Nat → Nat) (m n : Nat) :
    total f (m+n) = total f m + total (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f (m+n) + f (m+n) = total f m + (total (fun i => f (m+i)) n + f (m+n))
    rw [ih]
    omega

theorem total_mono (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    total f m ≤ total f n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, total_add]
  omega

theorem total_congr (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem total_blocks (f : Nat → Nat) (K N : Nat) :
    total f (K*N) = total (fun k => total (fun i => f (k*N+i)) N) K := by
  induction K with
  | zero => simp [total]
  | succ K ih =>
    rw [Nat.succ_mul, total_add, ih]
    rfl

theorem average_witness (g : Nat → Nat) {K : Nat} (hk : 0<K) :
    ∃ k, k<K ∧ total g K ≤ K*g k := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hz : K=0
    · subst K
      exact ⟨0, by omega, by simp [total]⟩
    · obtain ⟨i, hi, hav⟩ := ih (by omega)
      by_cases hgi : g K ≤ g i
      · refine ⟨i, by omega, ?_⟩
        simp only [total, Nat.succ_mul]
        omega
      · have him : K*g i ≤ K*g K :=
          Nat.mul_le_mul_left K (by omega)
        refine ⟨K, by omega, ?_⟩
        simp only [total, Nat.succ_mul]
        omega

def cut (f : Nat → Nat) (N k i : Nat) : Nat :=
  if i<N then f (k*N+i) else 0

def IsIndicator (f : Nat → Nat) : Prop := ∀ i, f i ≤ 1
def Supported (P : Nat) (f : Nat → Nat) : Prop := ∀ i, P ≤ i → f i = 0
def APFree (f : Nat → Nat) : Prop :=
  ∀ a b c : Nat, a<c → a+c=2*b →
    f a=1 → f b=1 → f c=1 → False

theorem cut_supported (f : Nat → Nat) (N k : Nat) :
    Supported N (cut f N k) := by
  intro i hi
  simp [cut, show ¬ i<N by omega]

theorem cut_indicator {f : Nat → Nat} (hf : IsIndicator f) (N k : Nat) :
    IsIndicator (cut f N k) := by
  intro i
  by_cases h : i<N
  · simpa [cut, h] using hf (k*N+i)
  · simp [cut,h]

theorem cut_one {f : Nat → Nat} {N k i : Nat}
    (h : cut f N k i=1) : f (k*N+i)=1 := by
  by_cases hi : i<N
  · simpa [cut,hi] using h
  · simp [cut,hi] at h

theorem cut_apfree {f : Nat → Nat} (hf : APFree f) (N k : Nat) :
    APFree (cut f N k) := by
  intro a b c hac hab ha hb hc
  exact hf (k*N+a) (k*N+b) (k*N+c)
    (by omega) (by omega) (cut_one ha) (cut_one hb) (cut_one hc)

theorem cut_count (f : Nat → Nat) (N k : Nat) :
    total (cut f N k) N = total (fun i => f (k*N+i)) N := by
  apply total_congr
  intro i hi
  simp [cut,hi]

/-- There exists a deterministic translated slice of the length-N interval.
The original set lies in [0,P), and f is its 0/1 indicator on naturals.
The final inequality is the division-free cardinality bound. -/
theorem slice (f : Nat → Nat) {P N : Nat}
    (hN : 0<N) (hNP : N≤P)
    (hf : IsIndicator f) (_hP : Supported P f) (ha : APFree f) :
    ∃ k, IsIndicator (cut f N k) ∧ Supported N (cut f N k) ∧
      APFree (cut f N k) ∧
      N*total f P ≤ (2*P)*total (cut f N k) N := by
  let K := P/N+1
  have hK : 0<K := Nat.zero_lt_succ _
  have hcover : P≤K*N := by
    dsimp [K]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (P/N) N]
    have hdiv := Nat.div_add_mod P N
    have hmod := Nat.mod_lt P hN
    omega
  have hsize : K*N≤2*P := by
    dsimp [K]
    rw [Nat.add_mul, Nat.one_mul]
    have hdiv := Nat.div_mul_le_self P N
    omega
  let g := fun k => total (fun i => f (k*N+i)) N
  obtain ⟨k, hk, hav⟩ := average_witness g hK
  have hsum : total f P ≤ K*g k := by
    apply Nat.le_trans (total_mono f hcover)
    rw [total_blocks]
    exact hav
  have hmul := Nat.mul_le_mul_left N hsum
  have hfactor := Nat.mul_le_mul_right (g k) hsize
  have hfinal : N*total f P ≤ (2*P)*g k := by
    calc
      _ ≤ N*(K*g k) := hmul
      _ = (K*N)*g k := by ac_rfl
      _ ≤ (2*P)*g k := hfactor
  refine ⟨k, cut_indicator hf N k, cut_supported f N k, cut_apfree ha N k, ?_⟩
  rw [cut_count]
  exact hfinal

/-- Specialization with product-cube capacity. -/
theorem cube_slice (f : Nat → Nat) {M D N : Nat}
    (hN : 0<N) (hcap : N≤M^D)
    (hf : IsIndicator f) (hs : Supported (M^D) f) (ha : APFree f) :
    ∃ k, IsIndicator (cut f N k) ∧ Supported N (cut f N k) ∧
      APFree (cut f N k) ∧
      N*total f (M^D) ≤ (2*M^D)*total (cut f N k) N :=
  slice f hN hcap hf hs ha


theorem pow_mono_base {a b : Nat} (hab : a≤b) (D : Nat) :
    a^D≤b^D := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

/-- Round an adequate positive base upward to odd, increasing it by at
    most one (and at most factor two); capacity cannot decrease. -/
theorem odd_base_adjustment {r D N : Nat} (hr : 0<r) (hcap : N≤r^D) :
    ∃ M, M%2=1 ∧ r≤M ∧ M≤r+1 ∧ M≤2*r ∧ N≤M^D := by
  by_cases h : r%2=1
  · exact ⟨r, h, by omega, by omega, by omega, hcap⟩
  · have hh : (r+1)%2=1 := by omega
    exact ⟨r+1, hh, by omega, by omega, by omega,
      Nat.le_trans hcap (pow_mono_base (by omega) D)⟩

#print axioms odd_base_adjustment

#print axioms total_blocks
#print axioms average_witness
#print axioms cut_apfree
#print axioms slice
#print axioms cube_slice

end IntervalCut

