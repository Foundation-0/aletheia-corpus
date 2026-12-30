import Door29.Arithmetic

namespace Door21

def Classical (g : TypeId) : Prop :=
  g.fam = .A ∨ g.fam = .B ∨ g.fam = .C ∨ g.fam = .D

/-- The index parameter for the ambient-coordinate sum congruence. -/
def scale (g : TypeId) : Nat :=
  match g.fam with
  | .A => g.n + 1
  | .B | .D => 2
  | _ => 1

def K (g : TypeId) : Nat := if g.fam = .C then 2^g.n else 1

/-- Exponents in the classical alternant, indexed from zero.
    These differ from the height exponents in type D. -/
def exponent (g : TypeId) (j : Nat) : Nat :=
  match g.fam with
  | .A => j + 1
  | .B | .C => 2*j + 1
  | .D => 2*j
  | _ => 0

def balancedNat (g : TypeId) :=
  (K g)^2 * (scale g)^(degree g) * fac g.n * (fac (h g))^g.n

theorem classical_A (n : Nat) :
    (K ⟨.A,n⟩, scale ⟨.A,n⟩, h ⟨.A,n⟩) = (1, n+1, n+1) := rfl
theorem classical_B (n : Nat) :
    (K ⟨.B,n⟩, scale ⟨.B,n⟩, h ⟨.B,n⟩) = (1, 2, 2*n) := rfl
theorem classical_C (n : Nat) :
    (K ⟨.C,n⟩, scale ⟨.C,n⟩, h ⟨.C,n⟩) = (2^n, 1, 2*n) := rfl
theorem classical_D (n : Nat) :
    (K ⟨.D,n⟩, scale ⟨.D,n⟩, h ⟨.D,n⟩) = (1, 2, 2*n-2) := rfl

theorem valid_dual (g : TypeId) (hg : Valid g) : Valid (dual g) := by
  cases g with
  | mk f n => cases f <;> exact hg

theorem h_dual (g : TypeId) : h (dual g) = h g := by
  cases g with
  | mk f n => cases f <;> rfl

theorem valid_bounds (g : TypeId) (hg : Valid g) :
    2 ≤ h g ∧ g.n ≤ h g ∧ 0 < scale g ∧ scale g ≤ h g := by
  cases g with
  | mk f n =>
    cases f <;> simp [h, Valid, scale] at hg ⊢ <;> try omega
    rcases hg with rfl | rfl | rfl <;> decide

theorem degree_bound (g : TypeId) (hg : Valid g) : h g ≤ degree g := by
  have ht : 1 ≤ g.n := valid_rank g hg
  have hm := Nat.mul_le_mul_right (h g) ht
  rw [Nat.one_mul] at hm
  exact hm

theorem exponent_matching (g : TypeId) (hc : Classical g)
    (i j : Nat) (hi : i < g.n) (hj : j < g.n) :
    exponent g i + exponent g j = h g ↔ j = g.n - 1 - i := by
  cases g with
  | mk f n =>
    cases f <;> simp [Classical, exponent, h] at hc hi hj ⊢ <;> omega

theorem exponent_lt_h (g : TypeId) (hg : Valid g) {b : Nat} (hb : b ∈ exps g) :
    b < h g := by
  cases g with
  | mk f n =>
    cases f with
    | A | B | C =>
      simp [exps, h] at hb ⊢
      obtain ⟨i, hi, rfl⟩ := hb
      omega
    | D =>
      simp [exps, h, Valid] at hg hb ⊢
      cases hb with
      | inl he => omega
      | inr hm => obtain ⟨i, hi, rfl⟩ := hm; omega
    | G | F =>
      simp [exps, h] at hb ⊢
      omega
    | E =>
      simp [Valid] at hg
      rcases hg with rfl | rfl | rfl <;> simp [exps, h] at hb ⊢ <;> omega

theorem prime_afac_iff {q : Nat} (hp : Prime q) (a : List Nat) :
    q ∣ afac a ↔ ∃ i ∈ a, q ≤ i := by
  constructor
  · induction a with
    | nil => exact fun hd => False.elim (prime_not_dvd_one hp hd)
    | cons i xs ih =>
      intro hd
      cases hp.2 (fac i) (afac xs) hd with
      | inl hl => exact ⟨i, by simp, (prime_fac_iff hp i).mp hl⟩
      | inr hr =>
        obtain ⟨j, hj, hq⟩ := ih hr
        exact ⟨j, List.mem_cons.mpr (.inr hj), hq⟩
  · intro he
    obtain ⟨i, hi, hq⟩ := he
    exact Nat.dvd_trans ((prime_fac_iff hp i).mpr hq) (fac_dvd_afac hi)

theorem height_prime_lt (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q)
    (hd : q ∣ heightProd g) : q < h g := by
  obtain ⟨i, hi, hq⟩ := (prime_afac_iff hp (exps g)).mp hd
  exact Nat.lt_of_le_of_lt hq (exponent_lt_h g hg hi)

theorem fixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ fixed g ↔ q ≤ degree g := by
  have hb := degree_bound g hg
  have hh := (valid_bounds g hg).1
  constructor
  · intro hd
    cases hp.2 _ _ hd with
    | inl hd =>
      cases hp.2 _ _ hd with
      | inl hd => exact (prime_fac_iff hp _).mp hd
      | inr hd =>
        have := Nat.le_of_dvd (by decide : 0 < 2) (prime_dvd_pow hp _ _ hd)
        omega
    | inr hd =>
      have := height_prime_lt g hg hp (prime_dvd_pow hp _ _ hd)
      omega
  · intro hl
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
      ((prime_fac_iff hp _).mpr hl) _) _

theorem K_prime_le_two (g : TypeId) {q : Nat} (hp : Prime q) (hd : q ∣ K g) :
    q ≤ 2 := by
  unfold K at hd
  split at hd
  · exact Nat.le_of_dvd (by decide) (prime_dvd_pow hp _ _ hd)
  · exact False.elim (prime_not_dvd_one hp hd)

theorem balanced_support (g : TypeId) (hg : Valid g) (_hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ balancedNat g ↔ q ≤ h g := by
  obtain ⟨hh, hn, hs, hd⟩ := valid_bounds g hg
  constructor
  · intro ht
    cases hp.2 _ _ ht with
    | inl ht =>
      cases hp.2 _ _ ht with
      | inl ht =>
        cases hp.2 _ _ ht with
        | inl ht => exact Nat.le_trans (K_prime_le_two g hp (prime_dvd_pow hp _ _ ht)) hh
        | inr ht => exact Nat.le_trans (Nat.le_of_dvd hs (prime_dvd_pow hp _ _ ht)) hd
      | inr ht => exact Nat.le_trans ((prime_fac_iff hp _).mp ht) hn
    | inr ht => exact (prime_fac_iff hp _).mp (prime_dvd_pow hp _ _ ht)
  · intro hl
    exact Nat.dvd_mul_left_of_dvd
      (dvd_pow_pos ((prime_fac_iff hp _).mpr hl) (valid_rank g hg)) _

/-- Applicable to any frame where the balanced value has been exhibited as
    a multiple of the mixed integer, including the scaled axis frame. -/
theorem classical_support_of_dvd (g : TypeId) (hg : Valid g) (hc : Classical g)
    (c : List Nat → Int) (hd : mixed g c ∣ balancedNat g)
    {q : Nat} (hp : Prime q) : q ∣ mixed g c ↔ q ≤ h g :=
  ⟨fun hq => (balanced_support g hg hc hp).mp (Nat.dvd_trans hq hd),
    mixed_lower g hg c hp⟩

end Door21
