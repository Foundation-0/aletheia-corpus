import Init
namespace Door21

inductive Family where
  | A | B | C | D | G | F | E
  deriving DecidableEq, Repr

structure TypeId where
  fam : Family
  n : Nat
  deriving DecidableEq, Repr

def Valid (g : TypeId) : Prop :=
  match g.fam with
  | .A => 1 ≤ g.n
  | .B | .C => 2 ≤ g.n
  | .D => 4 ≤ g.n
  | .G => g.n = 2
  | .F => g.n = 4
  | .E => g.n = 6 ∨ g.n = 7 ∨ g.n = 8

def h (g : TypeId) : Nat :=
  match g.fam with
  | .A => g.n + 1
  | .B | .C => 2 * g.n
  | .D => 2 * g.n - 2
  | .G => 6
  | .F => 12
  | .E => if g.n = 6 then 12 else if g.n = 7 then 18 else 30

def hv (g : TypeId) : Nat :=
  match g.fam with
  | .B => 2 * g.n - 1
  | .C => g.n + 1
  | .G => 4
  | .F => 9
  | _ => h g

def dual (g : TypeId) : TypeId :=
  match g.fam with
  | .B => ⟨.C, g.n⟩
  | .C => ⟨.B, g.n⟩
  | _ => g

def degree (g : TypeId) := g.n * h g

def Prime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ a b : Nat, q ∣ a*b → q ∣ a ∨ q ∣ b

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def prodN (l : List Nat) := l.foldr Nat.mul 1
def gcds (l : List Nat) := l.foldr Nat.gcd 0
def prodI (l : List Int) := l.foldr Int.mul 1
def sumI (l : List Int) := l.foldr Int.add 0
def wt (a : List Nat) := a.foldr Nat.add 0
def afac (a : List Nat) := prodN (a.map fac)

def exps (g : TypeId) : List Nat :=
  match g.fam with
  | .A => (List.range g.n).map (fun j => j + 1)
  | .B | .C => (List.range g.n).map (fun j => 2*j + 1)
  | .D => (g.n - 1) :: (List.range (g.n - 1)).map (fun j => 2*j + 1)
  | .G => [1,5]
  | .F => [1,5,7,11]
  | .E => if g.n = 6 then [1,4,5,7,8,11]
          else if g.n = 7 then [1,5,7,9,11,13,17]
          else [1,7,11,13,17,19,23,29]

def heightProd (g : TypeId) := afac (exps g)
def fixed (g : TypeId) :=
  fac (degree g) * 2^(degree g) * (heightProd g)^2

def comps : Nat → Nat → List (List Nat)
  | 0, s => if s = 0 then [[]] else []
  | r+1, s => (List.range (s+1)).flatMap fun i =>
      (comps r (s-i)).map (List.cons i)

def vpAux (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => if x % q = 0 then vpAux q k (x / q) + 1 else 0
def vp (q x : Nat) := vpAux q x x
def ExactAt (q k x : Nat) : Prop := q^k ∣ x ∧ ¬ q^(k+1) ∣ x

/-- The mixed integer in a chosen integral frame. The coefficient oracle is
    explicit, so the divisibility proof also applies to arbitrary forms. -/
def entry (c : List Nat → Int) (a : List Nat) := (c a).natAbs * afac a
def mixed (g : TypeId) (c : List Nat → Int) :=
  gcds ((comps g.n (degree g)).map (entry c))

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_cons (x : Nat) (xs : List Nat) : wt (x :: xs) = x + wt xs := rfl
@[simp] theorem afac_nil : afac [] = 1 := rfl
@[simp] theorem afac_cons (x : Nat) (xs : List Nat) :
    afac (x :: xs) = fac x * afac xs := rfl

theorem wt_replicate (n k : Nat) : wt (List.replicate n k) = n * k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, wt_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem afac_replicate (n k : Nat) : afac (List.replicate n k) = (fac k)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, afac_cons, ih, Nat.pow_succ, Nat.mul_comm]

theorem dvd_gcds_iff (b : Nat) (l : List Nat) :
    b ∣ gcds l ↔ ∀ x ∈ l, b ∣ x := by
  induction l with
  | nil => simp [gcds]
  | cons x xs ih =>
    change b ∣ Nat.gcd x (gcds xs) ↔ _
    constructor
    · intro hd y hy
      cases List.mem_cons.mp hy with
      | inl hxy => exact hxy.symm ▸ Nat.dvd_trans hd (Nat.gcd_dvd_left x (gcds xs))
      | inr hys => exact (ih.mp (Nat.dvd_trans hd (Nat.gcd_dvd_right x (gcds xs)))) y hys
    · intro ha
      exact Nat.dvd_gcd (ha x (by simp))
        (ih.mpr fun y hy => ha y (List.mem_cons.mpr (.inr hy)))

theorem mem_comps (r s : Nat) (a : List Nat) :
    a ∈ comps r s ↔ a.length = r ∧ wt a = s := by
  induction r generalizing a s with
  | zero =>
    cases a <;> by_cases h : s = 0 <;> simp [comps, h, Eq.comm]
  | succ r ih =>
    rw [comps, List.mem_flatMap]
    constructor
    · intro hm
      obtain ⟨i, hir, hmi⟩ := hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hmi
      have := List.mem_range.mp hir
      obtain ⟨hl, hw⟩ := (ih _ _).mp hb
      rw [List.length_cons, wt_cons]
      omega
    · intro ha
      cases a with
      | nil => simp at ha
      | cons i b =>
        rw [List.length_cons, wt_cons] at ha
        exact ⟨i, List.mem_range.mpr (by omega),
          List.mem_map.mpr ⟨b, (ih _ _).mpr (by omega), rfl⟩⟩

theorem prime_not_dvd_one {q : Nat} (hp : Prime q) : ¬ q ∣ 1 := by
  intro hd
  have := Nat.le_of_dvd (by decide : 0 < 1) hd
  have := hp.1
  omega

theorem prime_dvd_pow {q : Nat} (hp : Prime q) (a n : Nat) (hd : q ∣ a^n) :
    q ∣ a := by
  induction n with
  | zero => exact False.elim (prime_not_dvd_one hp hd)
  | succ n ih =>
    rw [Nat.pow_succ] at hd
    exact (hp.2 _ _ hd).elim ih id

theorem dvd_pow_pos {a b n : Nat} (hd : a ∣ b) (hn : 0 < n) : a ∣ b^n := by
  cases n with
  | zero => omega
  | succ n => rw [Nat.pow_succ]; exact Nat.dvd_mul_left_of_dvd hd _

theorem prime_fac_iff {q : Nat} (hp : Prime q) (s : Nat) :
    q ∣ fac s ↔ q ≤ s := by
  induction s with
  | zero =>
    have := hp.1
    exact ⟨fun hd => False.elim (prime_not_dvd_one hp hd), fun hs => by omega⟩
  | succ n ih =>
    rw [fac]
    constructor
    · intro hd
      exact (hp.2 _ _ hd).elim (Nat.le_of_dvd (Nat.succ_pos _))
        (fun ht => Nat.le_succ_of_le (ih.mp ht))
    · intro hs
      cases Nat.eq_or_lt_of_le hs with
      | inl he => rw [he]; exact Nat.dvd_mul_right _ _
      | inr hl => exact Nat.dvd_mul_left_of_dvd (ih.mpr (by omega)) _

theorem fac_dvd_fac {a b : Nat} (hab : a ≤ b) : fac a ∣ fac b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
    exact Nat.dvd_refl _
  | succ b ih =>
    cases Nat.eq_or_lt_of_le hab with
    | inl he => rw [he]; exact Nat.dvd_refl _
    | inr hl => rw [fac]; exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

theorem fac_dvd_afac {a : List Nat} {i : Nat} (hi : i ∈ a) : fac i ∣ afac a := by
  induction a with
  | nil => simp at hi
  | cons j b ih =>
    rw [afac_cons]
    cases List.mem_cons.mp hi with
    | inl he => rw [he]; exact Nat.dvd_mul_right _ _
    | inr hb => exact Nat.dvd_mul_left_of_dvd (ih hb) _

theorem weight_lt (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hs : ∀ x ∈ a, x < k) : wt a < a.length * k := by
  induction a with
  | nil => simp at hn
  | cons x xs ih =>
    rw [wt_cons, List.length_cons, Nat.succ_mul]
    have hx := hs x (by simp)
    cases xs with
    | nil => simpa using hx
    | cons y ys =>
      have := ih (by simp) (fun i hi => hs i (List.mem_cons.mpr (.inr hi)))
      omega

theorem pigeonhole (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hw : wt a = a.length * k) : ∃ i ∈ a, k ≤ i := by
  apply Classical.byContradiction
  intro hæ
  have hs : ∀ x ∈ a, x < k := fun x hx =>
    Nat.lt_of_not_ge (fun hk => hæ ⟨x, hx, hk⟩)
  have := weight_lt a k hn hs
  omega

theorem forced (a : List Nat) (k : Nat) (hn : 0 < a.length)
    (hw : wt a = a.length * k) : fac k ∣ afac a := by
  obtain ⟨i, hi, hki⟩ := pigeonhole a k hn hw
  exact Nat.dvd_trans (fac_dvd_fac hki) (fac_dvd_afac hi)

/-- Positive rank is necessary for the existence assertion. -/
theorem pigeonhole_fin {r h : Nat} (a : Fin r → Nat) (hr : 0 < r)
    (hw : (List.ofFn a).sum = r * h) :
    (∃ i, h ≤ a i) ∧ fac h ∣ (List.ofFn fun i => fac (a i)).prod := by
  rw [List.sum_eq_foldr] at hw
  have hn : 0 < (List.ofFn a).length := by simpa using hr
  have he : wt (List.ofFn a) = (List.ofFn a).length * h := by
    rw [List.length_ofFn]
    exact hw
  obtain ⟨x, hx, hk⟩ := pigeonhole _ _ hn he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  have hd := forced _ _ hn he
  rw [afac, List.map_ofFn] at hd
  rw [List.prod_eq_foldr]
  exact ⟨⟨i, hk⟩, hd⟩

theorem exact_vp_aux {q : Nat} (hq : Prime q) (k x : Nat) (hx : 0 < x) (hk : x ≤ k) :
    ExactAt q (vpAux q k x) x := by
  have hq' := hq.1
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [vpAux]
    by_cases hz : x % q = 0
    · rw [ite_eq_left hz]
      have hd := Nat.dvd_iff_mod_eq_zero.mpr hz
      have ht := Nat.div_lt_self hx hq'
      have hp := Nat.div_pos (Nat.le_of_dvd hx hd) (by omega)
      obtain ⟨h1, h2⟩ := ih (x / q) hp (by omega)
      constructor
      · rw [Nat.pow_succ]
        have hmul := Nat.mul_dvd_mul_right h1 q
        rw [Nat.div_mul_cancel hd] at hmul
        exact hmul
      · intro hh
        rw [Nat.pow_succ] at hh
        have hd' : q ^ (vpAux q k (x / q) + 1) * q ∣ (x / q) * q := by
          rw [Nat.div_mul_cancel hd]
          exact hh
        exact h2 (Nat.dvd_of_mul_dvd_mul_right (by omega) hd')
    · rw [ite_eq_right hz]
      exact ⟨Nat.one_dvd _, by simpa [Nat.dvd_iff_mod_eq_zero] using hz⟩

theorem exact_vp {q x : Nat} (hq : Prime q) (hx : 0 < x) :
    ExactAt q (vp q x) x :=
  exact_vp_aux hq x x hx (Nat.le_refl _)

theorem valid_rank (g : TypeId) (hg : Valid g) : 0 < g.n := by
  cases g with
  | mk f n => cases f <;> simp [Valid] at hg ⊢ <;> omega

theorem dvd_mixed_iff (g : TypeId) (c : List Nat → Int) (d : Nat) :
    d ∣ mixed g c ↔ ∀ a ∈ comps g.n (degree g), d ∣ entry c a := by
  rw [mixed, dvd_gcds_iff]
  constructor
  · exact fun hh a ha => hh _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro hh x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hh a ha

theorem mixed_dvd_entry (g : TypeId) (c : List Nat → Int) (a : List Nat)
    (hl : a.length = g.n) (hw : wt a = degree g) : mixed g c ∣ entry c a :=
  (dvd_mixed_iff g c _).mp (Nat.dvd_refl _) a ((mem_comps _ _ _).mpr ⟨hl, hw⟩)

theorem height_forced (g : TypeId) (hg : Valid g) (c : List Nat → Int) :
    fac (h g) ∣ mixed g c := by
  apply (dvd_mixed_iff g c _).mpr
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  have hn : 0 < a.length := by rw [hl]; exact valid_rank g hg
  have hw' : wt a = a.length * h g := by rw [hl]; exact hw
  exact Nat.dvd_mul_left_of_dvd (forced a _ hn hw') _

theorem mixed_lower (g : TypeId) (hg : Valid g) (c : List Nat → Int)
    {q : Nat} (hp : Prime q) (hl : q ≤ h g) : q ∣ mixed g c :=
  Nat.dvd_trans ((prime_fac_iff hp _).mpr hl) (height_forced g hg c)

theorem valuation_test (g : TypeId) (c : List Nat → Int) (q k : Nat) :
    q^k ∣ mixed g c ↔ ∀ a ∈ comps g.n (degree g), q^k ∣ entry c a :=
  dvd_mixed_iff g c (q^k)

end Door21
