import Door29.Alternant

/-!
## Integral change of frame

In coordinates the polar tensor of a degree-m form has the value a! cₐ
on any ordered word of basis vectors with histogram a. Expand every
other vector in the ambient basis, one slot at a time. This construction
uses no division and allows arbitrary integer coordinates in every slot.
-/
namespace Door21.Frame

abbrev Vec (n : Nat) := Fin n → Int
abbrev Hist (n : Nat) := Fin n → Nat
abbrev Coeff := List Nat → Int

variable {n : Nat}

def bump (a : Hist n) (i j : Fin n) := a j + if i = j then 1 else 0
def axis (d : Nat) (i : Fin n) : Vec n := fun j => if i = j then d else 0
def emptyHist (n : Nat) : Hist n := fun _ => 0

def total {α : Type} (l : List α) (f : α → Int) : Int := sumI (l.map f)

def polarAt (c : Coeff) (a : Hist n) : List (Vec n) → Int
  | [] => c (List.ofFn a) * (afac (List.ofFn a) : Int)
  | x :: xs =>
    total (List.finRange n) fun i => x i * polarAt c (bump a i) xs

def polar (c : Coeff) (w : List (Vec n)) := polarAt c (emptyHist n) w

def Common (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d : Nat) :=
  ∀ w : List (Vec g.n), w.length = degree g → (∀ x ∈ w, S x) →
    d ∣ (polar c w).natAbs

theorem total_add {α : Type} (l : List α) (f h : α → Int) :
    total l (fun i => f i + h i) = total l f + total l h := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + h x + total xs (fun i => f i + h i) =
      f x + total xs f + (h x + total xs h)
    rw [ih]
    omega

theorem total_mul {α : Type} (l : List α) (d : Int) (f : α → Int) :
    total l (fun i => d * f i) = d * total l f := by
  induction l with
  | nil => exact (Int.mul_zero d).symm
  | cons x xs ih =>
    change d * f x + total xs (fun i => d * f i) = d * (f x + total xs f)
    rw [ih, Int.mul_add]

theorem total_dvd {α : Type} (l : List α) (d : Int) (f : α → Int)
    (hd : ∀ x ∈ l, d ∣ f x) : d ∣ total l f := by
  induction l with
  | nil => exact Int.dvd_zero d
  | cons x xs ih =>
    exact Int.dvd_add (hd x (by simp)) (ih fun i hi => hd i (List.mem_cons.mpr (.inr hi)))

theorem total_exchange {α β : Type} (l : List α) (m : List β) (f : α → β → Int) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => exact (sumI_zero m (fun _ => 0) (by simp)).symm
  | cons x xs ih =>
    change total m (f x) + total xs (fun i => total m (f i)) =
      total m (fun j => f x j + total xs (fun i => f i j))
    rw [total_add, ih]

theorem bump_comm (a : Hist n) (i j : Fin n) : bump (bump a i) j = bump (bump a j) i := by
  funext k
  exact Nat.add_right_comm _ _ _

/-- Invariance under all permutations of the ordered slots. -/
theorem polarAt_perm (c : Coeff) (a : Hist n) {u v : List (Vec n)} (h : u.Perm v) :
    polarAt c a u = polarAt c a v := by
  induction h generalizing a with
  | nil => rfl
  | cons x _ ih =>
    rw [polarAt, polarAt]
    simp only [ih]
  | trans _ _ ih₁ ih₂ => exact (ih₁ a).trans (ih₂ a)
  | swap x y l =>
    simp only [polarAt, ← total_mul]
    rw [total_exchange]
    apply congrArg (total _)
    funext i
    apply congrArg (total _)
    funext j
    rw [bump_comm, Int.mul_left_comm]

theorem polar_perm (c : Coeff) {u v : List (Vec n)} (h : u.Perm v) :
    polar c u = polar c v := polarAt_perm c _ h

theorem polarAt_add (c : Coeff) (a : Hist n) (x y : Vec n) (w : List (Vec n)) :
    polarAt c a ((fun i => x i + y i) :: w) =
    polarAt c a (x :: w) + polarAt c a (y :: w) := by
  simp only [polarAt, Int.add_mul, total_add]

theorem polarAt_mul (c : Coeff) (a : Hist n) (k : Int) (x : Vec n) (w : List (Vec n)) :
    polarAt c a ((fun i => k * x i) :: w) = k * polarAt c a (x :: w) := by
  simp only [polarAt, Int.mul_assoc, total_mul]

theorem wt_bump (a : Hist n) (i : Fin n) :
    wt (List.ofFn (bump a i)) = wt (List.ofFn a) + 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, wt_cons, wt_cons]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => bump a 0 j.succ) = fun j => a j.succ := by
        funext j
        simp [bump, Ne.symm (Fin.succ_ne_zero j)]
      rw [ht]
      simp only [bump, ite_true]
      omega
    | succ i =>
      have ht : (fun j : Fin n => bump a i.succ j.succ) =
          bump (fun j => a j.succ) i := by
        funext j
        simp [bump]
      rw [ht, ih]
      simp [bump, Nat.add_assoc, Fin.succ_ne_zero]

theorem wt_empty (n : Nat) : wt (List.ofFn (emptyHist n)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, wt_cons]
    exact (Nat.zero_add _).trans ih

theorem nat_dvd_abs (d : Nat) (x : Int) : d ∣ x.natAbs ↔ (d : Int) ∣ x :=
  Int.natAbs_dvd_natAbs (a := (d : Int)) (b := x)

theorem mixed_dvd_polarAt (g : TypeId) (c : Coeff) (a : Hist g.n) (w : List (Vec g.n))
    (hw : wt (List.ofFn a) + w.length = degree g) :
    (mixed g c : Int) ∣ polarAt c a w := by
  induction w generalizing a with
  | nil =>
    rw [polarAt, ← nat_dvd_abs, Int.natAbs_mul, Int.natAbs_natCast]
    exact mixed_dvd_entry g c _ List.length_ofFn hw
  | cons x xs ih =>
    rw [polarAt]
    apply total_dvd
    intro i _
    apply Int.dvd_mul_of_dvd_right
    apply ih
    rw [wt_bump]
    rw [List.length_cons] at hw
    omega

theorem mixed_dvd_polar (g : TypeId) (c : Coeff) (w : List (Vec g.n))
    (hw : w.length = degree g) : mixed g c ∣ (polar c w).natAbs := by
  rw [polar, nat_dvd_abs]
  apply mixed_dvd_polarAt
  rw [wt_empty, Nat.zero_add, hw]

theorem height_forced_frame (g : TypeId) (hg : Valid g) (c : Coeff)
    (w : List (Vec g.n)) (hw : w.length = degree g) : fac (h g) ∣ (polar c w).natAbs :=
  Nat.dvd_trans (height_forced g hg c) (mixed_dvd_polar g c w hw)

def word (a : Hist n) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (a i) i

theorem count_aux (a : Hist n) (i : Fin n) (l : List (Fin n)) :
    (l.flatMap fun j => List.replicate (a j) j).count i = l.count i * a i := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_replicate, List.count_cons]
    by_cases he : j = i
    · subst j
      simp [Nat.add_mul, Nat.add_comm]
    · simp [he]

theorem count_word (a : Hist n) (i : Fin n) : (word a).count i = a i := by
  have hl := List.nodup_iff_count.mp (List.nodup_finRange n) i
  have hp := List.count_pos_iff.mpr (List.mem_finRange i)
  rw [word, count_aux, show (List.finRange n).count i = 1 by omega, Nat.one_mul]

theorem folded_count (a : Hist n) (l : List (Fin n)) (i : Fin n) :
    l.foldl bump a i = a i + l.count i := by
  induction l generalizing a with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, List.count_cons, bump]
    simp only [beq_iff_eq]
    omega

theorem folded_word (a : Hist n) : (word a).foldl bump (emptyHist n) = a := by
  funext i
  rw [folded_count, count_word]
  exact Nat.zero_add _

theorem wt_folded (a : Hist n) (l : List (Fin n)) :
    wt (List.ofFn (l.foldl bump a)) = wt (List.ofFn a) + l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, ih, wt_bump, List.length_cons]
    omega

theorem word_length (a : Hist n) : (word a).length = wt (List.ofFn a) := by
  have hw := wt_folded (emptyHist n) (word a)
  rw [folded_word, wt_empty, Nat.zero_add] at hw
  exact hw.symm

theorem polar_axis (c : Coeff) (a : Hist n) (d : Nat) (i : Fin n) (w : List (Vec n)) :
    polarAt c a (axis d i :: w) = (d : Int) * polarAt c (bump a i) w := by
  rw [polarAt, total, sumI_single _ _ i (List.nodup_finRange n) (List.mem_finRange i)]
  · simp [axis]
  · intro j _ hne
    simp [axis, Ne.symm hne]

theorem polar_axes (c : Coeff) (a : Hist n) (d : Nat) (l : List (Fin n)) :
    polarAt c a (l.map (axis d)) =
      (d : Int)^l.length * polarAt c (l.foldl bump a) [] := by
  induction l generalizing a with
  | nil => rw [List.length_nil, Int.pow_zero, Int.one_mul]; rfl
  | cons j js ih =>
    rw [List.map_cons, polar_axis, ih, List.foldl_cons, List.length_cons, Int.pow_succ',
      Int.mul_assoc]

theorem polar_word (c : Coeff) (a : Hist n) (d : Nat) :
    (polar c ((word a).map (axis d))).natAbs =
      d^(wt (List.ofFn a)) * entry c (List.ofFn a) := by
  rw [polar, polar_axes, folded_word, word_length, polarAt, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
  rfl

theorem hist_exists (a : List Nat) (hl : a.length = n) : ∃ b : Hist n, List.ofFn b = a := by
  subst n
  exact ⟨fun i => a[i.val], List.ofFn_getElem⟩

theorem common_axes (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d m : Nat)
    (hs : ∀ i : Fin g.n, S (axis d i)) (hm : Common g c S m) (a : List Nat)
    (hl : a.length = g.n) (hw : wt a = degree g) : m ∣ d^(degree g) * entry c a := by
  obtain ⟨v, rfl⟩ := hist_exists a hl
  have ht : ((word v).map (axis d)).length = degree g := by
    rw [List.length_map, word_length, hw]
  have hv := hm _ ht (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hs i)
  rw [polar_word, hw] at hv
  exact hv

theorem common_iff_mixed (g : TypeId) (c : Coeff) (d : Nat) :
    Common g c (fun _ => True) d ↔ d ∣ mixed g c := by
  constructor
  · intro hc
    apply (dvd_mixed_iff g c d).mpr
    intro a ha
    obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
    have ht := common_axes g c _ 1 d (fun _ => trivial) hc a hl hw
    rwa [Nat.one_pow, Nat.one_mul] at ht
  · intro hd w hw _
    exact Nat.dvd_trans hd (mixed_dvd_polar g c w hw)

theorem good_prime (g : TypeId) (c : Coeff) (S : Vec g.n → Prop) (d : Nat)
    (hs : ∀ i : Fin g.n, S (axis d i)) {q : Nat} (hp : Prime q) (hq : ¬ q ∣ d) :
    Common g c S q ↔ q ∣ mixed g c := by
  constructor
  · intro hc
    apply (dvd_mixed_iff g c q).mpr
    intro a ha
    obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
    have ht := common_axes g c S d q hs hc a hl hw
    exact (hp.2 _ _ ht).elim (fun hh => False.elim (hq (prime_dvd_pow hp _ _ hh))) id
  · intro hd w hw _
    exact Nat.dvd_trans hd (mixed_dvd_polar g c w hw)

/-! A finite gcd for a finitely generated integral lattice. The number of
    generators need not equal the dimension, and the frame may be singular. -/

variable {r : Nat}

def combine (F : Fin r → Vec n) (a : Vec r) : Vec n :=
  fun j => total (List.finRange r) fun i => a i * F i j

def Span (F : Fin r → Vec n) (x : Vec n) : Prop := ∃ a, combine F a = x

def tuples (F : Fin r → Vec n) : Nat → List (List (Vec n))
  | 0 => [[]]
  | k+1 => (List.finRange r).flatMap fun i => (tuples F k).map (List.cons (F i))

def frameGcd (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) : Nat :=
  gcds ((tuples F (degree g)).map fun w => (polar c w).natAbs)

theorem generator_span (F : Fin r → Vec n) (i : Fin r) : Span F (F i) := by
  refine ⟨axis 1 i, ?_⟩
  funext j
  rw [combine, total, sumI_single _ _ i (List.nodup_finRange r) (List.mem_finRange i)]
  · simp [axis]
  · intro k _ hne
    simp [axis, Ne.symm hne]

theorem polar_combine (c : Coeff) (F : Fin r → Vec n) (a : Vec r) (w : List (Vec n)) :
    polar c (combine F a :: w) =
      total (List.finRange r) (fun i => a i * polar c (F i :: w)) := by
  simp only [polar, polarAt, combine]
  have hm {α : Type} (l : List α) (h : α → Int) (k : Int) :
      total l h * k = total l (fun i => h i * k) := by
    rw [Int.mul_comm, ← total_mul]
    simp only [Int.mul_comm]
  simp only [hm]
  rw [total_exchange]
  simp only [Int.mul_assoc, total_mul]

theorem mem_tuples (F : Fin r → Vec n) (k : Nat) (w : List (Vec n)) :
    w ∈ tuples F k ↔ w.length = k ∧ ∀ x ∈ w, ∃ i, F i = x := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [tuples]
  | succ k ih =>
    rw [tuples, List.mem_flatMap]
    constructor
    · intro hw
      obtain ⟨i, _, hi⟩ := hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hl, ht⟩ := (ih u).mp hu
      refine ⟨by simp [hl], ?_⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl he => exact ⟨i, he.symm⟩
      | inr he => exact ht x he
    · intro hw
      cases w with
      | nil => simp at hw
      | cons x xs =>
        obtain ⟨i, rfl⟩ := hw.2 x (by simp)
        exact ⟨i, List.mem_finRange i, List.mem_map.mpr
          ⟨xs, (ih xs).mpr ⟨by simpa using hw.1,
            fun y hy => hw.2 y (List.mem_cons.mpr (.inr hy))⟩, rfl⟩⟩

theorem frameGcd_dvd_prefix (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n)
    (u v : List (Vec g.n)) (hu : ∀ x ∈ u, Span F x)
    (hv : ∀ x ∈ v, ∃ i, F i = x) (hl : u.length + v.length = degree g) :
    (frameGcd g c F : Int) ∣ polar c (u ++ v) := by
  induction u generalizing v with
  | nil =>
    rw [List.nil_append, ← nat_dvd_abs]
    have hv' := (mem_tuples F (degree g) v).mpr ⟨by simpa using hl, hv⟩
    exact (dvd_gcds_iff _ _).mp (Nat.dvd_refl (frameGcd g c F)) _
      (List.mem_map.mpr ⟨v, hv', rfl⟩)
  | cons x xs ih =>
    obtain ⟨a, rfl⟩ := hu x (by simp)
    rw [List.cons_append, polar_combine]
    apply total_dvd
    intro i _
    apply Int.dvd_mul_of_dvd_right
    rw [← polar_perm c (List.perm_middle (l₁ := xs) (l₂ := v) (a := F i))]
    apply ih _ (fun y hy => hu y (List.mem_cons.mpr (.inr hy)))
    · intro y hy
      cases List.mem_cons.mp hy with
      | inl he => exact ⟨i, he.symm⟩
      | inr he => exact hv _ he
    · rw [List.length_cons] at hl ⊢
      omega

theorem frameGcd_common (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) :
    Common g c (Span F) (frameGcd g c F) := by
  intro w hw hh
  have hd := frameGcd_dvd_prefix g c F w [] hh (by simp) hw
  rw [List.append_nil] at hd
  exact (nat_dvd_abs _ _).mpr hd

theorem frameGcd_iff (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) (d : Nat) :
    d ∣ frameGcd g c F ↔ Common g c (Span F) d := by
  constructor
  · intro hd w hw hh
    exact Nat.dvd_trans hd (frameGcd_common g c F _ hw hh)
  · intro hc
    rw [frameGcd, dvd_gcds_iff]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl, hh⟩ := (mem_tuples _ _ _).mp hw
    apply hc w hl
    intro x hx
    obtain ⟨i, rfl⟩ := hh x hx
    exact generator_span F i

theorem mixed_dvd_frameGcd (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) :
    mixed g c ∣ frameGcd g c F :=
  (frameGcd_iff _ _ _ _).mpr fun w hw _ => mixed_dvd_polar g c w hw

theorem frameGcd_good_prime (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n) (d : Nat)
    (hs : ∀ i : Fin g.n, Span F (axis d i)) {q : Nat} (hp : Prime q) (hq : ¬ q ∣ d) :
    q ∣ frameGcd g c F ↔ q ∣ mixed g c :=
  (frameGcd_iff _ _ _ _).trans (good_prime g c _ d hs hp hq)

theorem frameGcd_eq (g : TypeId) (c : Coeff) (F : Fin r → Vec g.n)
    (hs : ∀ i : Fin g.n, Span F (axis 1 i)) : frameGcd g c F = mixed g c := by
  apply Nat.dvd_antisymm _ (mixed_dvd_frameGcd g c F)
  apply (dvd_mixed_iff _ _ _).mpr
  intro a ha
  obtain ⟨hl, hw⟩ := (mem_comps _ _ _).mp ha
  have ht := common_axes g c _ 1 _ hs (frameGcd_common g c F) a hl hw
  rwa [Nat.one_pow, Nat.one_mul] at ht

end Door21.Frame
