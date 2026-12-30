import Door29.Coxeter

namespace Door21

/-! The classical alternating determinant, expanded on scaled axes.
    Each permutation is represented by its list of zero-based column indices.
    Inserting the new largest index into every position gives the entire list. -/

def permutations : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (permutations n).flatMap fun p =>
      (List.range (n+1)).map fun i => p.insertIdx i n

theorem permutations_length (n : Nat) : (permutations n).length = fac n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [permutations, List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', ih, List.sum_eq_foldr]
    change wt (List.replicate (fac n) (n + 1)) = _
    rw [wt_replicate, Nat.mul_comm]; rfl

theorem prepend_largest (n : Nat) : (n :: List.range n).Perm (List.range (n+1)) := by
  rw [List.range_succ]
  exact List.perm_append_comm (l₁ := [n]) (l₂ := List.range n)

theorem insert_at_split (n : Nat) (s t : List Nat) :
    (s ++ t).insertIdx s.length n = s ++ n :: t := by
  induction s with
  | nil => simp
  | cons x s ih => rw [List.length_cons, List.cons_append, List.insertIdx_succ_cons, ih,
      List.cons_append]

theorem mem_permutations (n : Nat) (p : List Nat) :
    p ∈ permutations n ↔ p.Perm (List.range n) := by
  induction n generalizing p with
  | zero =>
    rw [permutations, List.mem_singleton, List.range_zero]
    exact ⟨fun he => he ▸ List.Perm.refl _, fun hp => hp.eq_nil⟩
  | succ n ih =>
    rw [permutations, List.mem_flatMap]
    constructor
    · intro hm
      obtain ⟨q, hq, him⟩ := hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp him
      have hperm := (ih q).mp hq
      have hl := hperm.length_eq
      rw [List.length_range] at hl
      have : i ≤ q.length := by rw [hl]; exact Nat.le_of_lt_succ (List.mem_range.mp hi)
      exact (List.perm_insertIdx n q this).trans
        ((hperm.cons n).trans (prepend_largest n))
    · intro hp
      have hm : n ∈ p := hp.mem_iff.mpr (List.mem_range.mpr (Nat.lt_succ_self n))
      obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hm
      have hl := hp.length_eq
      rw [List.length_append, List.length_cons, List.length_range] at hl
      have hi : s.length ≤ (s ++ t).length := by simp
      have hr := List.perm_insertIdx n (s ++ t) hi
      rw [insert_at_split] at hr
      have hq := (hr.symm.trans (hp.trans (prepend_largest n).symm)).cons_inv
      exact ⟨s ++ t, (ih _).mpr hq, List.mem_map.mpr ⟨s.length,
        List.mem_range.mpr (by omega), insert_at_split n s t⟩⟩

theorem insert_largest_injective (n i j : Nat) (p q : List Nat)
    (hp : n ∉ p) (hq : n ∉ q) (hi : i ≤ p.length) (hj : j ≤ q.length)
    (he : p.insertIdx i n = q.insertIdx j n) : i = j ∧ p = q := by
  induction i generalizing p q j with
  | zero =>
    cases j with
    | zero => simpa using he
    | succ j =>
      cases q with
      | nil => simp at hj
      | cons y ys =>
        rw [List.insertIdx_zero, List.insertIdx_succ_cons, List.cons.injEq] at he
        exact False.elim (hq (List.mem_cons.mpr (.inl he.1)))
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons x xs =>
      rw [List.insertIdx_succ_cons] at he
      cases j with
      | zero =>
        rw [List.insertIdx_zero, List.cons.injEq] at he
        exact False.elim (hp (List.mem_cons.mpr (.inl he.1.symm)))
      | succ j =>
        cases q with
        | nil => simp at hj
        | cons y ys =>
          rw [List.insertIdx_succ_cons, List.cons.injEq] at he
          have hxs : n ∉ xs := fun hh => hp (List.mem_cons.mpr (.inr hh))
          have hys : n ∉ ys := fun hh => hq (List.mem_cons.mpr (.inr hh))
          obtain ⟨rfl, rfl⟩ := ih j xs ys hxs hys (by simpa using hi)
            (by simpa using hj) he.2
          rw [he.1]
          simp

theorem permutation_facts {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    p.length = n ∧ p.Nodup ∧ ∀ i ∈ p, i < n := by
  have hperm := (mem_permutations _ _).mp hp
  exact ⟨hperm.length_eq.trans List.length_range, hperm.symm.nodup List.nodup_range,
    fun _ hi => List.mem_range.mp (hperm.mem_iff.mp hi)⟩

theorem nodup_permutations (n : Nat) : (permutations n).Nodup := by
  induction n with
  | zero => simp [permutations]
  | succ n ih =>
    rw [permutations]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      obtain ⟨hl, _, hb⟩ := permutation_facts hp
      have hnp : n ∉ p := fun h => Nat.lt_irrefl n (hb n h)
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ List.nodup_range
      intro i j hi hj hij he
      rw [List.mem_range] at hi hj
      exact hij (insert_largest_injective n i j p p hnp hnp (by omega) (by omega) he).1
    · apply List.Pairwise.imp_of_mem _ ih
      intro p q hp hq hpq x hx y hy he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      obtain ⟨hpl, _, hpb⟩ := permutation_facts hp
      obtain ⟨hql, _, hqb⟩ := permutation_facts hq
      rw [List.mem_range] at hi hj
      exact hpq (insert_largest_injective n i j p q
        (fun h => Nat.lt_irrefl n (hpb n h)) (fun h => Nat.lt_irrefl n (hqb n h))
        (by omega) (by omega) he).2

def reflected (n : Nat) (p : List Nat) := p.map (fun i => n - 1 - i)

theorem reflected_permutation {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    reflected n p ∈ permutations n := by
  have hr : reflected n (List.range n) = (List.range n).reverse := by
    unfold reflected
    apply List.ext_getElem (by simp)
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_range,
      List.length_range]
  apply (mem_permutations n _).mpr
  have ht := ((mem_permutations n p).mp hp).map (fun i => n - 1 - i)
  change (reflected n p).Perm (reflected n (List.range n)) at ht
  rw [hr] at ht
  exact ht.trans (List.reverse_perm _)

/-- Count inversions for the determinant sign. -/
def below (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y < x then 1 else 0) + below x ys

def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => below x xs + inversions xs

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => n + pairs n

theorem below_reflected (n x : Nat) (xs : List Nat) (hx : x < n)
    (hn : x ∉ xs) (hb : ∀ i ∈ xs, i < n) :
    below x xs + below (n-1-x) (reflected n xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hxy : x ≠ y := fun he => hn (List.mem_cons.mpr (.inl he))
    have hy := hb y (by simp)
    have ht := ih (fun h => hn (List.mem_cons.mpr (.inr h)))
      (fun i h => hb i (List.mem_cons.mpr (.inr h)))
    change below x (y :: ys) + below (n-1-x) ((n-1-y) :: reflected n ys) = _
    rw [below, below, List.length_cons]
    split <;> split <;> omega

theorem inversions_reflected (n : Nat) (p : List Nat) (hn : p.Nodup)
    (hb : ∀ i ∈ p, i < n) :
    inversions p + inversions (reflected n p) = pairs p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    have hbs : ∀ i ∈ xs, i < n := fun i h => hb i (List.mem_cons.mpr (.inr h))
    have ht := ih hxs hbs
    have hr := below_reflected n x xs (hb x (by simp)) hx hbs
    change inversions (x :: xs) + inversions ((n-1-x) :: reflected n xs) = _
    rw [inversions, inversions, List.length_cons, pairs]
    omega

def sign (p : List Nat) : Int := (-1)^(inversions p)

theorem reflected_sign {n : Nat} {p : List Nat} (hp : p ∈ permutations n) :
    sign p * sign (reflected n p) = (-1)^(pairs n) := by
  obtain ⟨hl, hn, hb⟩ := permutation_facts hp
  rw [sign, sign, ← Int.pow_add, inversions_reflected n p hn hb, hl]

/-- Exponent vector in a product of two determinant terms. -/
def termPowers (g : TypeId) (p q : List Nat) : List Nat :=
  List.zipWith (fun i j => exponent g i + exponent g j) p q

theorem balanced_partner (g : TypeId) (hc : Classical g) {p q : List Nat}
    (hp : p ∈ permutations g.n) (hq : q ∈ permutations g.n) :
    termPowers g p q = List.replicate g.n (h g) ↔ q = reflected g.n p := by
  obtain ⟨hpl, _, hpb⟩ := permutation_facts hp
  obtain ⟨hql, _, hqb⟩ := permutation_facts hq
  unfold termPowers reflected
  constructor
  · intro he
    apply List.ext_getElem (by simp [hpl, hql])
    intro i hi hj
    have hw := (List.ext_getElem_iff.mp he).2 i
      (by simp only [List.length_zipWith, hpl, hql, Nat.min_self]; omega)
      (by rw [List.length_replicate]; omega)
    rw [List.getElem_zipWith, List.getElem_replicate] at hw
    rw [List.getElem_map]
    exact (exponent_matching g hc _ _ (hpb _ (List.getElem_mem (by omega)))
      (hqb _ (List.getElem_mem hi))).mp hw
  · intro he
    apply List.ext_getElem (by simp [hpl, hql])
    intro i hi hj
    rw [List.getElem_zipWith, List.getElem_replicate]
    rw [List.length_replicate] at hj
    apply (exponent_matching g hc _ _ (hpb _ (List.getElem_mem (by omega)))
      (hqb _ (List.getElem_mem (by omega)))).mpr
    have hw := (List.ext_getElem_iff.mp he).2 i (by omega)
      (by rw [List.length_map]; omega)
    rw [List.getElem_map] at hw
    exact hw

def summand (g : TypeId) (a p q : List Nat) : Int :=
  if termPowers g p q = a then sign p * sign q else 0

/-- Signed coefficient of the square of det(y_i ^ e_j), expanded by Leibniz. -/
def determinantCoeff (g : TypeId) (a : List Nat) : Int :=
  sumI ((permutations g.n).map fun p =>
    sumI ((permutations g.n).map (summand g a p)))

theorem sumI_zero {α : Type} (l : List α) (f : α → Int)
    (hf : ∀ x ∈ l, f x = 0) : sumI (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumI (xs.map f) = _
    rw [hf x (by simp), ih (fun i hi => hf i (List.mem_cons.mpr (.inr hi)))]
    rfl

theorem sumI_single {α : Type} (l : List α) (f : α → Int) (x : α)
    (hn : l.Nodup) (hx : x ∈ l) (hf : ∀ y ∈ l, y ≠ x → f y = 0) :
    sumI (l.map f) = f x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    change f y + sumI (ys.map f) = _
    obtain ⟨hy, hn'⟩ := List.nodup_cons.mp hn
    cases List.mem_cons.mp hx with
    | inl he =>
      subst x
      have hz : ∀ z ∈ ys, f z = 0 := fun z hz =>
        hf z (List.mem_cons.mpr (.inr hz)) (fun he => hy (he ▸ hz))
      rw [sumI_zero ys f hz, Int.add_zero]
    | inr ht =>
      have hne : y ≠ x := fun he => hy (he.symm ▸ ht)
      rw [hf y (by simp) hne, Int.zero_add]
      exact ih hn' ht (fun z hz => hf z (List.mem_cons.mpr (.inr hz)))

theorem sumI_const {α : Type} (l : List α) (f : α → Int) (b : Int)
    (hf : ∀ x ∈ l, f x = b) : sumI (l.map f) = (l.length : Int) * b := by
  induction l with
  | nil => exact (Int.zero_mul b).symm
  | cons x xs ih =>
    change f x + sumI (xs.map f) = _
    rw [hf x (by simp), ih (fun i hi => hf i (List.mem_cons.mpr (.inr hi))),
      List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

theorem balanced_determinant (g : TypeId) (hc : Classical g) :
    determinantCoeff g (List.replicate g.n (h g)) =
      (fac g.n : Int) * (-1)^(pairs g.n) := by
  rw [determinantCoeff, ← permutations_length]
  apply sumI_const
  intro p hp
  have hr := reflected_permutation hp
  rw [sumI_single _ _ _ (nodup_permutations _) hr]
  · rw [summand, ite_eq_left ((balanced_partner g hc hp hr).mpr rfl), reflected_sign hp]
  · intro q hq hne
    rw [summand, ite_eq_right (fun he => hne ((balanced_partner g hc hp hq).mp he))]

/-- Scaling all axes by d multiplies a homogeneous term of weight s by d^s. -/
def scaledCoeff (g : TypeId) (a : List Nat) : Int :=
  (((K g)^2 * (scale g)^(wt a) : Nat) : Int) * determinantCoeff g a

theorem balanced_entry (g : TypeId) (hc : Classical g) :
    entry (scaledCoeff g) (List.replicate g.n (h g)) = balancedNat g := by
  rw [entry, scaledCoeff, balanced_determinant g hc, wt_replicate, afac_replicate,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  have ho : (-1 : Int).natAbs = 1 := rfl
  rw [ho, Nat.one_pow, Nat.mul_one]
  rfl

theorem scaled_dvd_balanced (g : TypeId) (hc : Classical g) :
    mixed g (scaledCoeff g) ∣ balancedNat g := by
  rw [← balanced_entry g hc]
  exact mixed_dvd_entry g _ _ (List.length_replicate) (wt_replicate _ _)

theorem scaled_support (g : TypeId) (hg : Valid g) (hc : Classical g)
    {q : Nat} (hp : Prime q) : q ∣ mixed g (scaledCoeff g) ↔ q ≤ h g :=
  classical_support_of_dvd g hg hc _ (scaled_dvd_balanced g hc) hp

end Door21
