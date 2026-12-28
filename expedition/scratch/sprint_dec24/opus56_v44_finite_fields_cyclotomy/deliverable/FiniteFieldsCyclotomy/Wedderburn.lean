import FiniteFieldsCyclotomy.Cyclotomic

/-!
# Wedderburn's little theorem

A finite division ring is commutative. The centre has `q` elements, the ring has `q^n`, and the
centraliser of `a` has `q^d` with `d ∣ n`. Counting conjugacy classes gives
`q^n - 1 = (q - 1) + Σ (q^n - 1) / (q^d - 1)`, with one term for each class outside the centre. For
`n ≥ 2` the number `Φ_n(q)` divides all the other terms, so it divides `q - 1`. That contradicts
`Φ_n(q) > q - 1`.
-/

namespace FiniteFieldsCyclotomy

open Lean.Grind Poly

universe u v

section Subrings

variable {D : Type u} [DivRing D]

/-- The centre: the elements that commute with everything. -/
def Center (D : Type u) [DivRing D] : D → Prop := fun z => ∀ x : D, z * x = x * z

/-- The centraliser of `a`: the elements that commute with `a`. -/
def Centralizer (a : D) : D → Prop := fun x => x * a = a * x

theorem commute_inv {a x : D} (ha : a ≠ 0) (h : a * x = x * a) : a⁻¹ * x = x * a⁻¹ := by
  apply mul_left_cancel ha
  apply mul_right_cancel ha
  have h1 : a * (a⁻¹ * x) * a = (a * a⁻¹) * (x * a) := by grind
  have h2 : a * (x * a⁻¹) * a = (a * x) * (a⁻¹ * a) := by grind
  rw [h1, h2, DivRing.mul_inv a ha, inv_mul ha, h]; grind

theorem centralizer_isSubfield (a : D) : IsSubfield (Centralizer a) where
  one := (Semiring.one_mul a).trans (Semiring.mul_one a).symm
  add x y hx hy := by
    have hx : x * a = a * x := hx
    have hy : y * a = a * y := hy
    show (x + y) * a = a * (x + y)
    rw [Semiring.right_distrib, hx, hy, Semiring.left_distrib]
  neg x hx := by
    have hx : x * a = a * x := hx
    show -x * a = a * -x
    have : -x * a = -(x * a) := by grind
    rw [this, hx]; grind
  mul x y hx hy := by
    have hx : x * a = a * x := hx
    have hy : y * a = a * y := hy
    show x * y * a = a * (x * y)
    rw [Semiring.mul_assoc, hy, ← Semiring.mul_assoc, hx, Semiring.mul_assoc]
  inv x hx h := commute_inv h hx

theorem center_iff {z : D} : Center D z ↔ ∀ x, Centralizer x z := Iff.rfl

/-- The centre is a commutative division ring. -/
theorem center_isSubfield : IsSubfield (Center D) where
  one x := (centralizer_isSubfield x).one
  add a b ha hb x := (centralizer_isSubfield x).add a b (ha x) (hb x)
  neg a ha x := (centralizer_isSubfield x).neg a (ha x)
  mul a b ha hb x := (centralizer_isSubfield x).mul a b (ha x) (hb x)
  inv a ha h x := (centralizer_isSubfield x).inv a (ha x) h

/-- `b = u a u⁻¹` for some `u ≠ 0`. -/
def Conj (a b : D) : Prop := ∃ u : D, u ≠ 0 ∧ u * a = b * u

theorem Conj.refl (a : D) : Conj a a := ⟨1, DivRing.one_ne_zero, by grind⟩

theorem Conj.symm {a b : D} (h : Conj a b) : Conj b a := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
  apply mul_left_cancel hu
  apply mul_right_cancel hu
  have h1 : u * (u⁻¹ * b) * u = (u * u⁻¹) * (b * u) := by grind
  have h2 : u * (a * u⁻¹) * u = (u * a) * (u⁻¹ * u) := by grind
  rw [h1, h2, DivRing.mul_inv u hu, inv_mul hu, e]; grind

theorem Conj.trans {a b c : D} (h : Conj a b) (h' : Conj b c) : Conj a c := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨v, hv, e'⟩ := h'
  refine ⟨v * u, mul_ne_zero hv hu, ?_⟩
  rw [Semiring.mul_assoc, e, ← Semiring.mul_assoc, e', Semiring.mul_assoc]

variable [Fintype D]

/-- **Orbit and stabiliser.** The class of `a` has `(|D| - 1) / (|C(a)| - 1)` members. -/
theorem class_mul_centralizer (a : D) :
    card (Conj a) * card (fun x => Centralizer a x ∧ x ≠ 0) = card fun x : D => x ≠ 0 := by
  classical
  obtain ⟨U, hU, eU, mU⟩ := exists_list fun x : D => x ≠ 0
  obtain ⟨K, hK, eK, mK⟩ := exists_list (Conj a)
  rw [← eU, ← eK]
  have h1 := length_eq_lsum U (fun u => u * a * u⁻¹) K hK fun u hu => (mK _).2 ⟨u, (mU u).1 hu, by
    rw [Semiring.mul_assoc, inv_mul ((mU u).1 hu), Semiring.mul_one]⟩
  rw [h1, lsum_congr (g := fun _ => card (fun x => Centralizer a x ∧ x ≠ 0) * 1) fun b hb => ?_, lsum_mul,
    lsum_ones, Nat.mul_comm]
  -- the elements that send `a` to `b` are the products `v x` with `x` in the centraliser
  obtain ⟨v, hv, e⟩ := (mK b).1 hb
  obtain ⟨C, hC, eC, mC⟩ := exists_list fun x => Centralizer a x ∧ x ≠ 0
  rw [Nat.mul_one, ← eC, ← List.length_map (f := fun x => v * x) (as := C)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hU.filter _)
    (nodup_map_of_inj hC fun x y _ _ h => mul_left_cancel hv h)).2 fun u => ?_)
  rw [List.mem_filter, mU, beq_iff_eq, List.mem_map]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨v⁻¹ * u, (mC _).2 ⟨?_, mul_ne_zero (inv_ne_zero hv) hu⟩, by
      rw [← Semiring.mul_assoc, DivRing.mul_inv v hv, Semiring.one_mul]⟩
    have h2 : u * a = b * u := by rw [← h, Semiring.mul_assoc, inv_mul hu, Semiring.mul_one]
    show v⁻¹ * u * a = a * (v⁻¹ * u)
    apply mul_left_cancel hv
    have h3 : v * (v⁻¹ * u * a) = (v * v⁻¹) * (u * a) := by grind
    have h4 : v * (a * (v⁻¹ * u)) = (v * a) * v⁻¹ * u := by grind
    have h5 : b * v * v⁻¹ * u = b * (v * v⁻¹) * u := by grind
    rw [h3, h4, DivRing.mul_inv v hv, h2, e, h5, DivRing.mul_inv v hv]; grind
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx, hx0⟩ := (mC x).1 hx
    have hx : x * a = a * x := hx
    have hvx := mul_ne_zero hv hx0
    refine ⟨hvx, ?_⟩
    apply mul_right_cancel hvx
    rw [Semiring.mul_assoc, inv_mul hvx, Semiring.mul_one, Semiring.mul_assoc, hx, ← Semiring.mul_assoc, e,
      Semiring.mul_assoc]

/-- A set closed under conjugation is a disjoint union of classes: a list of representatives. -/
theorem exists_representatives (S : D → Prop) (hS : ∀ a b, S a → Conj a b → S b) :
    ∃ reps : List D, (∀ a, a ∈ reps → S a) ∧ reps.Pairwise (fun a b => ¬ Conj a b) ∧
      (∀ b, S b → ∃ a, a ∈ reps ∧ Conj a b) ∧ card S = lsum reps fun a => card (Conj a) := by
  generalize hm : card S = m
  induction m using Nat.strongRecOn generalizing S with
  | _ m ih =>
    by_cases h : ∃ a, S a
    · obtain ⟨a, ha⟩ := h
      have h1 := card_split S (Conj a)
      have h2 : card (fun x => S x ∧ Conj a x) = card (Conj a) :=
        card_congr fun x => ⟨And.right, fun h => ⟨hS a x ha h, h⟩⟩
      have h3 : 0 < card (Conj a) := card_pos.2 ⟨a, Conj.refl a⟩
      obtain ⟨reps, r1, r2, r3, r4⟩ := ih (card fun x => S x ∧ ¬ Conj a x) (by omega) _
        (fun x y hx hxy => ⟨hS x y hx.1 hxy, fun h => hx.2 (h.trans hxy.symm)⟩) rfl
      refine ⟨a :: reps, fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ ha) fun h => (r1 x h).1,
        List.pairwise_cons.2 ⟨fun x hx => (r1 x hx).2, r2⟩, fun b hb => ?_, ?_⟩
      · by_cases h : Conj a b
        · exact ⟨a, .head _, h⟩
        · obtain ⟨x, hx, hxb⟩ := r3 b ⟨hb, h⟩
          exact ⟨x, .tail _ hx, hxb⟩
      · rw [lsum_cons, ← r4, ← h2, ← h1, hm]
    · refine ⟨[], fun _ h => by simp at h, List.Pairwise.nil, fun b hb => absurd ⟨b, hb⟩ h, ?_⟩
      rw [← hm, card_empty fun x hx => h ⟨x, hx⟩]; rfl

/-- The sizes in a finite division ring: `|Z| = q`, `|D| = q^n`, and `|C(a)| = q^d` with `d ∣ n`. The
exponent `d` is smaller than `n` when `a` is not central. -/
theorem centralizer_sizes (D : Type u) [DivRing D] [Fintype D] : ∃ n, 0 < n ∧ size D = card (Center D) ^ n ∧
    ∀ a : D, ∃ d, d ∣ n ∧ 0 < d ∧ card (Centralizer a) = card (Center D) ^ d ∧ (¬ Center D a → d < n) := by
  have hZ := center_isSubfield (D := D)
  have hq := hZ.card_ge_two
  obtain ⟨n, hn⟩ := size_eq_pow hZ
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e => by
    have := (IsSubfield.univ (D := D)).card_ge_two
    rw [card_univ, hn, e, Nat.pow_zero] at this
    omega
  refine ⟨n, hn0, hn, fun a => ?_⟩
  have hC := centralizer_isSubfield a
  obtain ⟨d, hd⟩ := card_subspace hZ (V := Centralizer a) ⟨hC.zero, hC.add, fun c x hc hx => hC.mul c x (hc a) hx⟩
  obtain ⟨m, hm⟩ := size_eq_pow hC
  rw [hn, hd, ← Nat.pow_mul] at hm
  have hdn : d ∣ n := ⟨m, pow_inj_exp hq hm⟩
  refine ⟨d, hdn, Nat.pos_of_dvd_of_pos hdn hn0, hd, fun ha => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, ¬ Centralizer a x := by
    apply Classical.byContradiction
    intro h
    exact ha fun x => (Classical.byContradiction fun hx => h ⟨x, hx⟩ : x * a = a * x).symm
  have h1 := card_lt (s := Centralizer a) (t := fun _ => True) (fun _ _ => trivial) trivial hx
  rw [card_univ, hn, hd] at h1
  exact (Nat.pow_lt_pow_iff_right hq).1 h1

/-- **The class equation** `q^n - 1 = (q - 1) + Σ (q^n - 1) / (q^d - 1)`. The sum has one term for each
conjugacy class outside the centre, and `d` is a proper divisor of `n`. -/
theorem class_equation (D : Type u) [DivRing D] [Fintype D] : ∃ (n : Nat) (reps : List D) (d : D → Nat),
    0 < n ∧ size D = card (Center D) ^ n ∧
    (∀ a, a ∈ reps → ¬ Center D a ∧ card (Centralizer a) = card (Center D) ^ d a ∧ d a ∣ n ∧ 0 < d a ∧ d a < n) ∧
    reps.Pairwise (fun a b => ¬ Conj a b) ∧ (∀ b, ¬ Center D b → ∃ a, a ∈ reps ∧ Conj a b) ∧
    card (Center D) ^ n - 1 = (card (Center D) - 1) +
      lsum reps fun a => (card (Center D) ^ n - 1) / (card (Center D) ^ d a - 1) := by
  classical
  obtain ⟨n, hn0, hn, hd⟩ := centralizer_sizes D
  have hZ := center_isSubfield (D := D)
  have hq := hZ.card_ge_two
  obtain ⟨reps, r1, r2, r3, r4⟩ := exists_representatives (fun a : D => ¬ Center D a) fun a b ha hab hb => by
    obtain ⟨u, hu, e⟩ := hab
    have : a = b := by
      apply mul_left_cancel hu
      rw [e, hb u]
    exact ha (this ▸ hb)
  let d : D → Nat := fun a => (hd a).choose
  have hdd : ∀ a, d a ∣ n ∧ 0 < d a ∧ card (Centralizer a) = card (Center D) ^ d a ∧ (¬ Center D a → d a < n) :=
    fun a => (hd a).choose_spec
  refine ⟨n, reps, d, hn0, hn, fun a ha => ⟨r1 a ha, (hdd a).2.2.1, (hdd a).1, (hdd a).2.1, (hdd a).2.2.2 (r1 a ha)⟩,
    r2, r3, ?_⟩
  have h1 := card_compl (Center D)
  rw [r4, hn] at h1
  have h2 : lsum reps (fun a => (card (Center D) ^ n - 1) / (card (Center D) ^ d a - 1)) =
      lsum reps fun a => card (Conj a) := by
    refine lsum_congr fun a ha => ?_
    have h3 := class_mul_centralizer a
    have h4 := card_erase (centralizer_isSubfield a).zero
    have h5 := card_erase (s := fun _ : D => True) (a := 0) trivial
    have h6 : card (fun x : D => True ∧ x ≠ 0) = card fun x : D => x ≠ 0 := card_congr fun x => by simp
    rw [card_univ, h6, hn] at h5
    rw [(hdd a).2.2.1] at h4
    have h7 := two_le_pow hq (hdd a).2.1
    rw [show card (Center D) ^ n - 1 = card fun x : D => x ≠ 0 by omega, ← h3,
      show card (Center D) ^ d a - 1 = card fun x => Centralizer a x ∧ x ≠ 0 by omega]
    exact Nat.mul_div_cancel _ (by omega)
  rw [h2]; omega

/-- **Wedderburn's little theorem.** Multiplication in a finite division ring is commutative. -/
theorem wedderburn (D : Type u) [DivRing D] [Fintype D] : ∀ a b : D, a * b = b * a := by
  obtain ⟨n, reps, d, hn0, hn, hd, _, _, heq⟩ := class_equation D
  have hq := (center_isSubfield (D := D)).card_ge_two
  generalize hqq : card (Center D) = q at hn hd heq hq
  have h1 : n = 1 := by
    apply Classical.byContradiction
    intro hne
    have hn2 : 2 ≤ n := by omega
    have hq' : (2 : Int) ≤ q := by omega
    let P : Int := eval (q : Int) (Phi n)
    have hP : (q : Int) - 1 < P := Phi_gt hn2 hq'
    -- `P` divides every term of the sum
    have hterm : ∀ a, a ∈ reps → P ∣ (((q ^ n - 1) / (q ^ d a - 1) : Nat) : Int) := by
      intro a ha
      obtain ⟨_, _, h2, h3, h4⟩ := hd a ha
      obtain ⟨S, hS⟩ := Phi_dvd_quotient hn0 h2 h4 q
      have h5 := two_le_pow hq h3
      have h6 := two_le_pow hq hn0
      have e1 : ((q ^ n - 1 : Nat) : Int) = (q : Int) ^ n - 1 := by
        rw [Int.natCast_sub (by omega), Int.natCast_pow]; rfl
      have e2 : ((q ^ d a - 1 : Nat) : Int) = (q : Int) ^ d a - 1 := by
        rw [Int.natCast_sub (by omega), Int.natCast_pow]; rfl
      refine ⟨S, ?_⟩
      rw [Int.natCast_ediv, e1, e2, hS]
      have e3 : eval (q : Int) (Phi n) * ((q : Int) ^ d a - 1) * S = P * S * ((q : Int) ^ d a - 1) := by
        show P * _ * S = _; grind
      rw [e3]
      exact Int.mul_ediv_cancel _ (by omega)
    have hsum : P ∣ ((lsum reps fun a => (q ^ n - 1) / (q ^ d a - 1) : Nat) : Int) := by
      rw [natCast_lsum]
      have : ∀ l : List D, (∀ a, a ∈ l → P ∣ (((q ^ n - 1) / (q ^ d a - 1) : Nat) : Int)) →
          P ∣ lsum l fun a => (((q ^ n - 1) / (q ^ d a - 1) : Nat) : Int) := by
        intro l
        induction l with
        | nil => exact fun _ => ⟨0, (Int.mul_zero P).symm⟩
        | cons a l ih => exact fun h => Int.dvd_add (h a (.head _)) (ih fun x hx => h x (.tail _ hx))
      exact this reps hterm
    have htot : P ∣ (q : Int) ^ n - 1 := by
      obtain ⟨S, hS⟩ := Phi_dvd_quotient hn0 (Nat.one_dvd n) (by omega) q
      exact ⟨((q : Int) ^ 1 - 1) * S, by rw [hS, Int.mul_assoc]⟩
    have h6 := two_le_pow hq hn0
    have e1 : ((q ^ n - 1 : Nat) : Int) = (q : Int) ^ n - 1 := by
      rw [Int.natCast_sub (by omega), Int.natCast_pow]; rfl
    have h7 : P ∣ (q : Int) - 1 := by
      have h8 := congrArg (fun k : Nat => (k : Int)) heq
      simp only [e1, Int.natCast_add] at h8
      have h9 : (q : Int) - 1 = ((q : Int) ^ n - 1) -
          ((lsum reps fun a => (q ^ n - 1) / (q ^ d a - 1) : Nat) : Int) := by omega
      rw [h9]; exact Int.dvd_sub htot hsum
    have := Int.le_of_dvd (by omega) h7
    omega
  rw [h1, Nat.pow_one] at hn
  intro a b
  exact eq_of_card_le (s := Center D) (t := fun _ => True) (fun _ _ => trivial)
    (by rw [card_univ, hn, hqq]; exact Nat.le_refl q) a trivial b

/-- A finite division ring is a field, with the same operations. -/
@[instance_reducible] def wedderburnField (D : Type u) [inst : DivRing D] [Fintype D] : Fld D :=
  { inst with mul_comm := wedderburn D }

end Subrings

/-- **A finite ring with `1 ≠ 0` and without zero divisors is commutative.** It is a division ring,
because multiplication by a nonzero element is injective and hence surjective. -/
theorem finite_domain_comm {R : Type u} [inst : Ring R] [Fintype R] (h1 : (1 : R) ≠ 0)
    (h : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) : ∀ a b : R, a * b = b * a := by
  classical
  have hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1 := fun a ha =>
    surj_of_inj (f := fun b => a * b) (fun b c e => by
      have : a * (b - c) = 0 := by
        have h2 : a * (b - c) = a * b - a * c := by grind
        have e : a * b = a * c := e
        rw [h2, e]; grind
      exact eq_of_sub_eq_zero ((h _ _ this).resolve_left ha)) 1
  letI : DivRing R := { inst with
    inv := fun a => if h : ∃ b, a * b = 1 then h.choose else 0
    one_ne_zero := h1
    mul_inv := fun a ha => by
      have h2 := hinv a ha
      show a * (if h : ∃ b, a * b = 1 then h.choose else 0) = 1
      simp only [h2, ↓reduceDIte]
      exact h2.choose_spec }
  exact wedderburn R

end FiniteFieldsCyclotomy
