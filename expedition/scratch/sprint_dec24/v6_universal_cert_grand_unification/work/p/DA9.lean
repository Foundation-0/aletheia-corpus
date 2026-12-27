import DA8
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

namespace IR
section Checker
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ### Guards -/

/-- One symbol cut by `a e ≤ s - |a|`: it is a shift plus a rescaled symbol, for every coefficient. -/
theorem cut_head {a s : Rat} {e : K} (he : -1 ≤ e ∧ e ≤ 1) (h : inj a * e ≤ inj s - inj (rabs a)) :
    ∃ t, (-1 ≤ t ∧ t ≤ 1) ∧ ∀ v : Rat, inj v * e =
      inj (if a = 0 then 0 else v * (topOf s a - 1) / 2 * (if 0 < a then 1 else -1)) +
        inj (if a = 0 then v else v * (topOf s a + 1) / 2) * t := by
  by_cases z : a = 0
  · refine ⟨e, he, fun v => ?_⟩
    simp only [z, ite_true]; rw [inj_zero]; grind
  · have rp : 0 < rabs a := by simp only [rabs]; split <;> grind
    have rp' := inj_pos (K := K) rp
    have cut : ∀ w : K, inj (rabs a) * w = inj a * e → w ≤ inj (s / rabs a - 1) := fun w hw => by
      rw [inj_sub, inj_div, inj_one]
      have q := nonneg_of_mul_nonneg (b := inj s / inj (rabs a) - 1 - w) rp' (by
        have : inj (K := K) (rabs a) * (inj s / inj (rabs a) - 1 - w) =
          inj s - inj (rabs a) - inj (rabs a) * w := by grind
        rw [this, hw]; grind)
      grind
    by_cases p : 0 < a
    · have ra : rabs a = a := by simp only [rabs]; split <;> grind
      have top : e ≤ inj (topOf s a) := by
        refine le_minO (fun _ k => ?_) (cut e (by rw [ra]))
        cases k; rw [inj_one]; exact he.2
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((topOf s a + 1) / 2)) (y := e - inj ((topOf s a - 1) / 2)) (by
        rw [inj_half, inj_half, inj_add, inj_sub, inj_one]; constructor <;> grind)
      refine ⟨t, ht, fun v => ?_⟩
      simp only [z, p, ite_true, ite_false]
      rw [inj_half, inj_add, inj_one] at et
      rw [inj_half, inj_sub, inj_one] at et
      rw [inj_mul, inj_half, inj_mul, inj_sub, inj_half, inj_mul, inj_add, inj_one]; grind
    · have ra : rabs a = -a := by simp only [rabs]; split <;> grind
      have top : -e ≤ inj (topOf s a) := by
        refine le_minO (fun _ k => ?_) (cut (-e) (by rw [ra, inj_neg]; grind))
        cases k; rw [inj_one]; grind
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((topOf s a + 1) / 2)) (y := e + inj ((topOf s a - 1) / 2)) (by
        rw [inj_half, inj_half, inj_add, inj_sub, inj_one]; constructor <;> grind)
      refine ⟨t, ht, fun v => ?_⟩
      simp only [z, p, ite_false]
      rw [inj_half, inj_add, inj_one] at et
      rw [inj_half, inj_sub, inj_one] at et
      rw [inj_mul, inj_half, inj_mul, inj_sub, inj_half, inj_mul, inj_add, inj_neg, inj_one]; grind

theorem cut_symbols {s : Rat} : ∀ (f : List Rat) {ε : Nat → K}, Small ε → noise ε f ≤ inj s - inj (radius f) →
    ∃ ε', Small ε' ∧ ∀ l, noise ε l = inj (shiftL s f l) + noise ε' (cutL s f l)
  | [], ε, hε, _ => ⟨ε, hε, fun l => by
      cases l with
      | nil => show (0 : K) = inj 0 + 0; rw [inj_zero]; grind
      | cons v l => show noise ε (v :: l) = inj 0 + noise ε (v :: l); rw [inj_zero]; grind⟩
  | a :: f, ε, hε, h => by
    have h' : inj a * ε 0 + noise (fun k => ε (k + 1)) f ≤ inj s - inj (rabs a + radius f) := h
    rw [inj_add] at h'
    have b := noise_bound (ε := fun k => ε (k + 1)) (fun k => hε (k + 1)) f
    have c := abs_bound (K := K) a (hε 0)
    obtain ⟨t, ht, e0⟩ := cut_head (hε 0) (show inj a * ε 0 ≤ inj s - inj (rabs a) by grind)
    obtain ⟨ε', hε', e1⟩ := cut_symbols (s := s) f (ε := fun k => ε (k + 1)) (fun k => hε (k + 1)) (by grind)
    refine ⟨fun k => match k with | 0 => t | k + 1 => ε' k, fun k => ?_, fun l => ?_⟩
    · cases k
      · exact ht
      · exact hε' _
    · cases l with
      | nil => show (0 : K) = inj 0 + 0; rw [inj_zero]; grind
      | cons v l =>
        have p := e0 v
        have q := e1 l
        show inj v * ε 0 + noise _ l = inj (_ + shiftL s f l) + (inj _ * t + noise ε' (cutL s f l))
        rw [inj_add, p, q]; grind

theorem length_cutL (s : Rat) : ∀ f l : List Rat, (cutL s f l).length = l.length
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | a :: f, v :: l => by simp only [cutL, List.length_cons, length_cutL s f l]

/-- Registers in order, each with its concrete value. -/
inductive Rep (ε : Nat → K) (N : Nat) : List AVal → List K → Prop
  | nil : Rep ε N [] []
  | cons {v x vs xs} : Has ε N v x → Rep ε N vs xs → Rep ε N (v :: vs) (x :: xs)

theorem rep_mono {ε ε' : Nat → K} {N M : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) (hN : N ≤ M)
    (e : ∀ k, k < N → ε k = ε' k) : Rep ε' M vs xs := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (has_mono a hN e) ih

theorem rep_snoc {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} {v : AVal} {x : K}
    (h : Rep ε N vs xs) (k : Has ε N v x) : Rep ε N (vs ++ [v]) (xs ++ [x]) := by
  induction h with
  | nil => exact .cons k .nil
  | cons a _ ih => exact .cons a ih

/-- Register `i`. A missing register reads as zero on both sides. -/
def aget (env : List AVal) (i : Nat) : AVal := env.getD i (con 0)
def cget (env : List K) (i : Nat) : K := env.getD i 0

theorem rep_get {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) (i : Nat) :
    Has ε N (aget vs i) (cget xs i) := by
  induction h generalizing i with
  | nil => have := con_sound ε N 0; rw [inj_zero] at this; exact this
  | cons a _ ih =>
    cases i with
    | zero => exact a
    | succ i => exact ih i

theorem rep_args {ε : Nat → K} {N : Nat} {vs : List AVal} {xs : List K} (h : Rep ε N vs xs) :
    ∀ args : List Nat, Rep ε N (args.map (aget vs)) (args.map (cget xs))
  | [] => .nil
  | i :: args => .cons (rep_get h i) (rep_args h args)

def GuardHolds (strict : Bool) (x y : K) : Prop := if strict then x < y else x ≤ y

theorem guard_sound {ε : Nat → K} {N : Nat} {strict : Bool} {u v : AVal} {x y : K} {vs : List AVal}
    {xs : List K} (hε : Small ε) (hu : Has ε N u x) (hv : Has ε N v y) (g : GuardHolds strict x y)
    (h : Rep ε N vs xs) : ∃ ws, assumeLe strict u v vs = some ws ∧ ∃ ε', Small ε' ∧ Rep ε' N ws xs := by
  have d := sub_sound hε hu hv
  have le : x - y ≤ 0 := by simp only [GuardHolds] at g; split at g <;> grind
  simp only [assumeLe]; split
  · rename_i a c f ha hf
    have low := d.1 a ha
    split
    · rename_i bad
      refine absurd bad (fun k => ?_)
      rcases k with k | ⟨s, k⟩
      · have := inj_pos (K := K) k; grind
      · rw [k, inj_zero] at low
        simp only [GuardHolds, s, ite_true] at g; grind
    · obtain ⟨ed, _⟩ := d.2.2 c f hf
      obtain ⟨ε', hε', e⟩ := cut_symbols (s := radius f - c) f hε (by rw [inj_sub]; grind)
      refine ⟨_, rfl, ε', hε', ?_⟩
      clear hu hv d
      induction h with
      | nil => exact .nil
      | cons a _ ih =>
        refine .cons ?_ ih
        rename_i w z _ _ _
        simp only [cutV]; split
        · rename_i c' l hl
          obtain ⟨p, q⟩ := a.2.2 _ _ hl
          refine tight_sound hε' ⟨a.1, a.2.1, fun c'' l'' k => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at k
          obtain ⟨rfl, rfl⟩ := k
          exact ⟨by rw [p, e l, inj_add]; grind, by rw [length_cutL]; exact q⟩
        · rename_i hl
          exact ⟨a.1, a.2.1, fun c' l k => by rw [hl] at k; cases k⟩
  · exact ⟨vs, rfl, ε, hε, h⟩

/-! ### Straight-line blocks -/

inductive Inst
  | const (c : Rat) | input (lo hi : Rat) | neg (a : Nat)
  | add (a b : Nat) | sub (a b : Nat) | mul (a b : Nat) | div (a b : Nat)

/-- Fresh symbols an instruction may use. -/
def cost : Inst → Nat
  | .input _ _ => 1 | .mul _ _ => 1 | .div _ _ => 2 | _ => 0

def step (N : Nat) (env : List AVal) : Inst → Option AVal
  | .const c => some (con c)
  | .input lo hi => var N (some lo) (some hi)
  | .neg a => some (neg (aget env a))
  | .add a b => some (add (aget env a) (aget env b))
  | .sub a b => some (sub (aget env a) (aget env b))
  | .mul a b => some (mul N (a == b) (aget env a) (aget env b))
  | .div a b => match inv N (aget env b) with
    | some w => some (mul (N + 1) false (aget env a) w)
    | none => none

def run : List Inst → Nat → List AVal → Option (Nat × List AVal)
  | [], N, env => some (N, env)
  | i :: is, N, env => match step N env i with
    | some v => run is (N + cost i) (env ++ [v])
    | none => none

/-- Exact meaning of an instruction. An `input` may take any value of its range. -/
def Val (env : List K) : Inst → K → Prop
  | .const c, x => x = inj c
  | .input lo hi, x => inj lo ≤ x ∧ x ≤ inj hi
  | .neg a, x => x = -cget env a
  | .add a b, x => x = cget env a + cget env b
  | .sub a b, x => x = cget env a - cget env b
  | .mul a b, x => x = cget env a * cget env b
  | .div a b, x => x = cget env a / cget env b
def Exec : List Inst → List K → List K → Prop
  | [], env, out => out = env
  | i :: is, env, out => ∃ x, Val env i x ∧ Exec is (env ++ [x]) out
/-- No run divides by zero. -/
def Defined : List Inst → List K → Prop
  | [], _ => True
  | i :: is, env => (∀ a b, i = .div a b → cget env b ≠ 0) ∧ ∀ x, Val env i x → Defined is (env ++ [x])

theorem var_sound {ε : Nat → K} {N : Nat} {lo hi : Option Rat} {v : AVal} {x : K} (hε : Small ε)
    (h : var N lo hi = some v) (h1 : ∀ a, lo = some a → inj a ≤ x) (h2 : ∀ b, hi = some b → x ≤ inj b) :
    ∃ ε', Extends ε ε' N ∧ Has ε' (N + 1) v x := by
  unfold var at h; split at h
  · rename_i a b
    have l1 := h1 a rfl
    have l2 := h2 b rfl
    split at h
    · cases h
      obtain ⟨t, ht, et⟩ := as_symbol (r := inj ((b - a) / 2)) (y := x - inj ((a + b) / 2)) (by
        rw [inj_half, inj_half, inj_sub, inj_add]; constructor <;> grind)
      refine ⟨put ε N t, ⟨put_unit hε ht, put_below ε N t⟩, h1, h2, fun c l k => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      exact ⟨by rw [noise_fresh, put_at, et]; grind, by rw [length_fresh]; omega⟩
    · split at h
      · cases h; rename_i e; subst e
        have e : x = inj a := by grind
        rw [e]; exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, con_sound ε _ a⟩
      · cases h
  · cases h
    exact ⟨ε, ⟨hε, fun _ _ => rfl⟩, h1, h2, fun _ _ k => by cases k⟩

theorem step_sound {ε : Nat → K} {N : Nat} {env : List AVal} {xs : List K} {i : Inst} {v : AVal} (hε : Small ε)
    (h : Rep ε N env xs) (hs : step N env i = some v) :
    (∀ a b, i = .div a b → cget xs b ≠ 0) ∧
      ∀ x, Val xs i x → ∃ ε', Extends ε ε' N ∧ Has ε' (N + cost i) v x := by
  have same : Extends ε ε N := ⟨hε, fun _ _ => rfl⟩
  cases i with
  | const c => cases hs; exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = inj c from hx]; exact con_sound ε _ c⟩⟩
  | input lo hi =>
    exact ⟨by simp, fun x hx => var_sound (lo := some lo) (hi := some hi) hε hs (fun a k => by cases k; exact hx.1) (fun a k => by cases k; exact hx.2)⟩
  | neg a => cases hs; exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact neg_sound hε (rep_get h a)⟩⟩
  | add a b =>
    cases hs
    exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact add_sound hε (rep_get h a) (rep_get h b)⟩⟩
  | sub a b =>
    cases hs
    exact ⟨by simp, fun x hx => ⟨ε, same, by rw [show x = _ from hx]; exact sub_sound hε (rep_get h a) (rep_get h b)⟩⟩
  | mul a b =>
    cases hs
    exact ⟨by simp, fun x hx => by
      rw [show x = _ from hx]
      exact mul_sound hε (rep_get h a) (rep_get h b) fun e => by rw [show a = b by simpa using e]⟩
  | div a b =>
    simp only [step] at hs; split at hs
    · rename_i w hw; cases hs
      obtain ⟨nz, ε₁, e₁, hw'⟩ := inv_sound hε (rep_get h b) hw
      refine ⟨fun a' b' k => by cases k; exact nz, fun x hx => ?_⟩
      obtain ⟨ε₂, e₂, r⟩ := mul_sound (same := false) e₁.1 (has_mono (rep_get h a) (Nat.le_succ N) e₁.2) hw' (by simp)
      refine ⟨ε₂, ⟨e₂.1, fun k hk => (e₁.2 k hk).trans (e₂.2 k (by omega))⟩, ?_⟩
      have e : x = cget xs a * (1 / cget xs b) := by rw [show x = _ from hx]; grind
      rw [e]; exact r
    · cases hs

theorem run_sound {is : List Inst} : ∀ {ε : Nat → K} {N M : Nat} {env out : List AVal} {xs : List K}, Small ε →
    Rep ε N env xs → run is N env = some (M, out) →
      Defined is xs ∧ ∀ ys, Exec is xs ys → ∃ ε', Small ε' ∧ Rep ε' M out ys := by
  induction is with
  | nil => intro ε N M env out xs hε h k; cases k; exact ⟨trivial, fun ys e => ⟨ε, hε, by rw [show ys = xs from e]; exact h⟩⟩
  | cons i is ih =>
    intro ε N M env out xs hε h k
    simp only [run] at k; split at k
    · rename_i v hv
      obtain ⟨dz, s⟩ := step_sound hε h hv
      have next : ∀ x, Val xs i x → Defined is (xs ++ [x]) ∧
          ∀ ys, Exec is (xs ++ [x]) ys → ∃ ε', Small ε' ∧ Rep ε' M out ys := fun x hx => by
        obtain ⟨ε', e, r⟩ := s x hx
        exact ih e.1 (rep_snoc (rep_mono h (Nat.le_add_right _ _) e.2) r) k
      exact ⟨⟨dz, fun x hx => (next x hx).1⟩, fun ys ⟨x, hx, r⟩ => (next x hx).2 ys r⟩
    · cases k

/-! ### Boxes and their finite covers -/

abbrev Box := List (Option Rat × Option Rat)
/-- The states a box stands for. -/
def InBox : Box → List K → Prop
  | [], [] => True
  | (lo, hi) :: b, x :: xs => (∀ a, lo = some a → inj a ≤ x) ∧ (∀ a, hi = some a → x ≤ inj a) ∧ InBox b xs
  | _, _ => False

def enter : Nat → Box → Option (Nat × List AVal)
  | N, [] => some (N, [])
  | N, (lo, hi) :: b => match var N lo hi, enter (N + 1) b with
    | some v, some (M, vs) => some (M, v :: vs)
    | _, _ => none

theorem enter_sound {b : Box} : ∀ {ε : Nat → K} {N M : Nat} {vs : List AVal} {xs : List K}, Small ε → InBox b xs →
    enter N b = some (M, vs) → N ≤ M ∧ ∃ ε', Extends ε ε' N ∧ Rep ε' M vs xs := by
  induction b with
  | nil =>
    intro ε N M vs xs hε h k
    cases k
    cases xs with
    | nil => exact ⟨Nat.le_refl _, ε, ⟨hε, fun _ _ => rfl⟩, .nil⟩
    | cons => exact h.elim
  | cons ax b ih =>
    intro ε N M vs xs hε h k
    obtain ⟨lo, hi⟩ := ax
    cases xs with
    | nil => exact h.elim
    | cons x xs =>
      simp only [enter] at k; split at k
      · rename_i v M' vs' hv he
        cases k
        obtain ⟨ε₁, e₁, r₁⟩ := var_sound hε hv h.1 h.2.1
        obtain ⟨le, ε₂, e₂, r₂⟩ := ih e₁.1 h.2.2 he
        exact ⟨by omega, ε₂, ⟨e₂.1, fun k hk => (e₁.2 k hk).trans (e₂.2 k (by omega))⟩, .cons (has_mono r₁ le e₂.2) r₂⟩
      · cases k

/-- Point `j` of the `k`-fold division of `[a, b]`. -/
def knot (a b : Rat) (k j : Nat) : Rat := a + (b - a) * (j : Rat) / (k : Rat)
/-- `k` equal pieces of one axis. An unbounded axis is not split. -/
def pieces : Option Rat × Option Rat → Nat → Box
  | (some a, some b), k =>
    if k ≤ 1 then [(some a, some b)]
    else (List.range k).map fun j => (some (knot a b k j), some (knot a b k (j + 1)))
  | ax, _ => [ax]
def cells : Box → List Nat → List Box
  | [], _ => [[]]
  | ax :: b, ks => (pieces ax (ks.headD 1)).flatMap fun p => (cells b ks.tail).map (p :: ·)

theorem some_step (p : Nat → K) (x : K) (h0 : p 0 ≤ x) : ∀ k, 0 < k → x ≤ p k → ∃ j, j < k ∧ p j ≤ x ∧ x ≤ p (j + 1)
  | 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | k + 1, _, hk => by
    by_cases c : p k ≤ x
    · exact ⟨k, Nat.lt_succ_self k, c, hk⟩
    · by_cases z : k = 0
      · subst z; exact absurd h0 c
      · obtain ⟨j, a, b⟩ := some_step p x h0 k (by omega) (by grind)
        exact ⟨j, by omega, b⟩

theorem pieces_cover {ax : Option Rat × Option Rat} {k : Nat} {x : K} (h1 : ∀ a, ax.1 = some a → inj a ≤ x)
    (h2 : ∀ a, ax.2 = some a → x ≤ inj a) :
    ∃ p, p ∈ pieces ax k ∧ (∀ a, p.1 = some a → inj a ≤ x) ∧ ∀ a, p.2 = some a → x ≤ inj a := by
  unfold pieces; split
  · rename_i a b
    split
    · exact ⟨_, List.mem_singleton.2 rfl, h1, h2⟩
    · rename_i hk
      have kp : (0 : Rat) < (k : Rat) := OrderedRing.pos_natCast_of_pos k (by omega)
      let p : Nat → Rat := knot a b k
      have p0 : p 0 = a := by
        show a + (b - a) * ((0 : Nat) : Rat) / (k : Rat) = a
        rw [show ((0 : Nat) : Rat) = 0 from Semiring.natCast_zero]; grind
      have pk : p k = b := by show a + (b - a) * (k : Rat) / (k : Rat) = b; grind
      obtain ⟨j, hj, l, u⟩ := some_step (fun j => inj (K := K) (p j)) x (by simp only [p0]; exact h1 a rfl) k (by omega)
        (by simp only [pk]; exact h2 b rfl)
      exact ⟨(some (p j), some (p (j + 1))), List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩,
        fun _ e => by cases e; exact l, fun _ e => by cases e; exact u⟩
  · exact ⟨_, List.mem_singleton.2 rfl, h1, h2⟩

theorem cells_cover : ∀ {b : Box} {ks : List Nat} {xs : List K}, InBox b xs → ∃ c, c ∈ cells b ks ∧ InBox c xs
  | [], _, [], h => ⟨[], List.mem_singleton.2 rfl, h⟩
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | (lo, hi) :: b, ks, x :: xs, h => by
    obtain ⟨p, hp, l, u⟩ := pieces_cover (ax := (lo, hi)) (k := ks.headD 1) h.1 h.2.1
    obtain ⟨c, hc, ic⟩ := cells_cover (ks := ks.tail) h.2.2
    exact ⟨p :: c, List.mem_flatMap.2 ⟨p, hp, List.mem_map.2 ⟨c, hc, rfl⟩⟩, l, u, ic⟩

/-! ### Programs, certificates and the check -/

/-- An edge: an optional guard `(strict, a, b)`, the target block and the registers passed on. -/
structure Edge where
  guard : Option (Bool × Nat × Nat)
  target : Nat
  args : List Nat
structure Block where
  insts : List Inst
  out : List Edge
  trap : Bool
/-- The two edges of a branch on `a ≤ b`, or on `a < b` when `strict`. -/
def branch (strict : Bool) (a b : Nat) (t e : Nat × List Nat) : List Edge :=
  [⟨some (strict, a, b), t.1, t.2⟩, ⟨some (!strict, b, a), e.1, e.2⟩]
/-- A range claim for one register at the end of one block. -/
structure Claim where
  block : Nat
  reg : Nat
  lo : Option Rat
  hi : Option Rat
  strict : Bool
/-- A program with its initial box, a box (and a split) for every block, and claims.
`none` asserts that a block is never reached. -/
structure Cert where
  blocks : List Block
  pre : Box
  states : List (Option (Box × List Nat))
  claims : List Claim

def inside (v : AVal) (lo hi : Option Rat) (strict : Bool) : Bool :=
  (match lo, v.lo with
    | none, _ => true
    | some _, none => false
    | some b, some a => if strict then decide (b < a) else decide (b ≤ a)) &&
  (match hi, v.hi with
    | none, _ => true
    | some _, none => false
    | some b, some a => if strict then decide (a < b) else decide (a ≤ b))
def allInside : List AVal → Box → Bool
  | [], [] => true
  | v :: vs, (lo, hi) :: b => inside v lo hi false && allInside vs b
  | _, _ => false

def lands (states : List (Option (Box × List Nat))) (t : Nat) (vs : List AVal) : Bool :=
  match states[t]? with
  | some (some (box, _)) => allInside vs box
  | _ => false
def edgeOK (states : List (Option (Box × List Nat))) (env : List AVal) (e : Edge) : Bool :=
  match e.guard with
  | none => lands states e.target (e.args.map (aget env))
  | some (s, a, b) => match assumeLe s (aget env a) (aget env b) (e.args.map (aget env)) with
    | none => true
    | some vs => lands states e.target vs
def cellOK (C : Cert) (i : Nat) (B : Block) (c : Box) : Bool :=
  match enter 0 c with
  | none => false
  | some (N, vs) => match run B.insts N vs with
    | none => false
    | some (_, env) => B.out.all (edgeOK C.states env) &&
        C.claims.all fun q => q.block != i || inside (aget env q.reg) q.lo q.hi q.strict
def blockOK (C : Cert) (i : Nat) (B : Block) : Bool :=
  match C.states[i]? with
  | some (some (box, ks)) => !B.trap && (cells box ks).all (cellOK C i B)
  | some none => true
  | none => false
def blocksOK (C : Cert) : Nat → List Block → Bool
  | _, [] => true
  | i, B :: Bs => blockOK C i B && blocksOK C (i + 1) Bs
def preOK (C : Cert) : Bool :=
  match enter 0 C.pre with
  | some (_, vs) => lands C.states 0 vs
  | none => false
def claimsOK (C : Cert) : Bool :=
  C.claims.all fun q => match C.states[q.block]? with | some (some _) => decide (q.block < C.blocks.length) | _ => false
/-- The whole check. It computes; nothing in it is assumed. -/
def check (C : Cert) : Bool := preOK C && (blocksOK C 0 C.blocks && claimsOK C)
end Checker
end IR
end UniversalCertUnification
