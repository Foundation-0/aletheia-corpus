/-
LPI-274C. Union-closed families: standalone kernel-checked file.
No imports, no sorry, no axiom declarations, no native evaluation.
Local sets are Nat bitmasks (element i+1 is bit i); outside parts are `Bits k`.
-/
set_option maxRecDepth 100000
namespace Frankl

/-! ## Finite sums and the cube -/
def ind : Bool → Nat → Nat
  | true, x => x
  | false, _ => 0

def sumL {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + sumL f l

/-- Subsets of a k-point ground set. -/
inductive Bits : Nat → Type
  | nil : Bits 0
  | cons {n : Nat} : Bool → Bits n → Bits (n+1)

def Bits.empty : (k : Nat) → Bits k
  | 0 => .nil
  | k+1 => .cons false (Bits.empty k)

def Bits.hd : {k : Nat} → Bits k → Bool
  | _, .nil => false
  | _, .cons a _ => a
def Bits.tl : {k : Nat} → Bits k → Bits (k-1)
  | _, .nil => .nil
  | _, .cons _ s => s
def Bits.union : {k : Nat} → Bits k → Bits k → Bits k
  | 0, _, _ => .nil
  | _+1, s, t => .cons (s.hd || t.hd) (Bits.union s.tl t.tl)

def Bits.mem : {k : Nat} → Nat → Bits k → Bool
  | _, _, .nil => false
  | _, 0, .cons a _ => a
  | _, i+1, .cons _ s => Bits.mem i s

/-- Sum over all subsets of a k-point ground set. -/
def cube : (k : Nat) → (Bits k → Nat) → Nat
  | 0, f => f .nil
  | k+1, f => cube k (fun s => f (.cons false s)) + cube k (fun s => f (.cons true s))

theorem union_self : {k : Nat} → (s : Bits k) → s.union s = s
  | _, .nil => rfl
  | _, .cons true s => congrArg (Bits.cons true) (union_self s)
  | _, .cons false s => congrArg (Bits.cons false) (union_self s)

theorem union_empty : {k : Nat} → (s : Bits k) → s.union (Bits.empty k) = s
  | _, .nil => rfl
  | _, .cons true s => congrArg (Bits.cons true) (union_empty s)
  | _, .cons false s => congrArg (Bits.cons false) (union_empty s)

theorem ind_add (b : Bool) (x y : Nat) : ind b (x+y) = ind b x + ind b y := by cases b <;> rfl
theorem ind_mul (b : Bool) (c x : Nat) : ind b (c*x) = c * ind b x := by cases b <;> rfl
theorem ind_le (b : Bool) {x y : Nat} (h : x ≤ y) : ind b x ≤ ind b y := by
  cases b
  · exact Nat.le_refl 0
  · exact h

theorem sumL_congr {α : Type} {f g : α → Nat} (h : ∀ a, f a = g a) :
    ∀ l, sumL f l = sumL g l
  | [] => rfl
  | a :: l => by show f a + sumL f l = g a + sumL g l; rw [h a, sumL_congr h l]

theorem sumL_le {α : Type} {f g : α → Nat} (h : ∀ a, f a ≤ g a) :
    ∀ l, sumL f l ≤ sumL g l
  | [] => Nat.le_refl 0
  | a :: l => Nat.add_le_add (h a) (sumL_le h l)

theorem sumL_add {α : Type} (f g : α → Nat) :
    ∀ l, sumL (fun a => f a + g a) l = sumL f l + sumL g l
  | [] => rfl
  | a :: l => by
    show f a + g a + sumL (fun a => f a + g a) l = (f a + sumL f l) + (g a + sumL g l)
    rw [sumL_add f g l]; exact Nat.add_add_add_comm _ _ _ _

theorem sumL_mul {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l, sumL (fun a => c * f a) l = c * sumL f l
  | [] => rfl
  | a :: l => by
    show c * f a + sumL (fun a => c * f a) l = c * (f a + sumL f l)
    rw [sumL_mul c f l]; exact (Nat.mul_add _ _ _).symm

theorem sumL_map {α β : Type} (f : β → Nat) (g : α → β) :
    ∀ l : List α, sumL f (l.map g) = sumL (fun a => f (g a)) l
  | [] => rfl
  | a :: l => congrArg (f (g a) + ·) (sumL_map f g l)

theorem sumL_zero {α : Type} : ∀ l : List α, sumL (fun _ => 0) l = 0
  | [] => rfl
  | _ :: l => (Nat.zero_add _).trans (sumL_zero l)

theorem cube_congr : (k : Nat) → {f g : Bits k → Nat} → (∀ s, f s = g s) → cube k f = cube k g
  | 0, _, _, h => h _
  | k+1, f, g, h => by
    show cube k _ + cube k _ = cube k _ + cube k _
    rw [cube_congr k (fun s => h (.cons false s)), cube_congr k (fun s => h (.cons true s))]

theorem cube_le : (k : Nat) → {f g : Bits k → Nat} → (∀ s, f s ≤ g s) → cube k f ≤ cube k g
  | 0, _, _, h => h _
  | k+1, _, _, h => Nat.add_le_add (cube_le k fun s => h (.cons false s)) (cube_le k fun s => h (.cons true s))

theorem cube_add : (k : Nat) → (f g : Bits k → Nat) →
    cube k (fun s => f s + g s) = cube k f + cube k g
  | 0, _, _ => rfl
  | k+1, f, g => by
    show cube k _ + cube k _ = (cube k _ + cube k _) + (cube k _ + cube k _)
    rw [cube_add k (fun s => f (.cons false s)) (fun s => g (.cons false s)),
      cube_add k (fun s => f (.cons true s)) (fun s => g (.cons true s))]
    exact Nat.add_add_add_comm _ _ _ _

theorem cube_mul (c : Nat) : (k : Nat) → (f : Bits k → Nat) →
    cube k (fun s => c * f s) = c * cube k f
  | 0, _ => rfl
  | k+1, f => by
    show cube k _ + cube k _ = c * (cube k _ + cube k _)
    rw [cube_mul c k (fun s => f (.cons false s)), cube_mul c k (fun s => f (.cons true s))]
    exact (Nat.mul_add _ _ _).symm

theorem cube_zero : (k : Nat) → cube k (fun _ => 0) = 0
  | 0 => rfl
  | k+1 => by show cube k _ + cube k _ = 0; rw [cube_zero k]

/-! ## Weighted averaging (Poonen sufficiency), all ground-set sizes -/
def wsum : List Nat → Nat
  | [] => 0
  | w :: ws => w + wsum ws
/-- Weight of mask a, weights starting at element index i. -/
def wt : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: ws, i, a => w * ind (a.testBit i) 1 + wt ws (i+1) a
def dot : List Nat → Nat → (Nat → Nat) → Nat
  | [], _, _ => 0
  | w :: ws, i, f => w * f i + dot ws (i+1) f

theorem mul_as (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show a * b * c + a * b = a * (b * c + b)
    rw [Nat.mul_add, ih]

theorem avg (f : Nat → Nat) (c : Nat) : ∀ (ws : List Nat) (i : Nat),
    (∃ j, j < ws.length ∧ c ≤ 2 * f (i+j)) ∨ 2 * dot ws i f + wsum ws ≤ wsum ws * c
  | [], _ => Or.inr (Nat.zero_le _)
  | w :: ws, i => by
    cases Nat.lt_or_ge (2 * f i) c with
    | inr h => exact Or.inl ⟨0, Nat.succ_pos _, h⟩
    | inl h =>
      cases avg f c ws (i+1) with
      | inl h' =>
        have ⟨j, hj, hc⟩ := h'
        refine Or.inl ⟨j+1, Nat.succ_lt_succ hj, ?_⟩
        have e : i + (j+1) = i + 1 + j := by rw [Nat.add_comm j 1, Nat.add_assoc]
        rw [e]; exact hc
      | inr h' =>
        refine Or.inr ?_
        show 2 * (w * f i + dot ws (i+1) f) + (w + wsum ws) ≤ (w + wsum ws) * c
        have h1 : 2 * (w * f i) + w ≤ w * c := by
          have h2 := Nat.mul_le_mul_left w h
          have e : w * (2 * f i).succ = 2 * (w * f i) + w := by
            rw [Nat.mul_succ, ← mul_as, Nat.mul_comm w 2, mul_as]
          rw [e] at h2; exact h2
        rw [Nat.mul_add, Nat.add_add_add_comm, Nat.mul_comm (w + wsum ws) c, Nat.mul_add,
          Nat.mul_comm c w, Nat.mul_comm c (wsum ws)]
        exact Nat.add_le_add h1 h'

def card (U : List Nat) (k : Nat) (F : Nat → Bits k → Bool) : Nat :=
  cube k fun b => sumL (fun a => ind (F a b) 1) U
def freq (U : List Nat) (k : Nat) (F : Nat → Bits k → Bool) (i : Nat) : Nat :=
  cube k fun b => sumL (fun a => ind (F a b) (ind (a.testBit i) 1)) U

theorem dot_freq (U : List Nat) (k : Nat) (F : Nat → Bits k → Bool) : ∀ (ws : List Nat) (i : Nat),
    dot ws i (freq U k F) = cube k fun b => sumL (fun a => ind (F a b) (wt ws i a)) U
  | [], i => by
    symm
    refine Eq.trans (cube_congr k (g := fun _ => 0) fun b => ?_) (cube_zero k)
    refine Eq.trans (sumL_congr (g := fun _ => 0) (fun a => ?_) U) (sumL_zero U)
    cases F a b <;> rfl
  | w :: ws, i => by
    show w * freq U k F i + dot ws (i+1) (freq U k F) = _
    rw [dot_freq U k F ws (i+1)]
    unfold freq
    rw [← cube_mul, ← cube_add]
    refine cube_congr k fun b => ?_
    rw [← sumL_mul, ← sumL_add]
    refine sumL_congr (fun a => ?_) U
    rw [← ind_mul, ← ind_add]; rfl

/-- The local weight inequality on one slice B. -/
def Heavy (ws : List Nat) (U : List Nat) (B : Nat → Bool) : Prop :=
  sumL (fun a => ind (B a) (wsum ws)) U ≤ sumL (fun a => ind (B a) (2 * wt ws 0 a)) U

/-- General weighted averaging: if every outside slice is heavy, some weighted element is abundant.
No closure hypothesis is needed for this step. -/
theorem weighted_averaging (ws U : List Nat) (k : Nat) (F : Nat → Bits k → Bool)
    (hW : 0 < wsum ws) (h : ∀ b, Heavy ws U (fun a => F a b)) :
    ∃ i, i < ws.length ∧ card U k F ≤ 2 * freq U k F i := by
  cases avg (freq U k F) (card U k F) ws 0 with
  | inl h' =>
    have ⟨j, hj, hc⟩ := h'
    rw [Nat.zero_add] at hc; exact ⟨j, hj, hc⟩
  | inr h' =>
    have h1 : wsum ws * card U k F ≤ 2 * dot ws 0 (freq U k F) := by
      rw [dot_freq, ← cube_mul]
      unfold card
      rw [← cube_mul]
      refine cube_le k fun b => ?_
      have hb := h b
      unfold Heavy at hb
      rw [← sumL_mul, ← sumL_mul]
      have e1 : ∀ a, wsum ws * ind (F a b) 1 = ind (F a b) (wsum ws) := fun a => by
        rw [← ind_mul, Nat.mul_one]
      have e2 : ∀ a, 2 * ind (F a b) (wt ws 0 a) = ind (F a b) (2 * wt ws 0 a) := fun a =>
        (ind_mul _ _ _).symm
      rw [sumL_congr e1, sumL_congr e2]; exact hb
    exact absurd (Nat.le_trans h' h1)
      (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hW))

/-- Union-closed family on [m] + [k], sets written as (mask, outside part). -/
def UC (k : Nat) (F : Nat → Bits k → Bool) : Prop :=
  ∀ a b a' b', F a b = true → F a' b' = true → F (a ||| a') (b.union b') = true
/-- Local family closed under union and under joining the generators A. -/
def Cl (A : List Nat) (B : Nat → Bool) : Prop :=
  (∀ a a', B a = true → B a' = true → B (a ||| a') = true) ∧
  ∀ g, g ∈ A → ∀ a, B a = true → B (a ||| g) = true
def LocalFC (ws U A : List Nat) : Prop := ∀ B, Cl A B → Heavy ws U B

/-- Poonen sufficiency: a local weight certificate forces an abundant element in every
union-closed extension, for every number k of extra points. -/
theorem poonen_sufficiency (ws U A : List Nat) (hW : 0 < wsum ws) (hL : LocalFC ws U A)
    (k : Nat) (F : Nat → Bits k → Bool) (hF : UC k F)
    (hA : ∀ g, g ∈ A → F g (Bits.empty k) = true) :
    ∃ i, i < ws.length ∧ card U k F ≤ 2 * freq U k F i :=
  weighted_averaging ws U k F hW fun b => hL _
    ⟨fun a a' h h' => by have := hF a b a' b h h'; rw [union_self] at this; exact this,
     fun g hg a h => by have := hF a b g _ h (hA g hg); rw [union_empty] at this; exact this⟩

/-! ## Verified branch-and-bound checker for LocalFC -/
