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

/-! ## Bitmask operations, defined without core `Nat.lor` / `Nat.testBit`
(those core definitions already depend on Classical.choice). Faithful for masks below 2^16. -/
def lorF : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f+1, a, b => match b with
    | 0 => a
    | b'+1 => match a with
      | 0 => b'+1
      | a'+1 => (match (a'+1) % 2, (b'+1) % 2 with
          | 0, 0 => 0
          | _, _ => 1) + 2 * lorF f ((a'+1)/2) ((b'+1)/2)
def lor (a b : Nat) : Nat := lorF 16 a b
def bit (i a : Nat) : Bool := Nat.beq (a / 2^i % 2) 1

/-! ## Weighted averaging (Poonen sufficiency), all ground-set sizes -/
def wsum : List Nat → Nat
  | [] => 0
  | w :: ws => w + wsum ws
/-- Weight of mask a, weights starting at element index i. -/
def wt : List Nat → Nat → Nat → Nat
  | [], _, _ => 0
  | w :: ws, i, a => w * ind (bit i a) 1 + wt ws (i+1) a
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
  cube k fun b => sumL (fun a => ind (F a b) (ind (bit i a) 1)) U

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
  ∀ a b a' b', F a b = true → F a' b' = true → F (lor a a') (b.union b') = true
/-- Local family closed under union and under joining the generators A. -/
def Cl (A : List Nat) (B : Nat → Bool) : Prop :=
  (∀ a a', B a = true → B a' = true → B (lor a a') = true) ∧
  ∀ g, g ∈ A → ∀ a, B a = true → B (lor a g) = true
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

/-- Zero-axiom replacement for `List.elem` on Nat. -/
def el (a : Nat) : List Nat → Bool
  | [] => false
  | b :: l => match Nat.beq a b with
    | true => true
    | false => el a l

theorem el_mem {a : Nat} : ∀ {l : List Nat}, el a l = true → a ∈ l
  | [], h => nomatch h
  | b :: l, h => by
    unfold el at h
    cases e : Nat.beq a b with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact List.Mem.head _
    | false => rw [e] at h; exact List.Mem.tail _ (el_mem h)

inductive Ct
  | l : Ct
  | x : Nat → Nat → Ct → Ct
  | b : Nat → Ct → Ct → Ct

/-- Cost rows (mask, positive part, negative part). -/
abbrev Rows := List (Nat × Nat × Nat)

def nt : Bool → Bool
  | true => false
  | false => true
def leaf (r : Rows) (I O : List Nat) : Bool :=
  Nat.ble (sumL (fun t => ind (nt (el t.1 O)) t.2.2) r) (sumL (fun t => ind (el t.1 I) t.2.1) r)

/-- Insert all s ||| j. -/
def ins (s : Nat) : List Nat → List Nat → List Nat
  | [], I => I
  | j :: js, I => match el (lor s j) I with
    | true => ins s js I
    | false => ins s js ((lor s j) :: I)

def run (Sp : List Nat) (r1 r2 : Rows) : Ct → List Nat → List Nat → Bool
  | .l, I, O => or (leaf r1 I O) (leaf r2 I O)
  | .x s j r, I, O => and (el (lor s j) O) (and (or (el j Sp) (el j I)) (run Sp r1 r2 r I (s :: O)))
  | .b s y n, I, O => and (run Sp r1 r2 y (ins s Sp (s :: ins s I I)) O) (run Sp r1 r2 n I (s :: O))

theorem and_t {a b : Bool} (h : and a b = true) : a = true ∧ b = true := by
  cases a
  · exact nomatch h
  · exact ⟨rfl, h⟩
theorem or_t {a b : Bool} (h : or a b = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

def Good (B : Nat → Bool) (r : Rows) : Prop :=
  sumL (fun t => ind (B t.1) t.2.2) r ≤ sumL (fun t => ind (B t.1) t.2.1) r

theorem leaf_sound (B : Nat → Bool) (r : Rows) (I O : List Nat)
    (hI : ∀ a, a ∈ I → B a = true) (hO : ∀ a, a ∈ O → B a = false)
    (h : leaf r I O = true) : Good B r := by
  refine Nat.le_trans (sumL_le (fun t => ?_) r) (Nat.le_trans (Nat.le_of_ble_eq_true h) (sumL_le (fun t => ?_) r))
  · cases e : el t.1 O with
    | true => rw [hO _ (el_mem e)]; exact Nat.zero_le _
    | false =>
      show ind (B t.1) t.2.2 ≤ t.2.2
      cases B t.1
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · cases e : el t.1 I with
    | true => rw [hI _ (el_mem e)]; exact Nat.le_refl _
    | false => exact Nat.zero_le _

theorem ins_sound (B : Nat → Bool) (s : Nat) : ∀ (J I : List Nat),
    (∀ j, j ∈ J → B (lor s j) = true) → (∀ a, a ∈ I → B a = true) →
    ∀ a, a ∈ ins s J I → B a = true
  | [], _, _, hI => hI
  | j :: js, I, hJ, hI => by
    have hJ' : ∀ j, j ∈ js → B (lor s j) = true := fun j h => hJ j (List.Mem.tail _ h)
    show ∀ a, a ∈ (match el (lor s j) I with
      | true => ins s js I
      | false => ins s js ((lor s j) :: I)) → B a = true
    cases el (lor s j) I with
    | true => exact ins_sound B s js I hJ' hI
    | false =>
      refine ins_sound B s js _ hJ' (fun a h => ?_)
      cases h with
      | head => exact hJ j (List.Mem.head _)
      | tail _ h => exact hI a h

theorem run_sound (B : Nat → Bool) (Sp : List Nat) (r1 r2 : Rows)
    (hU : ∀ a a', B a = true → B a' = true → B (lor a a') = true)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (lor a j) = true) :
    ∀ (c : Ct) (I O : List Nat), (∀ a, a ∈ I → B a = true) → (∀ a, a ∈ O → B a = false) →
      run Sp r1 r2 c I O = true → Good B r1 ∨ Good B r2
  | .l, I, O, hI, hO, h => by
    cases or_t h with
    | inl h => exact Or.inl (leaf_sound B r1 I O hI hO h)
    | inr h => exact Or.inr (leaf_sound B r2 I O hI hO h)
  | .x s j r, I, O, hI, hO, h => by
    have ⟨h1, h2⟩ := and_t h
    have ⟨h3, h4⟩ := and_t h2
    refine run_sound B Sp r1 r2 hU hS r I (s :: O) hI (fun a ha => ?_) h4
    cases ha with
    | tail _ ha => exact hO a ha
    | head =>
      cases e : B s with
      | false => rfl
      | true =>
        have hf := hO _ (el_mem h1)
        have ht : B (lor s j) = true := by
          cases or_t h3 with
          | inl h => exact hS j (el_mem h) s e
          | inr h => exact hU s j e (hI j (el_mem h))
        rw [hf] at ht; exact ht.symm
  | .b s y n, I, O, hI, hO, h => by
    have ⟨h1, h2⟩ := and_t h
    cases e : B s with
    | true =>
      exact run_sound B Sp r1 r2 hU hS y _ O
        (ins_sound B s Sp _ (fun j hj => hS j hj s e)
          (fun a ha => by
            cases ha with
            | head => exact e
            | tail _ ha => exact ins_sound B s I I (fun j hj => hU s j e (hI j hj)) hI a ha)) hO h1
    | false =>
      refine run_sound B Sp r1 r2 hU hS n I (s :: O) hI (fun a ha => ?_) h2
      cases ha with
      | head => exact e
      | tail _ ha => exact hO a ha

/-! Flow-reduced costs: (s, j, x) moves cost x from lor s j to s. -/
def pt (a t x : Nat) : Nat := ind (Nat.beq a t) x
def outF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a f.1 f.2.2) fl
def inF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a (lor f.1 f.2.1) f.2.2) fl

theorem pt_sum (B : Nat → Bool) (t x : Nat) : ∀ U : List Nat,
    sumL (fun a => ind (B a) (pt a t x)) U = ind (B t) (sumL (fun a => pt a t x) U)
  | [] => by cases h : B t <;> rfl
  | a :: U => by
    show ind (B a) (pt a t x) + sumL (fun a => ind (B a) (pt a t x)) U = ind (B t) (pt a t x + sumL (fun a => pt a t x) U)
    rw [pt_sum B t x U, ind_add]
    refine congrArg (· + _) ?_
    unfold pt
    cases e : Nat.beq a t with
    | true => rw [Nat.eq_of_beq_eq_true e]
    | false => show ind (B a) 0 = ind (B t) 0; cases B a <;> cases B t <;> rfl

def flOk (Sp U : List Nat) : Rows → Bool
  | [] => true
  | f :: fl => and (and (el f.2.1 Sp) (Nat.ble (sumL (fun a => pt a f.1 f.2.2) U)
      (sumL (fun a => pt a (lor f.1 f.2.1) f.2.2) U))) (flOk Sp U fl)

theorem flow_le (B : Nat → Bool) (Sp U : List Nat)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (lor a j) = true) : ∀ fl, flOk Sp U fl = true →
    sumL (fun a => ind (B a) (outF fl a)) U ≤ sumL (fun a => ind (B a) (inF fl a)) U
  | [], _ => Nat.le_refl _
  | f :: fl, h => by
    have ⟨h1, h2⟩ := and_t h
    have ⟨h3, h4⟩ := and_t h1
    have e1 : ∀ a, ind (B a) (outF (f :: fl) a) = ind (B a) (pt a f.1 f.2.2) + ind (B a) (outF fl a) :=
      fun a => ind_add _ _ _
    have e2 : ∀ a, ind (B a) (inF (f :: fl) a) = ind (B a) (pt a (lor f.1 f.2.1) f.2.2) + ind (B a) (inF fl a) :=
      fun a => ind_add _ _ _
    rw [sumL_congr e1, sumL_congr e2, sumL_add, sumL_add, pt_sum, pt_sum]
    refine Nat.add_le_add ?_ (flow_le B Sp U hS fl h2)
    cases e : B f.1 with
    | false => exact Nat.zero_le _
    | true => rw [hS _ (el_mem h3) _ e]; exact Nat.le_of_ble_eq_true h4

def rowOk (ws : List Nat) (W : Nat) (fl : Rows) : Rows → Bool
  | [] => true
  | r :: rs => and (Nat.beq (2 * wt ws 0 r.1 + outF fl r.1 + r.2.2) (W + inF fl r.1 + r.2.1)) (rowOk ws W fl rs)

theorem row_sum (B : Nat → Bool) (ws : List Nat) (W : Nat) (fl : Rows) : ∀ r, rowOk ws W fl r = true →
    sumL (fun t : Nat × Nat × Nat => ind (B t.1) (2 * wt ws 0 t.1 + outF fl t.1 + t.2.2)) r =
    sumL (fun t : Nat × Nat × Nat => ind (B t.1) (W + inF fl t.1 + t.2.1)) r
  | [], _ => rfl
  | t :: r, h => by
    have ⟨h1, h2⟩ := and_t h
    show ind _ _ + _ = ind _ _ + _
    rw [row_sum B ws W fl r h2, Nat.eq_of_beq_eq_true h1]

theorem le_cancel {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.le_of_succ_le_succ h)

theorem good_heavy (B : Nat → Bool) (ws : List Nat) (fl r Sp : _) (hr : rowOk ws (wsum ws) fl r = true)
    (hf : flOk Sp (r.map (·.1)) fl = true)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (lor a j) = true) (hg : Good B r) :
    Heavy ws (r.map (·.1)) B := by
  have h1 := row_sum B ws (wsum ws) fl r hr
  have h2 := flow_le B Sp _ hS fl hf
  unfold Heavy
  rw [sumL_map, sumL_map] at *
  rw [sumL_congr (fun t : Nat × Nat × Nat => (ind_add (B t.1) (2 * wt ws 0 t.1 + outF fl t.1) t.2.2).trans
      (congrArg (· + _) (ind_add _ _ _))), sumL_add, sumL_add,
    sumL_congr (fun t : Nat × Nat × Nat => (ind_add (B t.1) (wsum ws + inF fl t.1) t.2.1).trans
      (congrArg (· + _) (ind_add _ _ _))), sumL_add, sumL_add] at h1
  unfold Good at hg
  refine le_cancel (c := sumL (fun t : Nat × Nat × Nat => ind (B t.1) (inF fl t.1)) r) ?_
  refine le_cancel (c := sumL (fun t : Nat × Nat × Nat => ind (B t.1) t.2.1) r) ?_
  rw [← h1]
  exact Nat.add_le_add (Nat.add_le_add_left h2 _) hg

def upTo : Nat → List Nat
  | 0 => []
  | n+1 => n :: upTo n
def eqL : List Nat → List Nat → Bool
  | [], r => match r with
    | [] => true
    | _ :: _ => false
  | a :: l, r => match r with
    | [] => false
    | b :: r => and (Nat.beq a b) (eqL l r)
theorem eqL_eq : ∀ {l r : List Nat}, eqL l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: l, b :: r, h => by
    have ⟨h1, h2⟩ := and_t h
    rw [Nat.eq_of_beq_eq_true h1, eqL_eq h2]

/-- All masks on m points. -/
def full (m : Nat) : List Nat := upTo (2^m)

/-- Every listed joiner is a generator or a join lor p g of earlier joiners. -/
def spOk (A : List Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | t :: q => and (or (el t.1 A) (and (Nat.beq t.1 (lor t.2.1 t.2.2))
      (and (el t.2.2 A) (or (el t.2.1 A) (el t.2.1 (q.map (·.1))))))) (spOk A q)

theorem sp_sound (A : List Nat) (P : Nat → Prop) (hA : ∀ g, g ∈ A → P g)
    (hP : ∀ a b, P a → P b → P (lor a b)) : ∀ q, spOk A q = true → ∀ j, j ∈ q.map (·.1) → P j
  | [], _, _, h => nomatch h
  | t :: q, h, j, hj => by
    have ⟨h1, h2⟩ := and_t h
    have ih := sp_sound A P hA hP q h2
    cases hj with
    | tail _ hj => exact ih j hj
    | head =>
      cases or_t h1 with
      | inl h => exact hA _ (el_mem h)
      | inr h =>
        have ⟨h3, h4⟩ := and_t h
        have ⟨h5, h6⟩ := and_t h4
        show P t.1
        rw [Nat.eq_of_beq_eq_true h3]
        refine hP _ _ ?_ (hA _ (el_mem h5))
        cases or_t h6 with
        | inl h => exact hA _ (el_mem h)
        | inr h => exact ih _ (el_mem h)

def certOk (m : Nat) (ws A : List Nat) (sp fl r1 r2 : Rows) (c : Ct) : Bool :=
  and (Nat.ble 1 (wsum ws)) (and (spOk A sp) (and (eqL (r1.map (·.1)) (full m)) (and (eqL (r2.map (·.1)) (full m))
    (and (rowOk ws (wsum ws) fl r1) (and (rowOk ws (wsum ws) [] r2) (and (flOk (sp.map (·.1)) (r1.map (·.1)) fl)
      (run (sp.map (·.1)) r1 r2 c [] [])))))))

/-- FC property: in every union-closed family on [m] + [k] (all k) containing the sets in A,
one of the first `n` elements lies in at least half of the members. -/
def FC (m n : Nat) (A : List Nat) : Prop :=
  ∀ (k : Nat) (F : Nat → Bits k → Bool), UC k F → (∀ g, g ∈ A → F g (Bits.empty k) = true) →
    ∃ i, i < n ∧ card (full m) k F ≤ 2 * freq (full m) k F i

theorem cert_sound (m : Nat) (ws A : List Nat) (sp fl r1 r2 : Rows) (c : Ct)
    (h : certOk m ws A sp fl r1 r2 c = true) : FC m ws.length A := by
  intro k F hF hA
  have ⟨hW, h⟩ := and_t h
  have ⟨hs, h⟩ := and_t h
  have ⟨e1, h⟩ := and_t h
  have ⟨e2, h⟩ := and_t h
  have ⟨o1, h⟩ := and_t h
  have ⟨o2, h⟩ := and_t h
  have ⟨hf, hr⟩ := and_t h
  refine poonen_sufficiency ws (full m) (sp.map (·.1)) (Nat.le_of_ble_eq_true hW) ?_ k F hF ?_
  · intro B ⟨hU, hS⟩
    cases run_sound B _ r1 r2 hU hS c [] [] (fun _ h => nomatch h) (fun _ h => nomatch h) hr with
    | inl g => rw [← eqL_eq e1]; exact good_heavy B ws fl r1 _ o1 hf hS g
    | inr g => rw [← eqL_eq e2]; exact good_heavy B ws [] r2 _ o2 rfl hS g
  · exact sp_sound A (fun g => F g (Bits.empty k) = true) hA
      (fun a b ha hb => by have := hF a _ b _ ha hb; rw [union_self] at this; exact this) sp hs

/-! ## Upper layers: the all-n upper bound for min |S| >= k, empty set absent -/
def Bits.size : {n : Nat} → Bits n → Nat
  | _, .nil => 0
  | _, .cons true s => Nat.succ (Bits.size s)
  | _, .cons false s => Bits.size s
def layer (k : Nat) {n : Nat} (s : Bits n) : Bool := Nat.ble k s.size
/-- L n k = sum over j >= k of binomial(n, j), by Pascal recursion. -/
def L : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => L n 0 + L n 0
  | n+1, k+1 => L n (k+1) + L n k
def C2 : Nat → Nat
  | 0 => 0
  | n+1 => C2 n + n

theorem size_union : {n : Nat} → (s t : Bits n) → s.size ≤ (s.union t).size
  | _, .nil, _ => Nat.zero_le _
  | _, .cons true s, t => Nat.succ_le_succ (size_union s t.tl)
  | _, .cons false s, t => by
    have ih := size_union s t.tl
    show s.size ≤ (Bits.cons (t.hd) (s.union t.tl)).size
    cases t.hd with
    | true => exact Nat.le_succ_of_le ih
    | false => exact ih

theorem layer_uc (n k : Nat) (s t : Bits n) (h : layer k s = true) : layer k (s.union t) = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) (size_union s t))

theorem layer_card : (n k : Nat) → cube n (fun s => ind (layer k s) 1) = L n k
  | 0, 0 => rfl
  | 0, _+1 => rfl
  | n+1, 0 => by
    show cube n (fun s => ind (layer 0 s) 1) + cube n (fun s => ind (layer 0 s) 1) = L n 0 + L n 0
    rw [layer_card n 0]
  | n+1, k+1 => by
    show cube n (fun s => ind (layer (k+1) s) 1) + cube n (fun s => ind (layer k s) 1) = L n (k+1) + L n k
    rw [layer_card n (k+1), layer_card n k]

theorem layer_freq0 : (n i : Nat) → i ≤ n →
    cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0
  | n, 0, _ => by
    show cube n (fun _ => 0) + cube n (fun s => ind (layer 0 s) 1) = L n 0
    rw [cube_zero, Nat.zero_add, layer_card]
  | 0, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, i+1, h => by
    show cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0 + L n 0
    rw [layer_freq0 n i (Nat.le_of_succ_le_succ h)]

theorem layer_freq : (n k i : Nat) → i ≤ n →
    cube (n+1) (fun s => ind (layer (k+1) s) (ind (s.mem i) 1)) = L n k
  | n, k, 0, _ => by
    have e : ∀ s : Bits n, ind (layer (k+1) s) 0 = 0 := fun s => by cases layer (k+1) s <;> rfl
    show cube n (fun s => ind (layer (k+1) s) 0) + cube n (fun s => ind (layer k s) 1) = L n k
    rw [cube_congr n e, cube_zero, Nat.zero_add, layer_card]
  | 0, _, _+1, h => absurd h (Nat.not_succ_le_zero _)
  | n+1, 0, i+1, h => by
    show cube (n+1) (fun s => ind (layer 1 s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer 0 s) (ind (s.mem i) 1)) = L n 0 + L n 0
    rw [layer_freq n 0 i (Nat.le_of_succ_le_succ h), layer_freq0 n i (Nat.le_of_succ_le_succ h)]
  | n+1, k+1, i+1, h => by
    show cube (n+1) (fun s => ind (layer (k+2) s) (ind (s.mem i) 1)) + cube (n+1) (fun s => ind (layer (k+1) s) (ind (s.mem i) 1)) = L n (k+1) + L n k
    rw [layer_freq n (k+1) i (Nat.le_of_succ_le_succ h), layer_freq n k i (Nat.le_of_succ_le_succ h)]

theorem L0 : ∀ n, L n 0 = 2^n
  | 0 => rfl
  | n+1 => by show L n 0 + L n 0 = 2^n * 2; rw [L0 n, Nat.mul_two]
theorem L1 : ∀ n, L n 1 + 1 = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 1 + L n 0 + 1 = 2^n * 2
    rw [Nat.add_right_comm, L1 n, L0 n, Nat.mul_two]
theorem L2 : ∀ n, L n 2 + (n + 1) = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 2 + L n 1 + (n + 1 + 1) = 2^n * 2
    rw [Nat.add_add_add_comm, L2 n, L1 n, Nat.mul_two]
theorem L3 : ∀ n, L n 3 + (C2 n + n + 1) = 2^n
  | 0 => rfl
  | n+1 => by
    show L n 3 + L n 2 + (C2 n + n + (n + 1) + 1) = 2^n * 2
    have e : C2 n + n + (n + 1) + 1 = (C2 n + n + 1) + (n + 1) := Nat.add_right_comm _ _ _
    rw [e, Nat.add_add_add_comm, L3 n, L2 n, Nat.mul_two]

/-- All-n form of 11/16, 13/21, 19/33, 40/73: the family {S : 3 <= |S|} on n+1 points is
union-closed with 2^(n+1) - 1 - (n+1) - C(n+1,2) members, and every element has frequency 2^n - 1 - n. -/
theorem triple_layer_all_n (n : Nat) :
    (∀ s t : Bits (n+1), layer 3 s = true → layer 3 t = true → layer 3 (s.union t) = true) ∧
    cube (n+1) (fun s => ind (layer 3 s) 1) + (C2 (n+1) + (n+1) + 1) = 2^(n+1) ∧
    ∀ i, i ≤ n → cube (n+1) (fun s => ind (layer 3 s) (ind (s.mem i) 1)) + (n+1) = 2^n :=
  ⟨fun s t h _ => layer_uc _ 3 s t h, by rw [layer_card]; exact L3 (n+1),
   fun i hi => by rw [layer_freq n 2 i hi]; exact L2 n⟩

theorem triple_layer_values :
    (L 4 2, L 5 3) = (11, 16) ∧ (L 5 2, L 6 3) = (2*13, 2*21) ∧
    (L 6 2, L 7 3) = (3*19, 3*33) ∧ (L 7 2, L 8 3) = (3*40, 3*73) := ⟨rfl, rfl, rfl, rfl⟩

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => and (p a) (allB p l)
def beqB : Bool → Bool → Bool
  | true, b => b
  | false, b => nt b
/-- The custom operations agree with bitwise union on all masks for 5 points. -/
theorem lor_spec5 : allB (fun a => allB (fun b => allB (fun i =>
    beqB (bit i (lor a b)) (or (bit i a) (bit i b))) (upTo 5)) (upTo 32)) (upTo 32) = true := by decide +kernel

/-! ## Half-tight witnesses on 8 points (min nonempty size >= 2) -/
def pop (a : Nat) : Nat := sumL (fun i => ind (bit i a) 1) (upTo 8)
def tightOk (l : List Nat) : Bool :=
  and (allB (fun a => allB (fun b => el (lor a b) l) l) l)
    (and (allB (fun i => Nat.beq (2 * sumL (fun a => ind (bit i a) 1) l) l.length) (upTo 8))
      (allB (fun a => or (Nat.beq a 0) (Nat.ble 2 (pop a))) l))

/-! ## Kernel-checked FC certificates (weights, flow, branch tree) -/

theorem fc_134_125_126 : FC 6 6 [13, 19, 35] :=
  cert_sound 6 [65, 55, 24, 24, 40, 40] [13, 19, 35]
    [(63, 31, 35), (51, 19, 35), (47, 13, 35), (31, 13, 19), (35, 0, 0), (19, 0, 0), (13, 0, 0)]
    [(4, 19, 6), (5, 31, 6), (5, 35, 36), (5, 47, 6), (5, 51, 22), (6, 35, 84), (6, 51, 6), (8, 19, 12), (8, 31, 12), (8, 35, 12), (8, 47, 8), (8, 51, 80), (8, 63, 76), (9, 35, 70), (10, 13, 46), (10, 19, 6), (10, 35, 38), (12, 47, 82), (12, 63, 70), (13, 47, 22), (14, 13, 42), (16, 19, 34), (16, 13, 40), (16, 31, 6), (16, 51, 88), (17, 19, 38), (18, 31, 58), (20, 19, 114), (20, 51, 6), (22, 31, 4), (22, 51, 6), (24, 19, 102), (24, 13, 18), (26, 31, 10), (28, 31, 72), (32, 35, 54), (32, 13, 50), (32, 51, 34), (32, 63, 30), (33, 13, 8), (33, 51, 30), (34, 35, 18), (34, 47, 40), (36, 51, 120), (38, 51, 10), (40, 51, 120), (42, 47, 10), (44, 63, 72), (48, 13, 88), (52, 51, 30), (52, 13, 10), (56, 13, 40)]
    [(63, 0, 0), (62, 118, 0), (61, 0, 0), (60, 8, 0), (59, 0, 0), (58, 70, 0), (57, 90, 0), (56, 0, 0), (55, 0, 0), (54, 70, 0), (53, 90, 0), (52, 0, 0), (51, 0, 0), (50, 22, 0), (49, 42, 0), (48, 0, 0), (47, 0, 0), (46, 38, 0), (45, 0, 0), (44, 0, 0), (43, 0, 0), (42, 0, 0), (41, 10, 0), (40, 0, 0), (39, 0, 0), (38, 0, 0), (37, 10, 0), (36, 0, 0), (35, 0, 0), (34, 0, 0), (33, 0, 0), (32, 0, 0), (31, 0, 0), (30, 38, 0), (29, 0, 0), (28, 0, 0), (27, 0, 0), (26, 0, 0), (25, 10, 0), (24, 0, 0), (23, 0, 0), (22, 0, 0), (21, 10, 0), (20, 0, 0), (19, 0, 0), (18, 0, 0), (17, 0, 0), (16, 0, 0), (15, 0, 0), (14, 0, 0), (13, 0, 0), (12, 0, 0), (11, 40, 0), (10, 0, 0), (9, 0, 0), (8, 0, 0), (7, 40, 0), (6, 0, 0), (5, 0, 0), (4, 0, 194), (3, 0, 8), (2, 0, 138), (1, 0, 118), (0, 0, 248)]
    [(63, 248, 0), (62, 118, 0), (61, 138, 0), (60, 8, 0), (59, 200, 0), (58, 70, 0), (57, 90, 0), (56, 0, 40), (55, 200, 0), (54, 70, 0), (53, 90, 0), (52, 0, 40), (51, 152, 0), (50, 22, 0), (49, 42, 0), (48, 0, 88), (47, 168, 0), (46, 38, 0), (45, 58, 0), (44, 0, 72), (43, 120, 0), (42, 0, 10), (41, 10, 0), (40, 0, 120), (39, 120, 0), (38, 0, 10), (37, 10, 0), (36, 0, 120), (35, 72, 0), (34, 0, 58), (33, 0, 38), (32, 0, 168), (31, 168, 0), (30, 38, 0), (29, 58, 0), (28, 0, 72), (27, 120, 0), (26, 0, 10), (25, 10, 0), (24, 0, 120), (23, 120, 0), (22, 0, 10), (21, 10, 0), (20, 0, 120), (19, 72, 0), (18, 0, 58), (17, 0, 38), (16, 0, 168), (15, 88, 0), (14, 0, 42), (13, 0, 22), (12, 0, 152), (11, 40, 0), (10, 0, 90), (9, 0, 70), (8, 0, 200), (7, 40, 0), (6, 0, 90), (5, 0, 70), (4, 0, 200), (3, 0, 8), (2, 0, 138), (1, 0, 118), (0, 0, 248)]
    ((Ct.b 0 (Ct.b 1 (Ct.b 2 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 16 (Ct.b 32 Ct.l Ct.l) (Ct.b 20 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 33 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l Ct.l)))))))))) (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l Ct.l))))))))) (Ct.b 52 (Ct.b 17 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 (Ct.b 40 Ct.l (Ct.b 33 Ct.l Ct.l))) (Ct.b 24 (Ct.x 40 24 (Ct.b 33 Ct.l Ct.l)) (Ct.b 36 (Ct.b 17 Ct.l Ct.l) (Ct.b 17 Ct.l Ct.l))))))))) (Ct.b 24 (Ct.b 32 (Ct.b 16 (Ct.b 9 Ct.l Ct.l) (Ct.b 10 Ct.l Ct.l)) (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 44 Ct.l (Ct.b 36 Ct.l (Ct.b 34 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 48 Ct.l (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 28 Ct.l (Ct.b 20 Ct.l (Ct.b 18 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l))))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 20 Ct.l Ct.l))))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 17 Ct.l Ct.l))))) (Ct.b 48 (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 32 Ct.l Ct.l) (Ct.b 20 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 56 (Ct.b 16 Ct.l Ct.l) (Ct.b 52 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 17 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 (Ct.b 44 Ct.l (Ct.b 33 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 34 (Ct.b 12 Ct.l Ct.l) (Ct.b 38 Ct.l (Ct.b 12 Ct.l Ct.l))))))))) (Ct.b 32 (Ct.x 20 32 (Ct.b 28 Ct.l (Ct.b 17 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 18 (Ct.b 12 Ct.l Ct.l) (Ct.b 22 Ct.l (Ct.b 12 Ct.l Ct.l)))))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 20 (Ct.x 36 20 (Ct.b 34 Ct.l Ct.l)) (Ct.b 36 (Ct.b 18 Ct.l Ct.l) Ct.l)))))))))))))) (Ct.b 8 (Ct.b 20 (Ct.b 48 Ct.l (Ct.b 36 Ct.l (Ct.b 32 (Ct.x 16 32 Ct.l) (Ct.b 44 Ct.l (Ct.b 40 Ct.l (Ct.b 34 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 36 (Ct.b 48 Ct.l (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 28 Ct.l (Ct.b 24 Ct.l (Ct.b 18 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 24 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 17 Ct.l Ct.l))))) (Ct.b 48 (Ct.b 52 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 32 Ct.l Ct.l) (Ct.b 24 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 52 (Ct.b 16 Ct.l Ct.l) (Ct.b 56 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 17 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 (Ct.b 44 Ct.l (Ct.b 33 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 34 (Ct.b 12 Ct.l Ct.l) (Ct.b 42 Ct.l (Ct.b 12 Ct.l Ct.l))))))))) (Ct.b 32 (Ct.x 24 32 (Ct.b 28 Ct.l (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 18 (Ct.b 12 Ct.l Ct.l) (Ct.b 26 Ct.l (Ct.b 12 Ct.l Ct.l)))))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 24 (Ct.x 40 24 (Ct.b 34 Ct.l Ct.l)) (Ct.b 40 (Ct.b 18 Ct.l Ct.l) Ct.l))))))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 48 Ct.l (Ct.b 24 Ct.l (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 5 Ct.l Ct.l) (Ct.b 6 Ct.l Ct.l)))))))) (Ct.b 36 (Ct.b 24 Ct.l (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 10 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 56 Ct.l (Ct.b 24 (Ct.x 48 24 (Ct.b 5 Ct.l Ct.l)) (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 44 Ct.l (Ct.b 52 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 40 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 (Ct.b 9 Ct.l Ct.l) (Ct.b 10 Ct.l Ct.l))))))) (Ct.b 40 (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 44 Ct.l (Ct.b 56 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l))))))))))) (Ct.b 36 (Ct.b 16 (Ct.b 40 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 56 Ct.l (Ct.b 40 (Ct.x 48 40 (Ct.b 5 Ct.l Ct.l)) (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 52 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))))) (Ct.b 40 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 52 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 56 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l))))))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 52 Ct.l (Ct.b 48 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 Ct.l) Ct.l)))))))) (Ct.b 10 (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 48 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 Ct.l) Ct.l))))))) (Ct.b 5 (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 52 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) (Ct.b 56 (Ct.b 12 Ct.l Ct.l) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 32 Ct.l Ct.l) (Ct.b 17 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l)))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 33 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 34 Ct.l Ct.l) Ct.l)))))))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 17 Ct.l (Ct.b 12 (Ct.b 18 Ct.l Ct.l) Ct.l))) (Ct.b 28 Ct.l (Ct.b 17 Ct.l Ct.l))))))))))))))))))))) (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 6 (Ct.b 10 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 33 Ct.l (Ct.b 36 (Ct.b 6 Ct.l Ct.l) (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l Ct.l)))))) (Ct.b 32 (Ct.b 17 Ct.l (Ct.b 20 (Ct.b 6 Ct.l Ct.l) (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l Ct.l))))) (Ct.b 52 (Ct.b 6 Ct.l Ct.l) (Ct.b 56 (Ct.b 6 Ct.l Ct.l) (Ct.b 20 (Ct.x 36 20 (Ct.b 34 Ct.l Ct.l)) (Ct.b 24 (Ct.x 40 24 Ct.l) Ct.l))))))) (Ct.b 24 (Ct.b 32 (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 6 Ct.l Ct.l) (Ct.b 48 Ct.l (Ct.b 33 Ct.l (Ct.b 52 Ct.l (Ct.b 36 Ct.l (Ct.b 9 Ct.l Ct.l))))))) (Ct.b 40 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 17 Ct.l (Ct.b 52 Ct.l (Ct.b 20 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) Ct.l)))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 56 (Ct.b 6 Ct.l Ct.l) (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 6 (Ct.x 12 6 Ct.l) (Ct.b 18 Ct.l Ct.l))) (Ct.b 6 Ct.l Ct.l)) (Ct.b 32 (Ct.b 6 Ct.l Ct.l) Ct.l))))) (Ct.b 56 (Ct.b 6 Ct.l (Ct.b 14 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l (Ct.b 14 Ct.l Ct.l))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) Ct.l))))))))))))) (Ct.b 8 (Ct.b 20 (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 36 (Ct.b 6 Ct.l Ct.l) (Ct.b 48 Ct.l (Ct.b 33 Ct.l (Ct.b 52 Ct.l (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 36 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 17 Ct.l (Ct.b 52 Ct.l (Ct.b 24 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) Ct.l)))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 52 (Ct.b 10 Ct.l Ct.l) (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 10 (Ct.x 12 10 Ct.l) (Ct.b 18 Ct.l Ct.l))) (Ct.b 10 Ct.l Ct.l)) (Ct.b 32 (Ct.b 10 Ct.l Ct.l) Ct.l))))) (Ct.b 52 (Ct.b 10 Ct.l (Ct.b 14 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l (Ct.b 14 Ct.l Ct.l))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l Ct.l))) (Ct.b 56 Ct.l (Ct.b 24 (Ct.x 40 24 Ct.l) Ct.l)))))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 6 (Ct.b 9 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 24 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 36 (Ct.b 10 Ct.l (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 24 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 6 Ct.l (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))))) (Ct.b 36 (Ct.b 16 (Ct.b 40 Ct.l (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 9 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 52 (Ct.b 14 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 56 (Ct.b 14 Ct.l Ct.l) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.b 14 Ct.l (Ct.b 32 (Ct.b 18 (Ct.b 12 Ct.l Ct.l) Ct.l) Ct.l)) (Ct.b 14 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l Ct.l) Ct.l))))))))))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 10 (Ct.b 18 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 18 (Ct.b 14 Ct.l Ct.l) (Ct.b 34 Ct.l (Ct.b 16 (Ct.b 14 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 Ct.l Ct.l)))))) (Ct.b 32 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 40 Ct.l Ct.l))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l)) (Ct.b 33 Ct.l (Ct.b 34 Ct.l (Ct.b 52 Ct.l (Ct.b 44 Ct.l (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l))))))))) (Ct.b 32 (Ct.b 20 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 24 Ct.l Ct.l))) (Ct.b 24 (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l)) (Ct.b 17 Ct.l (Ct.b 18 Ct.l (Ct.b 52 Ct.l (Ct.b 28 Ct.l (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l)))))))) (Ct.b 6 (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 (Ct.b 34 Ct.l Ct.l)) (Ct.b 24 (Ct.x 40 24 Ct.l) (Ct.b 10 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) (Ct.b 24 Ct.l Ct.l)))) (Ct.b 52 (Ct.b 20 Ct.l Ct.l) (Ct.b 56 (Ct.b 14 Ct.l Ct.l) (Ct.b 20 (Ct.x 36 20 (Ct.b 14 Ct.l Ct.l)) (Ct.b 24 (Ct.x 40 24 Ct.l) Ct.l))))))))) (Ct.b 10 (Ct.b 48 (Ct.b 24 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) (Ct.b 20 Ct.l Ct.l)))))) (Ct.b 24 (Ct.b 32 (Ct.b 6 (Ct.b 16 Ct.l Ct.l) (Ct.b 18 Ct.l (Ct.b 14 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 40 (Ct.b 6 Ct.l Ct.l) (Ct.b 48 (Ct.b 6 Ct.l Ct.l) (Ct.b 33 Ct.l (Ct.b 42 Ct.l (Ct.b 36 (Ct.b 6 Ct.l Ct.l) (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 18 Ct.l (Ct.b 32 Ct.l Ct.l))) (Ct.b 48 (Ct.b 6 Ct.l Ct.l) (Ct.b 17 Ct.l (Ct.b 26 Ct.l (Ct.b 20 (Ct.b 6 Ct.l Ct.l) (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l))))))) (Ct.b 9 (Ct.b 48 (Ct.b 6 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 6 Ct.l Ct.l)) (Ct.b 6 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 6 (Ct.b 56 Ct.l (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 56 (Ct.b 16 Ct.l Ct.l) (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 18 (Ct.b 12 Ct.l Ct.l) (Ct.b 34 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 Ct.l Ct.l)))))) (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 14 Ct.l (Ct.b 20 (Ct.b 18 Ct.l Ct.l) Ct.l))))))) (Ct.b 56 (Ct.b 6 Ct.l (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 6 (Ct.b 52 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 (Ct.b 44 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.b 28 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 17 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l (Ct.b 34 Ct.l Ct.l))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 52 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) (Ct.b 14 Ct.l Ct.l))))))))))))))) (Ct.b 8 (Ct.b 6 (Ct.b 48 (Ct.b 20 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) (Ct.b 20 Ct.l Ct.l)))))) (Ct.b 20 (Ct.b 32 (Ct.b 18 Ct.l (Ct.b 38 Ct.l (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 14 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 36 (Ct.b 10 Ct.l Ct.l) (Ct.b 48 (Ct.b 5 Ct.l Ct.l) (Ct.b 33 Ct.l (Ct.b 38 Ct.l (Ct.b 40 (Ct.b 5 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 36 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 32 Ct.l Ct.l))) (Ct.b 48 (Ct.b 5 Ct.l Ct.l) (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 24 (Ct.b 5 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 5 (Ct.b 48 (Ct.b 10 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 10 Ct.l Ct.l)) (Ct.b 10 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 10 (Ct.b 12 Ct.l (Ct.b 28 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 52 (Ct.b 16 Ct.l Ct.l) (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 18 (Ct.b 12 Ct.l Ct.l) (Ct.b 34 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 Ct.l Ct.l)))))) (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 14 Ct.l (Ct.b 24 (Ct.b 18 Ct.l Ct.l) Ct.l))))))) (Ct.b 52 (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 10 (Ct.b 56 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 (Ct.b 44 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.x 24 32 (Ct.b 28 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 17 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 14 Ct.l (Ct.b 34 Ct.l Ct.l))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 56 Ct.l (Ct.b 24 (Ct.x 40 24 Ct.l) (Ct.b 14 Ct.l Ct.l)))))))))))))) (Ct.b 6 (Ct.b 24 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 40 Ct.l Ct.l))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 20 Ct.l Ct.l)) (Ct.b 10 (Ct.b 16 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 9 (Ct.b 16 Ct.l Ct.l) (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 20 Ct.l Ct.l))))))))))) (Ct.b 10 (Ct.b 20 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 5 (Ct.b 16 Ct.l Ct.l) (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 24 Ct.l Ct.l)))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 14 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 24 Ct.l (Ct.b 36 Ct.l Ct.l))))) (Ct.b 36 (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l (Ct.b 18 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 24 Ct.l (Ct.b 48 Ct.l (Ct.b 44 Ct.l (Ct.b 5 Ct.l Ct.l))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 40 (Ct.b 5 Ct.l (Ct.b 14 Ct.l (Ct.b 18 Ct.l Ct.l))) (Ct.b 32 (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 44 Ct.l (Ct.b 9 Ct.l Ct.l))))))) (Ct.b 36 (Ct.b 16 (Ct.b 40 Ct.l (Ct.b 9 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 40 (Ct.b 16 (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 14 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 14 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 52 (Ct.b 14 Ct.l (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 28 Ct.l Ct.l)))) (Ct.b 56 (Ct.b 14 Ct.l (Ct.b 22 Ct.l (Ct.b 28 Ct.l Ct.l))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.b 14 Ct.l (Ct.b 32 (Ct.b 18 (Ct.b 12 Ct.l Ct.l) (Ct.b 34 (Ct.b 12 Ct.l Ct.l) (Ct.b 12 Ct.l Ct.l))) (Ct.b 18 Ct.l Ct.l))) (Ct.b 14 Ct.l (Ct.b 28 (Ct.b 18 Ct.l Ct.l) Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 14 Ct.l (Ct.b 33 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 34 Ct.l Ct.l))))))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 14 Ct.l (Ct.b 17 Ct.l Ct.l))) (Ct.b 14 Ct.l Ct.l)))))))))))))))))))))) (Ct.b 2 (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 16 (Ct.b 32 (Ct.b 5 Ct.l Ct.l) Ct.l) (Ct.b 20 Ct.l Ct.l)))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l (Ct.b 52 Ct.l Ct.l)))))) (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l (Ct.b 52 Ct.l Ct.l))))) (Ct.b 52 (Ct.b 5 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 (Ct.b 34 Ct.l Ct.l)) (Ct.b 24 (Ct.x 40 24 Ct.l) (Ct.b 17 Ct.l Ct.l)))))))) (Ct.b 24 (Ct.b 40 (Ct.b 48 Ct.l Ct.l) (Ct.b 32 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 36 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 40 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 20 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) Ct.l)))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 56 (Ct.b 17 Ct.l (Ct.b 28 Ct.l Ct.l)) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 17 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 5 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 36 Ct.l (Ct.b 52 Ct.l (Ct.b 34 Ct.l Ct.l))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 20 Ct.l (Ct.b 18 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 52 Ct.l (Ct.b 28 (Ct.b 33 Ct.l Ct.l) (Ct.b 20 Ct.l Ct.l)))))))))))))) (Ct.b 8 (Ct.b 20 (Ct.b 36 (Ct.b 48 Ct.l Ct.l) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 40 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 36 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 24 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) Ct.l)))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 52 (Ct.b 17 Ct.l (Ct.b 28 Ct.l Ct.l)) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 16 (Ct.b 9 Ct.l Ct.l) Ct.l))) (Ct.b 28 Ct.l (Ct.b 44 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 40 Ct.l (Ct.b 56 Ct.l (Ct.b 34 Ct.l Ct.l))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 24 Ct.l (Ct.b 18 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 56 Ct.l (Ct.b 28 (Ct.b 33 Ct.l Ct.l) (Ct.b 24 Ct.l Ct.l))))))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 24 (Ct.b 6 Ct.l Ct.l) (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 10 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 24 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 6 (Ct.b 32 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 40 (Ct.b 5 Ct.l (Ct.b 12 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 5 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 12 Ct.l Ct.l) (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))))))) (Ct.b 36 (Ct.b 10 (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 16 (Ct.b 40 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 6 (Ct.b 9 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 5 Ct.l (Ct.b 22 Ct.l (Ct.b 16 (Ct.b 12 Ct.l Ct.l) (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)))))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 10 (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 52 (Ct.b 12 Ct.l Ct.l) (Ct.b 56 (Ct.b 12 Ct.l Ct.l) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 17 Ct.l Ct.l) Ct.l) (Ct.b 28 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 33 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) Ct.l))))))))))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 16 (Ct.b 32 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 32 (Ct.b 5 Ct.l Ct.l) Ct.l)))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 (Ct.b 5 Ct.l Ct.l) (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 34 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 32 (Ct.b 20 (Ct.b 5 Ct.l Ct.l) (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 18 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 52 (Ct.b 20 Ct.l Ct.l) (Ct.b 56 (Ct.b 5 Ct.l Ct.l) (Ct.b 20 (Ct.x 36 20 (Ct.b 40 Ct.l Ct.l)) (Ct.b 24 (Ct.x 40 24 Ct.l) (Ct.b 36 Ct.l Ct.l)))))))) (Ct.b 24 (Ct.b 40 (Ct.b 9 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 32 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 36 Ct.l (Ct.b 44 Ct.l (Ct.b 10 Ct.l Ct.l)))))) (Ct.b 40 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 20 Ct.l (Ct.b 28 Ct.l (Ct.b 10 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 20 Ct.l Ct.l))))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 28 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 56 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 28 Ct.l Ct.l))) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 33 Ct.l (Ct.b 5 Ct.l (Ct.b 32 Ct.l Ct.l))) (Ct.b 20 Ct.l Ct.l)) (Ct.b 28 (Ct.b 5 Ct.l Ct.l) (Ct.b 44 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 36 Ct.l (Ct.b 52 Ct.l (Ct.b 34 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 20 Ct.l (Ct.b 52 Ct.l (Ct.b 18 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 26 Ct.l (Ct.b 52 Ct.l (Ct.b 42 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) (Ct.b 5 Ct.l Ct.l)))))))))))))) (Ct.b 8 (Ct.b 20 (Ct.b 36 (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 40 Ct.l (Ct.b 44 Ct.l (Ct.b 6 Ct.l Ct.l)))))) (Ct.b 36 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 24 Ct.l (Ct.b 28 Ct.l (Ct.b 6 Ct.l Ct.l))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 24 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 28 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 52 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 28 Ct.l Ct.l))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 9 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 24 Ct.l Ct.l)) (Ct.b 28 (Ct.b 9 Ct.l Ct.l) (Ct.b 44 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 40 Ct.l (Ct.b 56 Ct.l (Ct.b 34 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 24 Ct.l (Ct.b 56 Ct.l (Ct.b 18 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 22 Ct.l (Ct.b 56 Ct.l (Ct.b 38 Ct.l (Ct.b 24 (Ct.x 40 24 Ct.l) (Ct.b 9 Ct.l Ct.l))))))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 24 (Ct.b 5 Ct.l Ct.l) (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 (Ct.b 24 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 56 Ct.l (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 24 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l Ct.l))) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l Ct.l))) (Ct.b 6 Ct.l (Ct.b 44 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 10 Ct.l Ct.l)))))))) (Ct.b 36 (Ct.b 16 (Ct.b 40 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 56 Ct.l (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 12 Ct.l Ct.l))) (Ct.b 6 Ct.l (Ct.b 28 Ct.l (Ct.b 5 Ct.l (Ct.b 48 Ct.l (Ct.b 10 Ct.l Ct.l)))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 28 Ct.l Ct.l)))))) (Ct.b 10 (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 48 Ct.l (Ct.b 56 Ct.l (Ct.b 28 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 28 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 52 (Ct.b 12 Ct.l Ct.l) (Ct.b 56 (Ct.b 12 Ct.l Ct.l) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 12 (Ct.b 16 (Ct.b 17 Ct.l Ct.l) Ct.l) (Ct.b 28 Ct.l (Ct.b 14 Ct.l Ct.l))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 44 Ct.l (Ct.b 33 Ct.l (Ct.b 12 Ct.l Ct.l)))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) Ct.l)))))))))))))))))))) (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 18 (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 34 (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 6 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 26 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 22 Ct.l (Ct.b 10 Ct.l (Ct.b 14 Ct.l (Ct.b 5 Ct.l Ct.l))))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 34 Ct.l (Ct.b 33 Ct.l (Ct.b 38 Ct.l (Ct.b 36 Ct.l (Ct.b 40 Ct.l Ct.l)))))) (Ct.b 32 (Ct.b 18 Ct.l (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 20 Ct.l (Ct.b 24 Ct.l Ct.l))))) (Ct.b 20 (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 24 Ct.l Ct.l)))))) (Ct.b 24 (Ct.b 40 (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 32 (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 33 Ct.l (Ct.b 36 Ct.l (Ct.b 10 Ct.l Ct.l))))) (Ct.b 40 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 17 Ct.l (Ct.b 20 Ct.l (Ct.b 10 Ct.l Ct.l)))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 56 (Ct.b 18 Ct.l (Ct.b 6 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 5 (Ct.b 6 Ct.l Ct.l) (Ct.b 18 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 5 Ct.l (Ct.b 6 Ct.l Ct.l))) (Ct.b 17 Ct.l (Ct.b 14 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 17 Ct.l Ct.l)))))))))))) (Ct.b 8 (Ct.b 20 (Ct.b 38 Ct.l (Ct.b 36 (Ct.x 6 36 (Ct.x 34 36 (Ct.b 5 Ct.l Ct.l))) (Ct.b 32 (Ct.x 6 32 (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 33 Ct.l (Ct.b 40 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 36 (Ct.b 22 Ct.l (Ct.b 16 (Ct.x 6 16 (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 17 Ct.l (Ct.b 24 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 52 (Ct.b 18 Ct.l (Ct.b 10 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.b 32 (Ct.b 14 Ct.l (Ct.b 9 (Ct.b 10 Ct.l Ct.l) (Ct.b 18 Ct.l (Ct.b 10 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 10 Ct.l Ct.l))) (Ct.b 17 Ct.l (Ct.b 14 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 40 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 17 Ct.l Ct.l))))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 24 Ct.l Ct.l))) (Ct.b 10 (Ct.b 32 Ct.l Ct.l) (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 9 Ct.l (Ct.b 42 Ct.l (Ct.b 36 (Ct.b 6 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 33 Ct.l (Ct.b 44 Ct.l (Ct.b 32 Ct.l Ct.l)))))))))) (Ct.b 24 (Ct.b 36 (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l)) (Ct.b 6 (Ct.b 9 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 38 Ct.l (Ct.b 40 (Ct.b 10 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 33 Ct.l (Ct.b 44 Ct.l (Ct.b 32 Ct.l Ct.l))))))))) (Ct.b 36 (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 26 Ct.l (Ct.b 40 (Ct.b 6 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 17 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l)))))))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l))))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 48 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 5 (Ct.b 9 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 52 (Ct.b 16 Ct.l Ct.l) (Ct.b 56 (Ct.b 12 Ct.l Ct.l) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 16 (Ct.b 14 Ct.l (Ct.b 17 Ct.l Ct.l)) Ct.l) (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 17 Ct.l Ct.l))))))))))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 6 (Ct.b 16 (Ct.b 33 Ct.l (Ct.b 17 Ct.l (Ct.b 32 (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 5 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l))))) (Ct.b 10 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 16 (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 5 Ct.l Ct.l)))) (Ct.b 18 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 34 (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 17 (Ct.b 14 Ct.l Ct.l) (Ct.b 33 (Ct.b 14 Ct.l Ct.l) (Ct.b 16 (Ct.b 14 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 5 Ct.l Ct.l) Ct.l)))))) (Ct.b 14 Ct.l (Ct.b 5 Ct.l Ct.l))))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 33 Ct.l (Ct.b 34 Ct.l (Ct.b 40 (Ct.b 6 Ct.l Ct.l) (Ct.b 44 Ct.l (Ct.b 6 Ct.l Ct.l))))))) (Ct.b 32 (Ct.b 20 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 18 Ct.l (Ct.b 24 (Ct.b 6 Ct.l Ct.l) (Ct.b 28 Ct.l (Ct.b 6 Ct.l Ct.l)))))) (Ct.b 6 (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) (Ct.b 24 Ct.l Ct.l)))) (Ct.b 10 (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 36 20 Ct.l) Ct.l))) (Ct.b 20 (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 14 Ct.l (Ct.b 17 Ct.l Ct.l)))))))) (Ct.b 10 (Ct.b 48 (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) Ct.l))))) (Ct.b 24 (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 18 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 6 Ct.l (Ct.b 9 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 33 Ct.l (Ct.b 42 Ct.l (Ct.b 36 (Ct.b 6 Ct.l Ct.l) (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l))))))) (Ct.b 40 (Ct.b 16 (Ct.b 6 Ct.l (Ct.b 9 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 26 Ct.l (Ct.b 20 (Ct.b 6 Ct.l Ct.l) (Ct.b 6 Ct.l (Ct.b 9 Ct.l Ct.l)))))) (Ct.b 9 (Ct.b 48 (Ct.b 5 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 52 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 56 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 6 (Ct.b 16 Ct.l Ct.l) (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 48 (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 6 (Ct.b 12 (Ct.b 17 Ct.l (Ct.b 5 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 28 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 16 (Ct.b 14 (Ct.b 5 Ct.l Ct.l) (Ct.b 32 (Ct.b 5 (Ct.b 18 Ct.l (Ct.b 17 Ct.l Ct.l)) (Ct.b 17 Ct.l (Ct.b 18 Ct.l (Ct.b 33 Ct.l Ct.l)))) (Ct.b 5 Ct.l Ct.l))) (Ct.b 14 Ct.l (Ct.b 17 Ct.l (Ct.b 5 Ct.l (Ct.b 18 Ct.l Ct.l)))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 33 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 36 (Ct.b 5 Ct.l Ct.l) (Ct.b 44 Ct.l (Ct.b 6 Ct.l Ct.l))))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.b 17 Ct.l (Ct.b 20 (Ct.b 5 Ct.l Ct.l) (Ct.b 28 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 6 (Ct.b 20 Ct.l Ct.l) (Ct.b 20 Ct.l Ct.l))))))))))))) (Ct.b 8 (Ct.b 6 (Ct.b 48 (Ct.b 5 Ct.l (Ct.b 20 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) Ct.l))))) (Ct.b 20 (Ct.b 36 (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 32 (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 33 Ct.l (Ct.b 38 Ct.l (Ct.b 40 (Ct.b 5 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 36 (Ct.b 16 (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 18 Ct.l (Ct.b 14 Ct.l Ct.l)))) (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 24 (Ct.b 5 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 5 (Ct.b 48 (Ct.b 9 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 10 Ct.l Ct.l)))) (Ct.b 52 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 10 (Ct.b 16 Ct.l Ct.l) (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 10 (Ct.b 12 (Ct.b 9 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 16 (Ct.b 14 (Ct.b 9 Ct.l Ct.l) (Ct.b 32 (Ct.b 9 (Ct.b 18 Ct.l (Ct.b 17 Ct.l Ct.l)) (Ct.b 17 Ct.l (Ct.b 18 Ct.l (Ct.b 33 Ct.l Ct.l)))) (Ct.b 9 Ct.l Ct.l))) (Ct.b 14 Ct.l (Ct.b 17 Ct.l (Ct.b 9 Ct.l (Ct.b 18 Ct.l Ct.l)))))))) (Ct.b 16 (Ct.x 32 16 (Ct.b 33 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 40 (Ct.b 9 Ct.l Ct.l) (Ct.b 44 Ct.l (Ct.b 10 Ct.l Ct.l))))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 32 (Ct.b 17 Ct.l (Ct.b 24 (Ct.b 9 Ct.l Ct.l) (Ct.b 28 Ct.l (Ct.b 10 Ct.l Ct.l)))) (Ct.b 10 (Ct.b 24 Ct.l Ct.l) (Ct.b 24 Ct.l Ct.l)))))))))))) (Ct.b 6 (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 10 (Ct.b 16 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 5 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) Ct.l)))))))))) (Ct.b 10 (Ct.b 20 (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 36 (Ct.b 16 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 48 (Ct.b 9 Ct.l Ct.l) (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) Ct.l))))))))) (Ct.b 20 (Ct.b 40 (Ct.b 18 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 36 (Ct.b 9 Ct.l (Ct.b 5 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 33 Ct.l (Ct.b 44 Ct.l (Ct.b 32 Ct.l Ct.l)))))))) (Ct.b 24 (Ct.b 36 (Ct.b 5 Ct.l Ct.l) (Ct.b 40 (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 33 Ct.l (Ct.b 44 Ct.l (Ct.b 32 Ct.l Ct.l))))))) (Ct.b 36 (Ct.b 40 (Ct.b 16 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 17 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 40 (Ct.b 5 Ct.l (Ct.b 52 Ct.l (Ct.b 17 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l))))) (Ct.b 5 (Ct.b 48 Ct.l (Ct.b 9 Ct.l (Ct.b 14 Ct.l Ct.l))) (Ct.b 9 (Ct.b 48 Ct.l (Ct.b 14 Ct.l Ct.l)) (Ct.b 52 (Ct.b 14 Ct.l (Ct.b 56 Ct.l (Ct.b 16 Ct.l Ct.l))) (Ct.b 56 (Ct.b 14 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 48 (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 14 Ct.l (Ct.b 16 (Ct.b 32 (Ct.b 17 (Ct.b 12 Ct.l Ct.l) (Ct.b 18 Ct.l Ct.l)) Ct.l) Ct.l)))))) (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 14 Ct.l Ct.l)) (Ct.b 14 Ct.l (Ct.b 28 Ct.l Ct.l))))))))))))))))))))))) (Ct.b 1 (Ct.b 2 (Ct.b 4 (Ct.b 8 (Ct.b 48 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 33 Ct.l Ct.l)))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) (Ct.b 20 (Ct.x 36 20 Ct.l) (Ct.b 17 Ct.l Ct.l))))))) (Ct.b 24 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 10 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 20 Ct.l (Ct.b 10 Ct.l Ct.l))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 56 Ct.l (Ct.b 9 (Ct.b 16 Ct.l Ct.l) (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 52 (Ct.b 12 Ct.l Ct.l) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 32 (Ct.x 20 32 Ct.l) Ct.l)))))))))))) (Ct.b 8 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 20 (Ct.x 32 20 (Ct.x 36 20 (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 (Ct.x 16 36 (Ct.b 5 Ct.l Ct.l)) (Ct.b 6 (Ct.b 16 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 56 (Ct.b 12 Ct.l Ct.l) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 32 (Ct.x 24 32 Ct.l) Ct.l))))))))))) (Ct.b 20 (Ct.b 56 Ct.l (Ct.b 40 (Ct.x 16 40 (Ct.x 24 40 (Ct.x 48 40 Ct.l))) (Ct.b 32 (Ct.x 24 32 (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 Ct.l (Ct.b 24 Ct.l (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))))) (Ct.b 24 (Ct.b 52 Ct.l (Ct.b 36 Ct.l (Ct.b 32 (Ct.b 12 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 40 Ct.l (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 36 (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 40 16 (Ct.b 5 Ct.l Ct.l)) (Ct.b 40 Ct.l (Ct.b 10 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 16 Ct.l (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 48 Ct.l (Ct.b 9 Ct.l Ct.l))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 5 (Ct.b 9 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 Ct.l) (Ct.b 17 Ct.l Ct.l))))))))))))))))))) (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 6 Ct.l (Ct.b 10 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 34 Ct.l Ct.l))) (Ct.b 32 (Ct.b 20 Ct.l (Ct.b 18 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 17 Ct.l Ct.l))))) (Ct.b 24 (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 36 Ct.l Ct.l))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 20 Ct.l Ct.l)) (Ct.b 10 (Ct.b 16 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 6 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 17 Ct.l Ct.l)))))))))))) (Ct.b 8 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 (Ct.x 32 20 (Ct.x 36 20 Ct.l)) (Ct.b 36 (Ct.x 16 36 Ct.l) (Ct.b 6 Ct.l (Ct.b 5 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 17 Ct.l Ct.l))))))))))) (Ct.b 20 (Ct.b 48 Ct.l (Ct.b 42 Ct.l (Ct.b 40 (Ct.x 10 40 (Ct.x 34 40 Ct.l)) (Ct.b 10 Ct.l (Ct.b 36 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 24 (Ct.b 48 Ct.l (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 36 (Ct.b 10 Ct.l (Ct.b 48 Ct.l (Ct.b 16 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 48 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 16 Ct.l Ct.l))))))))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 18 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 16 (Ct.x 32 16 (Ct.b 34 Ct.l (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 6 Ct.l Ct.l))))) (Ct.b 32 (Ct.b 18 Ct.l (Ct.b 20 Ct.l (Ct.b 24 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 6 (Ct.b 10 Ct.l Ct.l) (Ct.b 10 Ct.l Ct.l))))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 (Ct.x 40 16 Ct.l))) Ct.l)))) (Ct.b 24 (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 20 Ct.l (Ct.b 6 Ct.l Ct.l))) (Ct.b 9 (Ct.b 6 Ct.l (Ct.b 14 Ct.l Ct.l)) (Ct.b 48 (Ct.b 56 Ct.l (Ct.b 6 Ct.l (Ct.b 14 Ct.l (Ct.b 16 Ct.l Ct.l)))) (Ct.b 56 Ct.l (Ct.b 6 (Ct.b 52 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 Ct.l)) (Ct.b 17 Ct.l Ct.l))))) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 14 Ct.l Ct.l)) (Ct.b 14 Ct.l (Ct.b 20 Ct.l Ct.l))))))))))))) (Ct.b 8 (Ct.b 48 Ct.l (Ct.b 6 (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 36 16 (Ct.x 40 16 Ct.l))) Ct.l))) (Ct.b 20 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 36 (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 5 (Ct.b 10 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 10 (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.x 40 16 Ct.l)) (Ct.b 17 Ct.l Ct.l))))) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 14 Ct.l Ct.l)) (Ct.b 14 Ct.l (Ct.b 24 Ct.l Ct.l)))))))))))) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 10 Ct.l (Ct.b 24 Ct.l (Ct.b 40 Ct.l (Ct.b 9 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l))))))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 20 Ct.l (Ct.b 36 Ct.l (Ct.b 5 Ct.l (Ct.b 28 Ct.l (Ct.b 16 Ct.l Ct.l)))))) (Ct.b 20 (Ct.b 48 Ct.l (Ct.b 40 Ct.l (Ct.b 36 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l)))) (Ct.b 36 (Ct.b 40 Ct.l (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 5 (Ct.b 9 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 14 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 Ct.l) Ct.l)))))))))))))))))))) (Ct.b 2 (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 34 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) (Ct.b 17 Ct.l Ct.l)))))) (Ct.b 24 (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 10 Ct.l Ct.l))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 10 Ct.l Ct.l)) (Ct.b 10 (Ct.b 16 Ct.l Ct.l) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 12 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 17 Ct.l Ct.l)))))))))))) (Ct.b 8 (Ct.b 52 Ct.l (Ct.b 20 (Ct.x 32 20 (Ct.x 36 20 (Ct.x 48 20 Ct.l))) (Ct.b 36 (Ct.x 16 36 (Ct.x 48 36 Ct.l)) (Ct.b 6 (Ct.b 16 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 48 (Ct.b 12 Ct.l Ct.l) (Ct.b 16 (Ct.x 32 16 (Ct.b 12 Ct.l Ct.l)) (Ct.b 28 Ct.l (Ct.b 17 Ct.l Ct.l))))))))))) (Ct.b 20 (Ct.b 44 Ct.l (Ct.b 40 Ct.l (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 24 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))))))) (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 6 Ct.l (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 10 Ct.l Ct.l))))) (Ct.b 36 (Ct.b 10 Ct.l (Ct.b 28 Ct.l (Ct.b 40 Ct.l (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 16 Ct.l (Ct.b 10 Ct.l Ct.l))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l Ct.l)))))))))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 5 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l (Ct.b 40 Ct.l Ct.l))) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 32 (Ct.x 20 32 (Ct.x 24 32 Ct.l)) (Ct.b 20 Ct.l Ct.l)))))) (Ct.b 24 (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 36 Ct.l (Ct.b 5 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 16 Ct.l (Ct.b 20 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 10 (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)) (Ct.b 56 Ct.l (Ct.b 9 Ct.l (Ct.b 48 (Ct.b 28 Ct.l (Ct.b 12 Ct.l Ct.l)) (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 34 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 28 Ct.l Ct.l)))))))))))) (Ct.b 8 (Ct.b 52 Ct.l (Ct.b 20 (Ct.x 32 20 (Ct.x 36 20 (Ct.x 48 20 Ct.l))) (Ct.b 36 (Ct.x 16 36 (Ct.x 48 36 Ct.l)) (Ct.b 6 (Ct.b 48 Ct.l (Ct.b 5 Ct.l Ct.l)) (Ct.b 5 Ct.l (Ct.b 48 (Ct.b 12 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 22 Ct.l (Ct.b 38 Ct.l (Ct.b 16 (Ct.x 32 16 (Ct.b 34 Ct.l Ct.l)) (Ct.b 56 Ct.l (Ct.b 28 Ct.l Ct.l))))))))))) (Ct.b 20 (Ct.b 44 Ct.l (Ct.b 40 Ct.l (Ct.b 56 Ct.l (Ct.b 10 Ct.l (Ct.b 36 Ct.l (Ct.b 32 Ct.l (Ct.b 6 Ct.l Ct.l))))))) (Ct.b 24 (Ct.b 36 Ct.l (Ct.b 6 Ct.l (Ct.b 40 Ct.l (Ct.b 32 Ct.l (Ct.b 5 Ct.l Ct.l))))) (Ct.b 36 (Ct.b 10 Ct.l (Ct.b 40 Ct.l (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l)))) (Ct.b 40 (Ct.b 6 Ct.l (Ct.b 16 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 6 (Ct.b 10 Ct.l (Ct.b 9 Ct.l Ct.l)) (Ct.b 10 (Ct.b 5 Ct.l Ct.l) (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 38 Ct.l (Ct.b 48 Ct.l (Ct.b 28 Ct.l Ct.l)))))))))))))))))) (Ct.b 3 (Ct.b 4 (Ct.b 8 (Ct.b 48 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 16 (Ct.x 32 16 (Ct.b 36 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 56 Ct.l (Ct.b 20 Ct.l Ct.l))))) (Ct.b 24 (Ct.b 40 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 40 (Ct.b 16 Ct.l Ct.l) (Ct.b 10 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 42 Ct.l (Ct.b 48 (Ct.b 5 Ct.l Ct.l) (Ct.b 52 Ct.l (Ct.b 17 Ct.l (Ct.b 16 Ct.l Ct.l)))))))))))) (Ct.b 8 Ct.l (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l (Ct.b 9 Ct.l (Ct.b 20 (Ct.b 24 Ct.l (Ct.b 32 Ct.l Ct.l)) (Ct.b 24 (Ct.b 32 Ct.l Ct.l) (Ct.b 36 Ct.l (Ct.b 40 Ct.l (Ct.b 48 Ct.l (Ct.b 16 Ct.l Ct.l)))))))))))) (Ct.b 4 (Ct.b 8 (Ct.b 16 (Ct.b 34 Ct.l (Ct.b 33 Ct.l (Ct.b 38 Ct.l (Ct.b 42 Ct.l (Ct.b 32 (Ct.x 6 32 (Ct.x 10 32 Ct.l)) (Ct.b 36 (Ct.x 6 36 Ct.l) (Ct.b 40 Ct.l (Ct.b 6 Ct.l Ct.l)))))))) (Ct.b 32 (Ct.b 18 Ct.l (Ct.b 17 Ct.l (Ct.b 22 Ct.l (Ct.b 26 Ct.l (Ct.b 20 (Ct.x 6 20 Ct.l) (Ct.b 24 Ct.l (Ct.b 6 Ct.l Ct.l))))))) (Ct.b 48 (Ct.b 6 Ct.l (Ct.b 10 Ct.l (Ct.b 5 Ct.l Ct.l))) (Ct.b 18 (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l)) (Ct.b 34 (Ct.b 6 Ct.l Ct.l) (Ct.b 17 Ct.l (Ct.b 33 Ct.l (Ct.b 6 (Ct.b 52 Ct.l (Ct.b 20 Ct.l Ct.l)) (Ct.b 52 Ct.l (Ct.b 10 Ct.l Ct.l)))))))))) (Ct.b 10 (Ct.b 56 Ct.l (Ct.b 16 (Ct.x 40 16 (Ct.b 32 Ct.l Ct.l)) (Ct.b 48 Ct.l (Ct.b 32 Ct.l (Ct.b 20 Ct.l Ct.l))))) (Ct.b 16 (Ct.b 42 Ct.l (Ct.b 40 (Ct.x 34 40 (Ct.b 24 Ct.l Ct.l)) (Ct.b 32 (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 6 Ct.l (Ct.b 5 Ct.l Ct.l)))) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 24 Ct.l (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l)))))))) (Ct.b 32 (Ct.b 26 Ct.l (Ct.b 24 Ct.l (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 40 Ct.l (Ct.b 20 Ct.l (Ct.b 6 Ct.l Ct.l))))))) (Ct.b 24 (Ct.b 40 Ct.l (Ct.b 36 Ct.l (Ct.b 6 Ct.l Ct.l))) (Ct.b 40 (Ct.b 20 Ct.l (Ct.b 6 Ct.l Ct.l)) (Ct.b 9 Ct.l (Ct.b 56 Ct.l (Ct.b 26 Ct.l (Ct.b 48 Ct.l (Ct.b 18 Ct.l (Ct.b 34 Ct.l (Ct.b 6 Ct.l Ct.l))))))))))))) Ct.l)))))) (by decide +kernel)

theorem tight8_1 : tightOk [0, 255] = true := rfl

theorem tight8_2 : tightOk [0, 126, 129, 255] = true := rfl

theorem tight8_3 : tightOk [0, 124, 131, 255] = true := rfl

theorem tight8_4 : tightOk [0, 120, 135, 255] = true := rfl

theorem tight8_5 : tightOk [0, 60, 66, 126, 129, 189, 195, 255] = true := rfl

theorem tight8_6 : tightOk [0, 56, 70, 126, 129, 185, 199, 255] = true := rfl

theorem tight8_7 : tightOk [0, 24, 36, 60, 66, 90, 102, 126, 129, 153, 165, 189, 195, 219, 231, 255] = true := rfl

end Frankl

#print axioms Frankl.weighted_averaging
#print axioms Frankl.poonen_sufficiency
#print axioms Frankl.cert_sound
#print axioms Frankl.layer_uc
#print axioms Frankl.layer_card
#print axioms Frankl.layer_freq
#print axioms Frankl.triple_layer_all_n
#print axioms Frankl.triple_layer_values
#print axioms Frankl.lor_spec5
#print axioms Frankl.fc_134_125_126
#print axioms Frankl.tight8_1
#print axioms Frankl.tight8_2
#print axioms Frankl.tight8_3
#print axioms Frankl.tight8_4
#print axioms Frankl.tight8_5
#print axioms Frankl.tight8_6
#print axioms Frankl.tight8_7
