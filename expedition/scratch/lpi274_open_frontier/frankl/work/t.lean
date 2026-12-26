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

def Bits.union : {k : Nat} → Bits k → Bits k → Bits k
  | _, .nil, .nil => .nil
  | _, .cons a s, .cons b t => .cons (a || b) (Bits.union s t)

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
            rw [Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm w 2, Nat.mul_assoc]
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
  | j :: js, I => match el (s ||| j) I with
    | true => ins s js I
    | false => ins s js ((s ||| j) :: I)

def run (Sp : List Nat) (r1 r2 : Rows) : Ct → List Nat → List Nat → Bool
  | .l, I, O => or (leaf r1 I O) (leaf r2 I O)
  | .x s j r, I, O => and (el (s ||| j) O) (and (or (el j Sp) (el j I)) (run Sp r1 r2 r I (s :: O)))
  | .b s y n, I, O => and (run Sp r1 r2 y (ins s Sp (ins s I I)) O) (run Sp r1 r2 n I (s :: O))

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
    (∀ j, j ∈ J → B (s ||| j) = true) → (∀ a, a ∈ I → B a = true) →
    ∀ a, a ∈ ins s J I → B a = true
  | [], _, _, hI => hI
  | j :: js, I, hJ, hI => by
    have hJ' : ∀ j, j ∈ js → B (s ||| j) = true := fun j h => hJ j (List.Mem.tail _ h)
    unfold ins
    cases el (s ||| j) I with
    | true => exact ins_sound B s js I hJ' hI
    | false =>
      refine ins_sound B s js _ hJ' (fun a h => ?_)
      cases h with
      | head => exact hJ j (List.Mem.head _)
      | tail _ h => exact hI a h

theorem run_sound (B : Nat → Bool) (Sp : List Nat) (r1 r2 : Rows)
    (hU : ∀ a a', B a = true → B a' = true → B (a ||| a') = true)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) :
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
        have ht : B (s ||| j) = true := by
          cases or_t h3 with
          | inl h => exact hS j (el_mem h) s e
          | inr h => exact hU s j e (hI j (el_mem h))
        rw [hf] at ht; exact ht
  | .b s y n, I, O, hI, hO, h => by
    have ⟨h1, h2⟩ := and_t h
    cases e : B s with
    | true =>
      exact run_sound B Sp r1 r2 hU hS y _ O
        (ins_sound B s Sp _ (fun j hj => hS j hj s e)
          (ins_sound B s I I (fun j hj => hU s j e (hI j hj)) hI)) hO h1
    | false =>
      refine run_sound B Sp r1 r2 hU hS n I (s :: O) hI (fun a ha => ?_) h2
      cases ha with
      | head => exact e
      | tail _ ha => exact hO a ha

/-! Flow-reduced costs: (s, j, x) moves cost x from s ||| j to s. -/
def pt (a t x : Nat) : Nat := ind (Nat.beq a t) x
def outF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a f.1 f.2.2) fl
def inF (fl : Rows) (a : Nat) : Nat := sumL (fun f => pt a (f.1 ||| f.2.1) f.2.2) fl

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
      (sumL (fun a => pt a (f.1 ||| f.2.1) f.2.2) U))) (flOk Sp U fl)

theorem flow_le (B : Nat → Bool) (Sp U : List Nat)
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) : ∀ fl, flOk Sp U fl = true →
    sumL (fun a => ind (B a) (outF fl a)) U ≤ sumL (fun a => ind (B a) (inF fl a)) U
  | [], _ => Nat.le_refl _
  | f :: fl, h => by
    have ⟨h1, h2⟩ := and_t h
    have ⟨h3, h4⟩ := and_t h1
    have e1 : ∀ a, ind (B a) (outF (f :: fl) a) = ind (B a) (pt a f.1 f.2.2) + ind (B a) (outF fl a) :=
      fun a => ind_add _ _ _
    have e2 : ∀ a, ind (B a) (inF (f :: fl) a) = ind (B a) (pt a (f.1 ||| f.2.1) f.2.2) + ind (B a) (inF fl a) :=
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
    (hS : ∀ j, j ∈ Sp → ∀ a, B a = true → B (a ||| j) = true) (hg : Good B r) :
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

/-- Joins of generators, given as index lists into A. -/
def spOk (A : List Nat) : List Nat → List (Nat × Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | s :: Sp, (p, g) :: q => and (and (el g A) (Nat.beq s (p ||| g))) (and (or (el p A) (el p Sp)) (spOk A Sp q))

def upTo : Nat → List Nat
  | 0 => []
  | n+1 => n :: upTo n
def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: l, b :: r => and (Nat.beq a b) (eqL l r)
  | _, _ => false
theorem eqL_eq : ∀ {l r : List Nat}, eqL l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: l, b :: r, h => by
    have ⟨h1, h2⟩ := and_t h
    rw [Nat.eq_of_beq_eq_true h1, eqL_eq h2]

/-- All masks on m points. -/
def full (m : Nat) : List Nat := upTo (2^m)

/-- Joiners: every listed element is an iterated join of generators applied from the right. -/
def joins (A : List Nat) : Nat → List Nat → Nat → Nat
  | _, [], a => a
  | n, g :: l, a => joins A n l (a ||| g)
end Frankl
