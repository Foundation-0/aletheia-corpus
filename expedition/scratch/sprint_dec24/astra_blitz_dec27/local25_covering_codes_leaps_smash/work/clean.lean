import Init

/- Finite sums and elementary arithmetic shared by the two arguments. -/

private theorem distrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

private theorem leftComm (a b c : Nat) : a*(b*c) = b*(a*c) := by
  rw [← assoc, Nat.mul_comm a, assoc]

private theorem subBack {a b : Nat} (h : b ≤ a) : a-b+b = a := by
  induction h with
  | refl => rw [Nat.sub_self,Nat.zero_add]
  | @step n h ih =>
    have p : n.succ-b = (n-b).succ := by
      obtain ⟨k,hk⟩ := Nat.le.dest h
      subst n
      clear ih h
      induction b with
      | zero => rfl
      | succ b hb => rw [Nat.succ_add,Nat.succ_sub_succ,Nat.succ_sub_succ]; exact hb
    rw [p,Nat.succ_add,ih]

private theorem cancel {x y z : Nat} (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem cancelEq {x y z : Nat} (h : x + z = y + z) : x = y :=
  Nat.le_antisymm (cancel (Nat.le_of_eq h)) (cancel (Nat.le_of_eq h.symm))

private theorem minus {a b c : Nat} (h : a+b ≤ c) : a ≤ c-b := by
  apply cancel (z := b)
  rw [subBack (Nat.le_trans (Nat.le_add_left b a) h)]
  exact h

private theorem subLe (a b : Nat) : a-b ≤ a := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.sub_succ]
    cases h : a-b with
    | zero => exact Nat.zero_le _
    | succ k => rw [h] at ih; exact Nat.le_of_lt ih

local macro "arrange" : tactic => `(tactic|
  (try simp only [-eq_self, Nat.add_zero,Nat.zero_add,Nat.add_assoc,Nat.add_comm,
          Nat.add_left_comm,Nat.mul_zero,Nat.zero_mul,Nat.mul_one,Nat.one_mul,
          distrib,Nat.mul_add,assoc,Nat.mul_comm,leftComm])
  <;> first | rfl | exact Nat.le_refl _ | assumption)

def total {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x::ys => f x + total ys f

variable {α β : Type}

private theorem mapSum (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,ih]

private theorem appendSum (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => rw [List.nil_append,total,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,total,total,ih,Nat.add_assoc]

private theorem addSum (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,total]; arrange

private theorem scale (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total,ih,total,Nat.mul_add]

private theorem scaleR (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,total,distrib]

private theorem constant (xs : List α) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => exact (Nat.zero_mul k).symm
  | cons x xs ih => rw [total,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem mono (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem same (xs : List α) {f g : α → Nat} (h : ∀ x, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono xs (fun x => Nat.le_of_eq (h x)))
    (mono xs (fun x => Nat.le_of_eq (h x).symm))

@[congr] private theorem sumCongr {xs ys : List α} {f g : α → Nat} (e : xs = ys) (h : ∀ x, f x = g x) :
    total xs f = total ys g := by subst ys; exact same xs h

private theorem swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (constant ys 0).symm
  | cons x xs ih =>
    change total ys (f x) + _ = total ys (fun y => f x y + total xs (fun z => f z y))
    rw [ih,addSum]

def checkTo (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && checkTo f n

private theorem checkElt (f : Nat → Bool) (n i : Nat) (h : checkTo f n = true)
    (e : i ≤ n) : f i = true := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero e]; exact h
  | succ n ih =>
    have d : f (n+1) = true ∧ checkTo f n = true := by
      change (f (n+1) && checkTo f n) = true at h
      cases a' : f (n+1) <;> cases b' : checkTo f n <;> rw [a',b'] at h <;>
        first | exact ⟨rfl,rfl⟩ | contradiction
    cases Nat.eq_or_lt_of_le e with
    | inl u => rw [u]; exact d.1
    | inr u => exact ih d.2 (Nat.le_of_lt_succ u)

private theorem splitAtMem {u : α} {cs : List α} (h : u ∈ cs) :
    ∃ ds : List α, ∀ f : α → Nat, total cs f = f u + total ds f := by
  induction h with
  | head xs => exact ⟨xs,fun _ => rfl⟩
  | @tail v xs _ ih =>
    obtain ⟨ds,g⟩ := ih
    exact ⟨v::ds,fun f => by rw [total,g,total,Nat.add_left_comm]⟩

private theorem hasTerm {cs : List α} {f : α → Nat} (h : 1 ≤ total cs f) :
    ∃ u, u ∈ cs ∧ 1 ≤ f u := by
  induction cs with
  | nil => exact False.elim (Nat.not_succ_le_self _ h)
  | cons u cs ih =>
    cases Nat.lt_or_ge 0 (f u) with
    | inl p => exact ⟨u,.head _,p⟩
    | inr p =>
      rw [total,Nat.eq_zero_of_le_zero p,Nat.zero_add] at h
      obtain ⟨v,hv,g⟩ := ih h
      exact ⟨v,.tail _ hv,g⟩

private theorem boundSum (cs : List α) (f g : α → Nat) (h : ∀ u, u ∈ cs → f u ≤ g u) :
    total cs f ≤ total cs g := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons u cs ih => exact Nat.add_le_add (h u (.head _)) (ih (fun v e => h v (.tail _ e)))

/- Mixed Hamming spaces. The two entries of a profile count all changes
   and changes in ternary positions, respectively. -/
namespace Mixed

inductive Shape where
  | endPt
  | two (s : Shape)
  | three (s : Shape)

inductive Digit where
  | a | b | c

open Shape Digit

@[reducible] def Word : Shape → Type
  | endPt => Unit
  | two s => Bool × Word s
  | three s => Digit × Word s

def deg : Shape → Nat
  | endPt => 0
  | two s => deg s + 1
  | three s => deg s + 2

def size : Shape → Nat
  | endPt => 1
  | two s => size s * 2
  | three s => size s * 3

private def diff2 : Bool → Bool → Nat
  | true, true | false, false => 0
  | true, false | false, true => 1

private def diff3 : Digit → Digit → Nat
  | a,a | b,b | c,c => 0
  | a,b | a,c | b,a | b,c | c,a | c,b => 1

def dist : (s : Shape) → Word s → Word s → Nat
  | endPt => fun _ _ => 0
  | two s => fun x y => dist s x.2 y.2 + diff2 x.1 y.1
  | three s => fun x y => dist s x.2 y.2 + diff3 x.1 y.1

def ternary : (s : Shape) → Word s → Word s → Nat
  | endPt => fun _ _ => 0
  | two s => fun x y => ternary s x.2 y.2
  | three s => fun x y => ternary s x.2 y.2 + diff3 x.1 y.1

private def points : (s : Shape) → List (Word s)
  | endPt => [()]
  | two s => (points s).map (Prod.mk false) ++ (points s).map (Prod.mk true)
  | three s => (points s).map (Prod.mk a) ++ (points s).map (Prod.mk b) ++ (points s).map (Prod.mk c)

private def near : (s : Shape) → Word s → List (Word s)
  | endPt, _ => []
  | two s, (i,x) => (!i,x) :: (near s x).map (Prod.mk i)
  | three s, (a,x) => (b,x) :: (c,x) :: (near s x).map (Prod.mk a)
  | three s, (b,x) => (c,x) :: (a,x) :: (near s x).map (Prod.mk b)
  | three s, (c,x) => (a,x) :: (b,x) :: (near s x).map (Prod.mk c)

private theorem lenMap (xs : List α) (g : α → β) : (xs.map g).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.length_cons,ih]; rfl

private theorem lenApp (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => rw [List.nil_append,List.length_nil,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,List.length_cons,ih,List.length_cons,Nat.succ_add]

private theorem pointCount (s : Shape) : (points s).length = size s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    simp only [-eq_self,Word,points,lenApp,lenMap,ih,size,
        Nat.mul_succ,Nat.mul_zero,Nat.zero_add]
    rfl

private theorem degree (s : Shape) (x : Word s) : (near s x).length = deg s := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    obtain ⟨i,y⟩ := x
    cases i <;> simp only [-eq_self,Word,near,List.length_cons,lenMap,ih,deg] <;> rfl

private theorem rot (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x * g x) = total xs (fun x => g x * f x) :=
  same xs (fun _ => Nat.mul_comm _ _)

private theorem trans2 (u v w x : Nat) : (u+v)+(w+x)=(w+v)+(u+x) := by arrange
private theorem trans3 (i j k l m n o p q : Nat) :
    i+(j+k)+(l+(m+n))+(o+(p+q)) = m+(o+k)+(p+(i+n))+(j+(l+q)) := by arrange

private theorem layerfalse (s : Shape) (f g : Word (two s) → Nat) :
    total (points s) (fun x => f (false,x) * total (near (two s) (false,x)) g) =
    total (points s) (fun x => f (false,x) * g (true,x)) + (total (points s) (fun x => f (false,x) * total (near s x) (fun y => g (false,y)))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

private theorem layertrue (s : Shape) (f g : Word (two s) → Nat) :
    total (points s) (fun x => f (true,x) * total (near (two s) (true,x)) g) =
    total (points s) (fun x => f (true,x) * g (false,x)) + (total (points s) (fun x => f (true,x) * total (near s x) (fun y => g (true,y)))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

private theorem layera (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (a,x) * total (near (three s) (a,x)) g) =
    total (points s) (fun x => f (a,x) * g (b,x)) + (total (points s) (fun x => f (a,x) * g (c,x)) + (total (points s) (fun x => f (a,x) * total (near s x) (fun y => g (a,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

private theorem layerb (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (b,x) * total (near (three s) (b,x)) g) =
    total (points s) (fun x => f (b,x) * g (c,x)) + (total (points s) (fun x => f (b,x) * g (a,x)) + (total (points s) (fun x => f (b,x) * total (near s x) (fun y => g (b,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

private theorem layerc (s : Shape) (f g : Word (three s) → Nat) :
    total (points s) (fun x => f (c,x) * total (near (three s) (c,x)) g) =
    total (points s) (fun x => f (c,x) * g (a,x)) + (total (points s) (fun x => f (c,x) * g (b,x)) + (total (points s) (fun x => f (c,x) * total (near s x) (fun y => g (c,y))))) := by
  repeat rw [← addSum]
  apply same
  intro x
  simp only [-eq_self, near,total,mapSum,Nat.mul_add,Bool.not_false,Bool.not_true]
  rfl

private theorem handshake (s : Shape) (f g : Word s → Nat) :
    total (points s) (fun x => f x * total (near s x) g) =
    total (points s) (fun x => g x * total (near s x) f) := by
  induction s with
  | endPt => rfl
  | two s ih =>
    simp only [-eq_self,points,appendSum,mapSum,layerfalse,layertrue]
    rw [ih (fun x => f (false,x)) (fun x => g (false,x))]
    rw [rot (points s) (fun x => f (false,x)) (fun x => g (true,x))]
    rw [ih (fun x => f (true,x)) (fun x => g (true,x))]
    rw [rot (points s) (fun x => f (true,x)) (fun x => g (false,x))]
    exact trans2 _ _ _ _
  | three s ih =>
    simp only [-eq_self,points,appendSum,mapSum,layera,layerb,layerc]
    rw [ih (fun x => f (a,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (a,x)) (fun x => g (b,x))]
    rw [rot (points s) (fun x => f (a,x)) (fun x => g (c,x))]
    rw [ih (fun x => f (b,x)) (fun x => g (b,x))]
    rw [rot (points s) (fun x => f (b,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (b,x)) (fun x => g (c,x))]
    rw [ih (fun x => f (c,x)) (fun x => g (c,x))]
    rw [rot (points s) (fun x => f (c,x)) (fun x => g (a,x))]
    rw [rot (points s) (fun x => f (c,x)) (fun x => g (b,x))]
    exact trans3 _ _ _ _ _ _ _ _ _

private theorem subset (s : Shape) (x y : Word s) : ternary s x y ≤ dist s x y := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih => exact Nat.le_trans (ih x.2 y.2) (Nat.le_add_right _ _)
  | three s ih => exact Nat.add_le_add_right (ih x.2 y.2) _

private theorem predShift (d : Nat) (f : Nat → Nat) :
    d * f (d-1+1) = d * f d := by
  cases d with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]
  | succ d => rfl

private theorem bridge {x y z u v : Nat} (h : x+y=z) (p : u+z=v+(x+y)) : u=v :=
  cancelEq (p.trans (congrArg (v+·) h))

private theorem layerStep1eq0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    B+z + (d+i)*B = (D+1)*B+i*A+d*C := by
  apply bridge h
  arrange

private theorem layerStep1ne0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    C+z + ((d+1)+i)*B = (D+1)*B+i*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem layerStep2eq0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    B+(B+z) + (d+i)*B = (D+1+1)*B+i*A+d*C := by
  apply bridge h
  arrange

private theorem layerStep2ne0 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    C+(A+z) + ((d+1)+(i+1))*B = (D+1+1)*B+(i+1)*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem layerStep2ne1 (d i D A B C z : Nat)
    (h : z+(d+i)*B = D*B+i*A+d*C) :
    A+(C+z) + ((d+1)+(i+1))*B = (D+1+1)*B+(i+1)*A+(d+1)*C := by
  apply bridge h
  arrange

private theorem radial (s : Shape) (x y : Word s) (f : Nat → Nat) :
    let d := dist s x y
    let i := ternary s x y
    total (near s x) (fun z => f (dist s z y)) + (d+i)*f (d+1) =
      deg s * f (d+1) + i*f d + d*f (d-1) := by
  induction s generalizing f with
  | endPt =>
    change 0 + 0*_ = 0*_ + 0*_ + 0*_
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_mul]
  | two s ih | three s ih =>
    obtain ⟨u,x⟩ := x
    obtain ⟨v,y⟩ := y
    have e := ih x y f
    have m := ih x y (fun d => f (d+1))
    dsimp only at e m
    rw [predShift] at m
    cases u <;> cases v <;>
      simp only [-eq_self,dist,ternary,near,total,mapSum,deg,Bool.not_false,Bool.not_true,
        diff2,diff3,Nat.add_zero,Nat.succ_sub_one]
    all_goals
      first
      | exact layerStep1eq0 _ _ _ _ _ _ _ e
      | exact layerStep1ne0 _ _ _ _ _ _ _ m
      | exact layerStep2eq0 _ _ _ _ _ _ _ e
      | exact layerStep2ne0 _ _ _ _ _ _ _ m
      | exact layerStep2ne1 _ _ _ _ _ _ _ m

private def Block (p q u v : Nat) := p < u ∨ q < v ∨ (p ≤ u ∧ q ≤ v)

private theorem liftBlock {p q u v : Nat} (h : Block p q u v) (k l : Nat) :
    Block (p+k) (q+l) (u+k) (v+l) := by
  cases h with
  | inl e => exact Or.inl (Nat.add_lt_add_right e k)
  | inr h =>
    cases h with
    | inl e => exact Or.inr (Or.inl (Nat.add_lt_add_right e l))
    | inr e => exact Or.inr (Or.inr ⟨Nat.add_le_add_right e.1 k,Nat.add_le_add_right e.2 l⟩)

private theorem idDist (s : Shape) (x : Word s) : dist s x x = 0 := by
  induction s with
  | endPt => rfl
  | two s ih | three s ih =>
    obtain ⟨i,x⟩ := x
    cases i <;> rw [dist] <;> exact ih x

private theorem triangle (s : Shape) (x y z : Word s) :
    dist s z y ≤ dist s x y + dist s z x := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih | three s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,y⟩ := y
    obtain ⟨k,z⟩ := z
    simp only [dist]; rw [Nat.add_assoc,Nat.add_left_comm _ (dist s z x),← Nat.add_assoc]
    apply Nat.add_le_add (ih x y z)
    cases i <;> cases j <;> cases k <;> decide

/- In every ternary position where u differs from x, one additional move
   is excluded beyond the inward moves towards v. If they differ in the
   same position, one move goes inward and the other touches both balls. -/
private theorem duo (s : Shape) (x u v : Word s) (f : Word s → Nat)
    (h : ∀ z, dist s z x ≤ 1 →
      Block (dist s z u) (dist s z v) (dist s x u) (dist s x v) → 1 ≤ f z) :
    dist s x v + ternary s x u ≤ total (near s x) f := by
  induction s with
  | endPt => exact Nat.le_refl _
  | two s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,u⟩ := u
    obtain ⟨k,v⟩ := v
    have t := ih x u v (fun z => f (i,z)) (fun z hz g =>
      h (i,z) (by rw [dist]; cases i <;> exact hz) (liftBlock g (diff2 i j) (diff2 i k)))
    have top : diff2 i k ≤ f (!i,x) := by
      cases i <;> cases k
      · exact Nat.zero_le _
      · exact h _ (by rw [dist]; dsimp; rw [idDist]; decide)
          (Or.inr (Or.inl (Nat.lt_succ_self (dist s x v))))
      · exact h _ (by rw [dist]; dsimp; rw [idDist]; decide)
          (Or.inr (Or.inl (Nat.lt_succ_self (dist s x v))))
      · exact Nat.zero_le _
    rw [near,total,mapSum,dist,ternary,Nat.add_right_comm,Nat.add_comm _ (diff2 _ _)]
    exact Nat.add_le_add top t
  | three s ih =>
    obtain ⟨i,x⟩ := x
    obtain ⟨j,u⟩ := u
    obtain ⟨k,v⟩ := v
    have t := ih x u v (fun z => f (i,z)) (fun z hz g =>
      h (i,z) (by rw [dist]; cases i <;> exact hz) (liftBlock g (diff3 i j) (diff3 i k)))
    have top (l : Digit) (hl : Block (diff3 l j) (diff3 l k) (diff3 i j) (diff3 i k)) :
        1 ≤ f (l,x) := by
      apply h (l,x)
      · rw [dist]; dsimp; rw [idDist]; cases l <;> cases i <;> decide
      · simp only [dist,Nat.add_comm (dist s x u),Nat.add_comm (dist s x v)]
        exact liftBlock hl _ _
    rw [dist,ternary]
    change (dist s x v + diff3 i k) + (ternary s x u + diff3 i j) ≤ _
    rw [Nat.add_assoc,Nat.add_left_comm (diff3 _ _),← Nat.add_assoc,Nat.add_comm]
    cases i <;> rw [near,total,total,mapSum,← Nat.add_assoc (f _) (f _)] <;> apply Nat.add_le_add _ t
    all_goals
      cases j <;> cases k <;>
        first
        | exact Nat.zero_le _
        | exact Nat.add_le_add (top _ (by unfold Block; decide)) (top _ (by unfold Block; decide))
        | exact Nat.le_trans (top _ (by unfold Block; decide)) (Nat.le_add_right _ _)
        | exact Nat.le_trans (top _ (by unfold Block; decide)) (Nat.le_add_left _ _)

/-- A code is a list of centres. Repetitions are allowed. -/
def Covers (s : Shape) (r : Nat) (cs : List (Word s)) : Prop :=
  ∀ x, ∃ u, u ∈ cs ∧ dist s x u ≤ r

private def ball (r d : Nat) := if d ≤ r then 1 else 0
private def hits (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  total cs (fun u => ball r (dist s x u))

private def blocked (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  if hits s r cs x = 1 ∧ total cs (fun u => if dist s x u < r then 1 else 0) = 0
  then 0 else 1

private def extra (s : Shape) (r : Nat) (cs : List (Word s)) (x : Word s) :=
  hits s r cs x - 1

def fee (D r k i : Nat) : Nat := min (k+i) (2 * ((r+i+(r+1)*((D-i)/(r+1)))-D))

private def charge (s : Shape) (r k : Nat) (x u : Word s) :=
  if dist s x u = r then fee (deg s) r k (ternary s x u) else 0

private def test (D r k i : Nat) : Bool :=
  let a := r+i+(r+1)*((D-i)/(r+1))
  decide (fee D r k i ≤ k+i ∧ a < D+(r+1) ∧ fee D r k i + 2*D ≤ 2*a)

def valid (D r k : Nat) := checkTo (test D r k) r

private theorem tariff {D r k i : Nat} (h : valid D r k = true) (hi : i ≤ r) :
    fee D r k i ≤ k+i ∧ ∀ j, D ≤ r+i+(r+1)*j → fee D r k i + 2*D ≤ 2*(r+i+(r+1)*j) := by
  let n := (D-i)/(r+1)
  have H : fee D r k i ≤ k+i ∧ r+i+(r+1)*n < D+(r+1) ∧
      fee D r k i + 2*D ≤ 2*(r+i+(r+1)*n) :=
    of_decide_eq_true (checkElt _ _ _ h hi)
  refine ⟨H.1,fun j hj => Nat.le_trans H.2.2 (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (Nat.mul_le_mul_left (r+1) ?_) _))⟩
  apply Nat.le_of_not_lt
  intro hjn
  have p := Nat.add_le_add_left (Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt hjn)) (r+i)
  rw [Nat.mul_succ,← Nat.add_assoc] at p
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.add_le_add_right hj _) p) H.2.1

private theorem noBall {r d : Nat} (h : r < d) : ball r d = 0 :=
  ite_eq_right (Nat.not_le_of_gt h)

private theorem inBall {r d : Nat} (h : d ≤ r) : ball r d = 1 := ite_eq_left h

private theorem ofBall {r d : Nat} (h : 1 ≤ ball r d) : d ≤ r := by
  apply Nat.le_of_not_lt
  intro e
  rw [noBall e] at h
  exact Nat.not_succ_le_self _ h

variable {s : Shape} {cs : List (Word s)} {r k : Nat}

private theorem positive (h : Covers s r cs) (x : Word s) : 1 ≤ hits s r cs x := by
  obtain ⟨u,hu,g⟩ := h x
  obtain ⟨ds,p⟩ := splitAtMem hu
  unfold hits
  rw [p,inBall g]
  exact Nat.le_add_right _ _

private theorem exactHits (h : Covers s r cs) (x : Word s) :
    extra s r cs x + 1 = hits s r cs x := subBack (positive h x)

/- A boundary centre contributes r+i incident neighbours. Each external
   centre contributes either zero or r+1. -/
private theorem shell (x u : Word s) (d : dist s x u = r) :
    total (near s x) (fun z => ball r (dist s z u)) = r + ternary s x u := by
  have t := radial s x u (ball r)
  dsimp only at t
  rw [d,noBall (Nat.lt_succ_self r),inBall (Nat.le_refl r),inBall (subLe r 1)] at t
  rw [Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_one,
    Nat.add_comm (ternary _ _ _)] at t
  exact t

private theorem outer (x u : Word s) (d : r < dist s x u) :
    ∃ j, total (near s x) (fun z => ball r (dist s z u)) = (r+1)*j := by
  have t := radial s x u (ball r)
  dsimp only at t
  rw [noBall (Nat.lt_trans d (Nat.lt_succ_self _)),noBall d,Nat.mul_zero,Nat.add_zero,
      Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at t
  cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt d) with
  | inl e =>
    refine ⟨1, t.trans ?_⟩
    rw [← e,Nat.succ_sub_one,inBall (Nat.le_refl _)]
  | inr e =>
    refine ⟨0,t.trans ?_⟩
    have a' : r+1 ≤ dist s x u - 1 := minus e
    rw [noBall a',Nat.mul_zero,Nat.mul_zero]

private theorem outside (x : Word s) (e : hits s r cs x = 0) :
    total cs (charge s r k x) = 0 ∧
    ∃ j, total (near s x) (hits s r cs) = (r+1)*j := by
  induction cs with
  | nil =>
    refine ⟨rfl,0,?_⟩
    exact constant (near s x) 0
  | cons u cs ih =>
    change ball r (dist s x u) + hits s r cs x = 0 at e
    have d : r < dist s x u := by
      apply Nat.lt_of_not_ge
      intro h
      rw [inBall h] at e
      exact Nat.not_succ_le_self 0 (Nat.le_of_add_right_le (Nat.le_of_eq e))
    rw [noBall d,Nat.zero_add] at e
    obtain ⟨g,j,q⟩ := ih e
    obtain ⟨l,v⟩ := outer x u d
    constructor
    · rw [total,g,Nat.add_zero,charge,ite_eq_right (Nat.ne_of_gt d)]
    · refine ⟨l+j,?_⟩
      change total (near s x) (fun z => ball r (dist s z u) + hits s r cs z) = _
      rw [addSum,v,q,Nat.mul_add]

private theorem single (h : Covers s r cs) (ok : valid (deg s) r k = true)
    (x : Word s) (one : hits s r cs x = 1) :
    total cs (charge s r k x) ≤ 2 * total (near s x) (extra s r cs) ∧
    (blocked s r cs x = 0 ∨ total cs (charge s r k x) = 0) := by
  obtain ⟨u,hu,hd⟩ := h x
  obtain ⟨ds,g⟩ := splitAtMem hu
  have e : hits s r ds x = 0 := by
    unfold hits at one ⊢
    rw [g,inBall hd,Nat.add_comm] at one
    exact cancelEq (z := 1) one
  obtain ⟨free,j,w⟩ := outside (k := k) x e
  rw [g,free,Nat.add_zero,charge]
  cases Nat.eq_or_lt_of_le hd with
  | inr p =>
    rw [ite_eq_right (Nat.ne_of_lt p)]
    exact ⟨Nat.zero_le _,Or.inr rfl⟩
  | inl p =>
    rw [ite_eq_left p]
    have identity : total (near s x) (extra s r cs) + deg s =
        r + ternary s x u + (r+1)*j := by
      have a' := same (near s x) (fun z => (exactHits h z).trans
        (g (fun c' => ball r (dist s z c'))))
      change total (near s x) (fun z => extra s r cs z + 1) =
        total (near s x) (fun z => ball r (dist s z u) + hits s r ds z) at a'
      rw [addSum,constant,Nat.mul_one,degree,addSum,shell x u p,w] at a'
      exact a'
    have cert := (tariff ok (Nat.le_trans (subset s x u) hd)).2 j
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq identity))
    rw [← identity,Nat.mul_add] at cert
    refine ⟨cancel cert,Or.inl (ite_eq_left ⟨one,?_⟩)⟩
    rw [g,p,ite_eq_right (Nat.lt_irrefl _),Nat.zero_add]
    apply Nat.eq_zero_of_le_zero
    refine Nat.le_trans (m := hits s r ds x) (mono ds ?_) (Nat.le_of_eq e)
    intro v
    cases Nat.lt_or_ge (dist s x v) r with
    | inl f => rw [ite_eq_left f,inBall (Nat.le_of_lt f)]; exact Nat.le_refl _
    | inr f => rw [ite_eq_right (Nat.not_lt_of_ge f)]; exact Nat.zero_le _

private theorem pairCount (x u v : Word s) (hu : dist s x u = r) (hv : dist s x v ≤ r)
    (ds : List (Word s)) (p : ∀ f : Word s → Nat, total cs f = f u + (f v + total ds f)) :
    r + ternary s x u ≤ total (near s x) (blocked s r cs) := by
  have H (z : Word s) (g : Block (dist s z u) (dist s z v) r r) :
      1 ≤ blocked s r cs z := by
    unfold blocked
    apply Nat.le_of_eq
    symm
    apply ite_eq_right
    rintro ⟨h1,h2⟩
    unfold hits at h1
    rw [p] at h1 h2
    cases g with
    | inl a' =>
      rw [ite_eq_left a'] at h2
      exact Nat.not_succ_le_self _ (Nat.le_of_add_right_le (Nat.le_of_eq h2))
    | inr g =>
      cases g with
      | inl b' =>
        rw [ite_eq_left b',Nat.add_comm] at h2
        exact Nat.not_succ_le_self _ (Nat.le_of_add_right_le
          (Nat.le_of_add_right_le (Nat.le_of_eq h2)))
      | inr h' =>
        rw [inBall h'.1,inBall h'.2,← Nat.add_assoc] at h1
        exact Nat.not_succ_le_self 1 (Nat.le_of_add_right_le (Nat.le_of_eq h1))
  cases Nat.eq_or_lt_of_le hv with
  | inl e =>
    conv => lhs; rw [← e]
    apply duo s x u v
    intro z _ g
    rw [hu,e] at g
    exact H z g
  | inr e =>
    conv => lhs; rw [← hu]
    apply duo s x u u
    intro z hz g
    rw [hu] at g
    have w := Nat.le_trans (triangle s x v z)
      (Nat.le_trans (Nat.add_le_add_left hz _) (Nat.succ_le_of_lt e))
    apply H z
    cases g with
    | inl j => exact Or.inl j
    | inr g =>
      cases g with
      | inl j => exact Or.inl j
      | inr a' => exact Or.inr (Or.inr ⟨a'.1,w⟩)

private theorem multi (hr : r ≤ deg s) (ok : valid (deg s) r k = true) (x : Word s)
    (many : 2 ≤ hits s r cs x) :
    total cs (charge s r k x) + 2 * extra s r cs x * r ≤
      2 * extra s r cs x * (k + total (near s x) (blocked s r cs)) := by
  let B := total (near s x) (blocked s r cs)
  have each (u : Word s) (hu : u ∈ cs) (d : dist s x u ≤ r) :
      r ≤ B ∧ (dist s x u = r → r + ternary s x u ≤ B) := by
    obtain ⟨ds,g⟩ := splitAtMem hu
    have l : 1 ≤ hits s r ds x := by
      unfold hits at many
      rw [g,inBall d,Nat.add_comm] at many
      exact Nat.le_of_succ_le_succ many
    obtain ⟨v,hv,hq⟩ := hasTerm l
    obtain ⟨es,w⟩ := splitAtMem hv
    have dv := ofBall hq
    have a' (p : dist s x u = r) : r + ternary s x u ≤ B :=
      pairCount x u v p dv es (fun f => by rw [g,w])
    refine ⟨?_,a'⟩
    cases Nat.eq_or_lt_of_le d with
    | inl p => exact Nat.le_trans (Nat.le_add_right _ _) (a' p)
    | inr p =>
      cases Nat.eq_or_lt_of_le dv with
      | inl q =>
        exact Nat.le_trans (Nat.le_add_right _ _)
          (pairCount x v u q d es (fun f => by rw [g,w,Nat.add_left_comm]))
      | inr q =>
        have rad := radial s x x (ball 1)
        dsimp only at rad
        rw [idDist,Nat.eq_zero_of_le_zero (Nat.le_trans (subset s x x)
          (Nat.le_of_eq (idDist s x))),Nat.zero_add,Nat.zero_mul,Nat.add_zero,Nat.zero_mul,
          Nat.add_zero,inBall (Nat.le_refl 1),Nat.mul_one] at rad
        apply Nat.le_trans hr
        rw [← rad]
        apply mono
        intro z
        cases Nat.lt_or_ge 1 (dist s z x) with
        | inl far => rw [noBall far]; exact Nat.zero_le _
        | inr close =>
          have hu' := Nat.le_trans (triangle s x u z)
            (Nat.le_trans (Nat.add_le_add_left close _) (Nat.succ_le_of_lt p))
          have hv' := Nat.le_trans (triangle s x v z)
            (Nat.le_trans (Nat.add_le_add_left close _) (Nat.succ_le_of_lt q))
          rw [inBall close,blocked,ite_eq_right]
          · exact Nat.le_refl _
          · intro a
            have z1 := a.1
            unfold hits at z1
            rw [g,w,inBall hu',inBall hv',← Nat.add_assoc] at z1
            exact Nat.not_succ_le_self 1 (Nat.le_of_add_right_le (Nat.le_of_eq z1))
  obtain ⟨u,hu,hit⟩ := hasTerm (Nat.le_trans (by decide : 1 ≤ 2) many)
  have hb := (each u hu (ofBall hit)).1
  have hB : r ≤ k+B := Nat.le_trans hb (Nat.le_add_left _ _)
  have L : total cs (charge s r k x) ≤ hits s r cs x * (k+B-r) := by
    unfold hits
    rw [← scaleR]
    apply boundSum
    intro c' hc
    unfold charge
    cases Nat.lt_trichotomy (dist s x c') r with
    | inl p => rw [ite_eq_right (Nat.ne_of_lt p)]; exact Nat.zero_le _
    | inr q =>
      cases q with
      | inr p => rw [ite_eq_right (Nat.ne_of_gt p)]; exact Nat.zero_le _
      | inl p =>
        have d := Nat.le_of_eq p
        rw [ite_eq_left p,inBall d,Nat.one_mul]
        apply minus
        apply Nat.le_trans (Nat.add_le_add_right (tariff ok (Nat.le_trans (subset s x c') d)).1 r)
        rw [Nat.add_assoc,Nat.add_comm _ r]
        exact Nat.add_le_add_left ((each c' hc d).2 p) _
  have e : extra s r cs x + 1 = hits s r cs x := subBack (Nat.le_trans (by decide : 1 ≤ 2) many)
  have ml : hits s r cs x ≤ 2 * extra s r cs x := by
    rw [← e] at many ⊢
    rw [show (2:Nat) = 1+1 from rfl,distrib,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_of_succ_le_succ many) _
  apply Nat.le_trans (Nat.add_le_add_right (Nat.le_trans L (Nat.mul_le_mul_right _ ml)) _)
  rw [← Nat.mul_add,subBack hB]
  exact Nat.le_refl _

private theorem localBound (h : Covers s r cs) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true) (x : Word s) :
    total cs (charge s r k x) + 2 * extra s r cs x * r +
      2 * (blocked s r cs x * total (near s x) (extra s r cs)) ≤
    2 * total (near s x) (extra s r cs) + 2 * extra s r cs x * k +
      2 * (extra s r cs x * total (near s x) (blocked s r cs)) := by
  cases Nat.eq_or_lt_of_le (positive h x) with
  | inl e =>
    obtain ⟨q,g⟩ := single h ok x e.symm
    have z : extra s r cs x = 0 := by unfold extra; rw [← e]
    rw [z,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul,Nat.zero_mul,Nat.mul_zero,
        Nat.add_zero,Nat.add_zero]
    cases g with
    | inl g => rw [g,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; exact q
    | inr g =>
      have b' : blocked s r cs x ≤ 1 := by
        unfold blocked
        split
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      rw [g,Nat.zero_add]
      exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ b')
        (Nat.le_of_eq (Nat.one_mul _)))
  | inr e =>
    have b' : blocked s r cs x = 1 :=
      ite_eq_right (fun t => Nat.ne_of_gt e t.1)
    have p := multi hr ok x e
    rw [Nat.mul_add,assoc 2 _ (total _ _)] at p
    rw [b',Nat.one_mul,Nat.add_comm _ (2 * total (near s x) (extra s r cs)),Nat.add_assoc
      (2 * total (near s x) (extra s r cs))]
    exact Nat.add_le_add_left p _

private theorem countEdges (s : Shape) (f : Word s → Nat) :
    total (points s) (fun x => total (near s x) f) = total (points s) f * deg s := by
  have g := handshake s (fun _ => 1) f
  have hl := same (points s) (g := fun x => total (near s x) f)
    (fun x => Nat.one_mul (total (near s x) f))
  have hr : total (points s) (fun x => f x * total (near s x) (fun _ => 1)) =
      total (points s) (fun x => f x * deg s) :=
    same _ (fun x => by rw [constant,Nat.mul_one,degree])
  exact hl.symm.trans (g.trans (hr.trans (scaleR _ _ f)))

private theorem accounting (h : Covers s r cs) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true) :
    total (points s) (fun x => total cs (charge s r k x)) ≤
      (2 * total (points s) (extra s r cs)) * (deg s + k - r) := by
  have p := mono (points s) (localBound h hr ok)
  rw [addSum,addSum,scaleR,scale,scale,handshake,addSum,addSum,scale,countEdges,scaleR,
      scale,scale] at p
  have z := cancel p
  rw [← assoc,← Nat.mul_add] at z
  apply cancel (z := 2 * total (points s) (extra s r cs) * r)
  rw [← Nat.mul_add,subBack (Nat.le_trans hr (Nat.le_add_right _ _))]
  exact z

/- Eliminate one digit at a time. A branch beyond radius r contributes zero. -/
private def step (r l : Nat) (f : Nat → Nat → Nat) (d i : Nat) :=
  if d ≤ r then f d i + l*f (d+1) (i+(l-1)) else 0

private def mass (r : Nat) : Shape → (Nat → Nat → Nat) → Nat
  | endPt, f => f 0 0
  | two s, f => mass r s (step r 1 f)
  | three s, f => mass r s (step r 2 f)

private theorem stepEq {f : Nat → Nat → Nat} (hf : ∀ d i, r < d → f d i = 0)
    (l d i : Nat) : step r l f d i = f d i + l*f (d+1) (i+(l-1)) := by
  unfold step
  cases Nat.lt_or_ge r d with
  | inl g =>
    rw [ite_eq_right (Nat.not_le_of_gt g),hf _ _ g,hf _ _ (Nat.lt_trans g (Nat.lt_succ_self d))]
    rw [Nat.mul_zero]
  | inr g => rw [ite_eq_left g]

private theorem stepZero (r l : Nat) (f : Nat → Nat → Nat) (d i : Nat) (h : r < d) :
    step r l f d i = 0 := ite_eq_right (Nat.not_le_of_gt h)

private theorem integrate (r : Nat) (s : Shape) (u : Word s)
    (f : Nat → Nat → Nat) (hf : ∀ d i, r < d → f d i = 0) :
    total (points s) (fun x => f (dist s x u) (ternary s x u)) = mass r s f := by
  induction s generalizing f with
  | endPt => rfl
  | two s ih =>
    obtain ⟨i,u⟩ := u
    rw [points,appendSum,mapSum,mapSum,← addSum,mass,← ih u _ (stepZero _ _ _)]
    apply same
    intro x
    rw [stepEq hf,Nat.one_mul]
    cases i
    · rfl
    · exact Nat.add_comm _ _
  | three s ih =>
    obtain ⟨i,u⟩ := u
    rw [points,appendSum,appendSum,mapSum,mapSum,mapSum,← addSum,← addSum,
        mass,← ih u _ (stepZero _ _ _)]
    apply same
    intro x
    rw [stepEq hf,show (2:Nat) = 1+1 from rfl,distrib,Nat.one_mul]
    cases i
    · exact Nat.add_assoc _ _ _
    · rw [Nat.add_comm (f _ _) (f _ _)]; exact Nat.add_assoc _ _ _
    · exact Nat.add_comm _ _

def volume (s : Shape) (r : Nat) := mass r s (fun d _ => ball r d)

def weight (s : Shape) (r k : Nat) :=
  mass r s (fun d i => if d = r then fee (deg s) r k i else 0)

private theorem volumeCount (h : Covers s r cs) :
    total (points s) (extra s r cs) + size s = cs.length * volume s r := by
  have g := same (points s) (exactHits h)
  rw [addSum,constant,Nat.mul_one,pointCount] at g
  rw [g]
  unfold hits
  rw [swap,← constant]
  exact same cs (fun u => integrate r s u (fun d _ => ball r d) (fun _ _ e => noBall e))

private theorem weightCount (s : Shape) (r k : Nat) (cs : List (Word s)) :
    total (points s) (fun x => total cs (charge s r k x)) = cs.length * weight s r k := by
  rw [swap,← constant]
  exact same cs (fun u => integrate r s u
    (fun d i => if d = r then fee (deg s) r k i else 0) (fun _ _ e => ite_eq_right (Nat.ne_of_gt e)))

def factor (s : Shape) (r k : Nat) := 2 * (deg s + k - r)

private theorem combine {M V W C E N : Nat} (p : M*W ≤ (2*E)*C) (g : E+N = M*V) :
    M*W + N*(2*C) ≤ M*(V*(2*C)) := by
  rw [← assoc M V,← g,distrib]
  apply Nat.add_le_add_right
  rw [← assoc E,Nat.mul_comm E 2]
  exact p

/-- Total boundary charges are paid for by the excess multiplicities. -/
theorem excess (hr : r ≤ deg s) (ok : valid (deg s) r k = true) (h : Covers s r cs) :
    cs.length * weight s r k + size s * factor s r k ≤
      cs.length * (volume s r * factor s r k) := by
  have p := accounting h hr ok
  rw [weightCount] at p
  exact combine p (volumeCount h)

private theorem threshold {M X Y Z L : Nat}
    (a : M*X + Z ≤ M*Y) (b : X ≤ Y) (c : L*Y < L*X+Z) : L+1 ≤ M := by
  apply Nat.succ_le_of_lt
  apply Nat.lt_of_not_ge
  intro n
  obtain ⟨d,t⟩ := Nat.le.dest n
  rw [← t,distrib,distrib,Nat.add_right_comm _ _ Z] at c
  exact Nat.not_lt_of_ge (Nat.add_le_add a (Nat.mul_le_mul_left _ b)) c

/-- A strict integer comparison at L excludes every list of length at most L. -/
theorem lower (s : Shape) (r k L : Nat) (hr : r ≤ deg s)
    (ok : valid (deg s) r k = true)
    (hw : weight s r k ≤ volume s r * factor s r k)
    (cut : L * (volume s r * factor s r k) < L * weight s r k + size s * factor s r k)
    (cs : List (Word s)) (h : Covers s r cs) : L+1 ≤ cs.length :=
  threshold (excess hr ok h) hw cut

def binary : Nat → Shape
  | 0 => endPt
  | bits+1 => two (binary bits)

def box : Nat → Nat → Shape
  | 0,bits => binary bits
  | t+1,bits => three (box t bits)

def Bound (t b r m : Nat) : Prop :=
  ∀ cs, Covers (box t b) r cs → m ≤ cs.length

#print axioms excess
#print axioms lower

end Mixed

namespace Uniform

/- A row has a symbol in every column and an integer number of matches
   still needed. The same lower bound must hold for all finite row lists. -/
private def ticks (a b : Nat) := if a=b then 1 else 0
private def indices : Nat → List Nat
  | 0 => []
  | q+1 => q :: indices q

private def sigma (n : Nat) (f : Nat → Nat) := total (indices n) f

private theorem small {x q : Nat} (h : x ∈ indices q) : x < q := by
  induction q with
  | zero => cases h
  | succ q ih =>
    rw [indices] at h
    cases h with
    | head => exact Nat.lt_succ_self _
    | tail _ p => exact Nat.lt_succ_of_lt (ih p)

private theorem sizeRange (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [indices,List.length_cons,ih]

private theorem sumsOne (n k : Nat) : sigma n (fun _ => k) = n*k := by
  rw [sigma,constant,sizeRange]

private theorem unitSum (x q : Nat) (h : x < q) : sigma q (fun j => ticks j x) = 1 := by
  induction q with
  | zero => exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h))
  | succ q ih =>
    rw [sigma,indices,total,Nat.add_comm]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e =>
      subst x
      have u : total (indices q) (fun j => ticks j q) ≤ total (indices q) (fun _ => 0) :=
        boundSum _ _ _ (fun j hj => Nat.le_of_eq (ite_eq_right
          (Nat.ne_of_lt (small hj))))
      rw [constant,Nat.mul_zero] at u
      rw [Nat.eq_zero_of_le_zero u,Nat.zero_add,ticks,ite_eq_left rfl]
    | inr e =>
      change sigma q _ + ticks q x = 1
      rw [ih e,ticks,ite_eq_right (Nat.ne_of_gt e)]

def agreements : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0,_,_ => 0
  | n+1,v,u => ticks (v 0) (u 0) + agreements n (fun i => v (i+1)) (fun i => u (i+1))

private theorem agreeMono (n : Nat) {v w u y : Nat → Nat} (h : ∀ i, v i = u i → w i = y i) :
    agreements n v u ≤ agreements n w y := by
  induction n generalizing v w u y with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [agreements,agreements]
    refine Nat.add_le_add ?_ (ih (fun i => h (i+1)))
    unfold ticks
    cases Nat.decEq (v 0) (u 0) with
    | isTrue e => rw [ite_eq_left e,ite_eq_left (h _ e)]; exact Nat.le_refl _
    | isFalse e => rw [ite_eq_right e]; exact Nat.zero_le _

private theorem agreeNil (n : Nat) {v u : Nat → Nat} (h : ∀ i, v i ≠ u i) :
    agreements n v u = 0 := by
  induction n generalizing v u with
  | zero => rfl
  | succ n ih =>
    rw [agreements,ticks,ite_eq_right (h _),Nat.zero_add]
    exact ih (fun i => h (i+1))

def Universal (q n : Nat) (cs : List α) (u : α → Nat → Nat) (d : α → Nat) :=
  (∀ x i, u x i < q) ∧ ∀ v : Nat → Nat, (∀ i, v i < q) →
    ∃ x, x ∈ cs ∧ d x ≤ agreements n v (u x)

def Score (q n T : Nat) (f : Nat → Nat) : Prop :=
  ∀ {α : Type} (cs : List α) (u : α → Nat → Nat) (d : α → Nat),
    Universal q n cs u d → T ≤ total cs (fun x => f (d x))

def Hard (q n T : Nat) (f : Nat → Nat) : Prop :=
  ∀ {α : Type} (cs : List α) (u : α → Nat → Nat) (d : α → Nat),
    Universal q n cs u d → (∀ x, x ∈ cs → 2 ≤ d x) → T ≤ total cs (fun x => f (d x))

private def avoid (q a x : Nat) := if x=a then q else x
private def compress (q a x : Nat) := if x=q then (if a<q then a else 0) else x

private theorem reduce (q n : Nat) (hq : 0 < q) (cs : List α) (u : α → Nat → Nat)
    (d : α → Nat) (h : Universal (q+1) n cs u d) (x : α) (hx : x ∈ cs) (hd : d x = 1) :
    ∃ ds : List α, (∀ g : α → Nat, total cs g = g x + total ds g) ∧
      ∃ w, Universal q n ds w d := by
  have takeOut : ∃ ds : List α, (∀ g : α → Nat, total cs g = g x + total ds g) ∧
      ∀ y, y ∈ cs → y = x ∨ y ∈ ds := by
    clear h
    induction hx with
    | head ys =>
      refine ⟨ys,fun _ => rfl,?_⟩
      intro y e
      cases e with
      | head => exact Or.inl rfl
      | tail _ g => exact Or.inr g
    | @tail y ys _ ih =>
      obtain ⟨ds,p,z⟩ := ih
      refine ⟨y::ds,fun f => by rw [total,p,total,Nat.add_left_comm],?_⟩
      intro i hi
      cases hi with
      | head => exact Or.inr (.head _)
      | tail _ v =>
        cases z i v with
        | inl e => exact Or.inl e
        | inr e => exact Or.inr (.tail _ e)
  obtain ⟨ds,g,rem⟩ := takeOut
  refine ⟨ds,g,(fun y i => compress q (u x i) (u y i)),?_,?_⟩
  · intro y i
    dsimp only
    unfold compress
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (h.1 y i)) with
    | inl e =>
      rw [ite_eq_left e]
      cases Nat.lt_or_ge (u x i) q with
      | inl a => rw [ite_eq_left a]; exact a
      | inr a => rw [ite_eq_right (Nat.not_lt_of_ge a)]; exact hq
    | inr e => rw [ite_eq_right (Nat.ne_of_lt e)]; exact e
  intro v hv
  let w := fun i => avoid q (u x i) (v i)
  have hw : ∀ i, w i < q+1 := by
    intro i
    unfold w avoid
    split
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hv i)
  obtain ⟨y,hy,he⟩ := h.2 w hw
  cases rem y hy with
  | inl e =>
    subst y
    have zero : ∀ i, w i ≠ u x i := by
      intro i
      unfold w avoid
      split
      · rename_i e
        rw [← e]
        exact Nat.ne_of_gt (hv i)
      · assumption
    rw [agreeNil _ zero,hd] at he
    exact False.elim (Nat.not_succ_le_self 0 he)
  | inr e =>
    refine ⟨y,e,Nat.le_trans he (agreeMono n ?_)⟩
    intro i h'
    change v i = compress q (u x i) (u y i)
    rw [← h']
    unfold w avoid compress
    cases Nat.decEq (v i) (u x i) with
    | isTrue z => rw [ite_eq_left z,ite_eq_left rfl,← z,ite_eq_left (hv i)]
    | isFalse z => rw [ite_eq_right z,ite_eq_right (Nat.ne_of_lt (hv i))]

private theorem findSmall (cs : List α) (d : α → Nat) :
    (∀ x, x ∈ cs → 2 ≤ d x) ∨ ∃ x, x ∈ cs ∧ d x < 2 := by
  induction cs with
  | nil => exact Or.inl (fun _ e => nomatch e)
  | cons u cs ih =>
    cases Nat.lt_or_ge (d u) 2 with
    | inl e => exact Or.inr ⟨u,.head _,e⟩
    | inr e =>
      cases ih with
      | inl h =>
        left
        intro x hx
        cases hx with
        | head => exact e
        | tail _ p => exact h _ p
      | inr h =>
        obtain ⟨x,hx,p⟩ := h
        exact Or.inr ⟨x,.tail _ hx,p⟩

private theorem doneScore (q n : Nat) (f : Nat → Nat) : Score q n 0 f :=
  fun _ _ _ _ => Nat.zero_le _

/-- Avoid all symbols of a row needing one match, or use the two-match case. -/
theorem branch {q n T : Nat} {f : Nat → Nat} (h0 : T ≤ f 0)
    (h1 : q = 0 → T ≤ f 1)
    (child : Score q n (T-f 1) f) (hard : Hard (q+1) n T f) :
    Score (q+1) n T f := by
  intro α cs u d h
  cases findSmall cs d with
  | inl e => exact hard cs u d h e
  | inr e =>
    obtain ⟨x,hx,hd⟩ := e
    obtain ⟨es,g⟩ := splitAtMem hx
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hd) with
    | inr z =>
      rw [g,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ z)]
      exact Nat.le_trans h0 (Nat.le_add_right _ _)
    | inl z =>
      cases Nat.lt_or_ge 0 q with
      | inr p =>
        rw [g,z]
        exact Nat.le_trans (h1 (Nat.eq_zero_of_le_zero p)) (Nat.le_add_right _ _)
      | inl p =>
        obtain ⟨ds,t,w,hw⟩ := reduce q n p cs u d h x hx z
        rw [t,z,Nat.add_comm]
        cases Nat.le_total (f 1) T with
        | inl a =>
          have v := Nat.add_le_add_right (child ds w d hw) (f 1)
          rw [subBack a] at v
          exact v
        | inr a => exact Nat.le_trans a (Nat.le_add_left _ _)

private def next (j k d : Nat) := if j=k then d-1 else d
private def front (j : Nat) (v : Nat → Nat) : Nat → Nat
  | 0 => j
  | i+1 => v i

private theorem fixDigit {q n : Nat} {cs : List α} {u : α → Nat → Nat} {d : α → Nat}
    (h : Universal q (n+1) cs u d) (j : Nat) (hj : j < q) :
    Universal q n cs (fun x i => u x (i+1)) (fun x => next j (u x 0) (d x)) := by
  refine ⟨fun x i => h.1 x _,?_⟩
  intro v hv
  have a : ∀ i, front j v i < q := by
    intro i
    cases i with
    | zero => exact hj
    | succ i => exact hv _
  obtain ⟨x,hx,m⟩ := h.2 _ a
  refine ⟨x,hx,?_⟩
  change d x ≤ ticks j (u x 0) + agreements n v (fun i => u x (i+1)) at m
  change next j (u x 0) (d x) ≤ _
  unfold ticks at m
  unfold next
  cases Nat.decEq j (u x 0) with
  | isFalse e => rw [ite_eq_right e,Nat.zero_add] at m; rw [ite_eq_right e]; exact m
  | isTrue e =>
    rw [ite_eq_left e,Nat.add_comm] at m
    rw [ite_eq_left e]
    cases l : d x with
    | zero => exact Nat.zero_le _
    | succ i => rw [l] at m; exact Nat.le_of_succ_le_succ m

def up (q : Nat) (f : Nat → Nat) (d : Nat) := f (d-1) + q*f d

private theorem oneMove (q a d : Nat) (ha : a < q+1) (f : Nat → Nat) :
    total (indices (q+1)) (fun j => f (next j a d)) = up q f d := by
  have h (j : Nat) :
      f (next j a d) + ticks j a * f d = ticks j a * f (d-1) + f d := by
    unfold next ticks
    cases Nat.decEq j a with
    | isTrue e => rw [ite_eq_left e,ite_eq_left e,Nat.one_mul,Nat.one_mul]
    | isFalse e => rw [ite_eq_right e,ite_eq_right e,Nat.zero_mul,Nat.zero_mul,Nat.zero_add]; rfl
  have t := same (indices (q+1)) h
  rw [addSum,scaleR,addSum,scaleR,constant,sizeRange,Nat.succ_mul] at t
  have l := unitSum _ _ ha
  unfold sigma at l
  rw [l,Nat.one_mul,Nat.one_mul,← Nat.add_assoc] at t
  exact cancelEq t

private theorem liftScore {q n L T : Nat} {g : Nat → Nat} (h : Score (q+1) n T g)
    {cs : List α} {u : α → Nat → Nat} {d : α → Nat}
    (e : Universal (q+1) (n+1) cs u d) (hl : L ≤ (q+1)*T) :
    L ≤ total cs (fun x => up q g (d x)) := by
  have p := boundSum (indices (q+1)) (fun _ => T)
    (fun j => total cs (fun x => g (next j (u x 0) (d x))))
    (fun j hj => h _ _ _ (fixDigit e j (small hj)))
  rw [constant,sizeRange,swap] at p
  apply Nat.le_trans (Nat.le_trans hl p)
  exact Nat.le_of_eq (same cs (fun x => oneMove q (u x 0) (d x) (e.1 _ _) g))

def atCost : List Nat → Nat → Nat
  | [], _ => 0
  | v::_, 0 => v
  | _::vs, i+1 => atCost vs i

private theorem beyond (xs : List Nat) (i : Nat) (h : xs.length ≤ i) : atCost xs i = 0 := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_self _
        (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h))
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

def fits (q : Nat) (f : Nat → Nat) (g : List Nat) :=
  checkTo (fun i => decide (2 ≤ i → up q (atCost g) i ≤ f i)) g.length

/-- Fix one symbol in turn and sum the lower bounds for the remaining columns. -/
theorem push {q n L T : Nat} {f : Nat → Nat} {g : List Nat}
    (h : Score (q+1) n T (atCost g)) (hl : L ≤ (q+1)*T)
    (ok : fits q f g = true) : Hard (q+1) (n+1) L f := by
  intro α cs u d e hd
  apply Nat.le_trans (liftScore h e hl)
  apply boundSum
  intro x hx
  cases Nat.lt_or_ge g.length (d x) with
  | inr le => exact of_decide_eq_true (checkElt _ _ _ ok le) (hd _ hx)
  | inl lt =>
    rw [up,beyond g _ (minus lt),beyond g _ (Nat.le_of_lt lt),Nat.mul_zero]
    exact Nat.zero_le _

private def mark (d : Nat) := if d=2 then 1 else 0

private def bit (n : Nat) := if n=0 then 0 else 1
private theorem dichotomy (n : Nat) : bit n = 0 ∨ bit n = 1 := by
  unfold bit
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bitLe (n : Nat) : bit n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [bit,ite_eq_right (Nat.ne_of_gt (Nat.succ_pos n))]; exact Nat.succ_le_succ (Nat.zero_le _)

private theorem bitPos {n : Nat} (e : 1 ≤ n) : bit n = 1 := ite_eq_right (Nat.ne_of_gt e)

private def line (cs : List α) (d u : α → Nat) (p : Nat) :=
  total cs (fun x => mark (d x) * ticks p (u x))

private def edge (cs : List α) (d u v : α → Nat) (p q : Nat) :=
  bit (total cs (fun x => mark (d x) * ticks p (u x) * ticks q (v x)))

private theorem flipEdge (cs : List α) (d u v : α → Nat) (p q : Nat) :
    edge cs d u v p q = edge cs d v u q p := by
  apply congrArg bit
  apply same
  intro x
  rw [assoc,assoc,Nat.mul_comm (ticks _ _)]

private theorem edgeCount {s : Nat} (cs : List α) (d u v : α → Nat) (p : Nat)
    (hv : ∀ x, v x < s) :
    sigma s (edge cs d u v p) ≤ line cs d u p ∧ sigma s (edge cs d u v p) ≤ s := by
  constructor
  · apply Nat.le_trans (mono (indices s)
      (f := edge cs d u v p) (g := fun q => total cs
        (fun x => mark (d x) * ticks p (u x) * ticks q (v x))) (fun _ => bitLe _))
    rw [swap]
    apply mono
    intro x
    have h := unitSum _ _ (hv x)
    unfold sigma at h
    rw [scale,h,Nat.mul_one]
    exact Nat.le_refl _
  · conv => rhs; rw [← Nat.mul_one s,← sumsOne]
    apply mono
    intro q
    unfold edge
    cases dichotomy _ with
    | inl e => rw [e]; exact Nat.zero_le _
    | inr e => rw [e]; exact Nat.le_refl _

/- If a triple has any edge, the three bills sum to at least six.
   The product term accounts for repeated coverage at the same vertex. -/
private def bill (x y : Nat) := 3*(x+y)-4*x*y

private theorem billSum (s : Nat) (f g : Nat → Nat)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (hg : ∀ x, g x = 0 ∨ g x = 1) :
    sigma s (fun x => sigma s (fun y => bill (f x) (g y))) +
        4*sigma s f*sigma s g = 3*s*(sigma s f+sigma s g) := by
  have each (x y : Nat) : bill (f x) (g y) + 4*f x*g y = 3*(f x+g y) := by
    cases hf x with
    | inl e | inr e =>
      cases hg y with
      | inl l | inr l => rw [e,l]; rfl
  have inner (x : Nat) :
      sigma s (fun y => bill (f x) (g y)) + 4*f x*sigma s g =
        3*(s*f x + sigma s g) := by
    have p := same (indices s) (each x)
    rw [addSum,scale,scale,addSum,constant,sizeRange] at p
    exact p
  have q := same (indices s) inner
  rw [addSum,scaleR,scale,scale,addSum,scale,constant,sizeRange,← Nat.mul_add,← assoc] at q
  exact q

def vertex (s l b t : Nat) :=
  checkTo (fun a => checkTo (fun c =>
    decide (l*(3*s*(a+c)) ≤ l*(4*a*c) + (2*b*(if a ≤ c then c else a)+t))) s) s

private theorem priceVertex {s l b t : Nat} (ok : vertex s l b t = true)
    (cs : List α) (d u v w : α → Nat) (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) (p : Nat) :
    l*sigma s (fun q => sigma s (fun r =>
      bill (edge cs d u v p q) (edge cs d u w p r))) ≤ 2*b*line cs d u p + t := by
  let a := sigma s (edge cs d u v p)
  let c := sigma s (edge cs d u w p)
  obtain ⟨a1,a2⟩ := edgeCount cs d u v p hv
  obtain ⟨c1,c2⟩ := edgeCount cs d u w p hw
  unfold vertex at ok
  have row := checkElt _ _ _ ok a2
  have e : l*(3*s*(a+c)) ≤ l*(4*a*c) + (2*b*(if a ≤ c then c else a)+t) :=
    of_decide_eq_true (checkElt _ _ _ row c2)
  have m : (if a ≤ c then c else a) ≤ line cs d u p := by
    split
    · exact c1
    · exact a1
  have g := billSum s (edge cs d u v p) (edge cs d u w p)
    (fun _ => dichotomy _) (fun _ => dichotomy _)
  have h := Nat.le_trans e (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ m) _) _)
  apply cancel (z := l*(4*a*c))
  rw [Nat.add_comm (2*b*_+t),← Nat.mul_add,g]
  exact h

private def cube (s : Nat) (f : Nat → Nat → Nat → Nat) :=
  sigma s (fun p => sigma s (fun q => sigma s (f p q)))

private theorem cycleSum (s : Nat) (f : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => f q r p) = cube s f := by
  unfold cube sigma
  rw [swap]
  apply same
  intro q
  exact swap _ _ (fun p r => f q r p)

private theorem cubeAdd (s : Nat) (f g : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => f p q r + g p q r) = cube s f + cube s g := by
  unfold cube sigma
  rw [← addSum]
  apply same
  intro p
  rw [← addSum]
  exact same _ (fun q => addSum _ _ _)

private theorem cubeMul (s k : Nat) (f : Nat → Nat → Nat → Nat) :
    cube s (fun p q r => k * f p q r) = k * cube s f := by
  unfold cube sigma
  rw [← scale]
  apply same
  intro p
  rw [← scale]
  exact same _ (fun q => scale _ _ _)

private theorem cubeK (s k : Nat) : cube s (fun _ _ _ => k) = s*(s*(s*k)) := by
  unfold cube sigma
  conv => rhs; rw [← sizeRange s]
  rw [← constant,← constant,← constant]

private def tax (cs : List α) (d u v w : α → Nat) (p q r : Nat) :=
  bill (edge cs d u v p q) (edge cs d u w p r)

private theorem taxSum {s l b t : Nat} (ok : vertex s l b t = true)
    (cs : List α) (d u v w : α → Nat) (hu : ∀ x, u x < s)
    (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) :
    l*cube s (tax cs d u v w) ≤ 2*b*total cs (fun x => mark (d x)) + s*t := by
  have h := mono (indices s) (priceVertex ok cs d u v w hv hw)
  rw [scale,addSum,scale,constant,sizeRange] at h
  have sum : total (indices s) (line cs d u) = total cs (fun x => mark (d x)) := by
    unfold line
    rw [swap]
    apply same
    intro x
    rw [scale]
    exact (congrArg (_ * ·) (unitSum (u x) s (hu x))).trans (Nat.mul_one _)
  rw [sum] at h
  exact h

private def loose (f : Nat → Nat) (d : Nat) := if d=2 then 0 else f d
private def spot (cs : List α) (d u v w : α → Nat) (f : Nat → Nat) (p q r : Nat) :=
  total cs (fun x => loose f (d x) * ticks p (u x) * ticks q (v x) * ticks r (w x))

private theorem massSpot {s : Nat} (cs : List α) (d u v w : α → Nat) (f : Nat → Nat)
    (hu : ∀ x, u x < s) (hv : ∀ x, v x < s) (hw : ∀ x, w x < s) :
    cube s (spot cs d u v w f) = total cs (fun x => loose f (d x)) := by
  unfold cube sigma spot
  have lineSum (j k : Nat) (h : j < s) :
      total (indices s) (fun i => k*ticks i j) = k := by
    rw [scale]
    exact (congrArg (k * ·) (unitSum _ _ h)).trans (Nat.mul_one _)
  have inner (p q : Nat) :
      total (indices s) (fun r => spot cs d u v w f p q r) =
        total cs (fun x => loose f (d x)*ticks p (u x)*ticks q (v x)) := by
    unfold spot
    rw [swap]
    exact same cs (fun x => lineSum _ _ (hw x))
  have mid (p : Nat) :
      total (indices s) (fun q => total (indices s) (fun r => spot cs d u v w f p q r)) =
        total cs (fun x => loose f (d x)*ticks p (u x)) := by
    rw [same (indices s) (inner p),swap]
    exact same cs (fun x => lineSum _ _ (hv x))
  exact (same _ mid).trans ((swap _ _ _).trans (same cs (fun x => lineSum _ _ (hu x))))

private theorem matchEdge {cs : List α} {d u v : α → Nat} {p q : Nat}
    (x : α) (hx : x ∈ cs) (hd : d x = 2) (a : ticks p (u x) = 1) (b : ticks q (v x) = 1) :
    edge cs d u v p q = 1 := by
  obtain ⟨ds,g⟩ := splitAtMem hx
  apply bitPos
  rw [g,a,b,mark,ite_eq_left hd,Nat.mul_one,Nat.mul_one]
  exact Nat.le_add_right _ _

private theorem triangleBill {a b c : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (e : a = 1 ∨ b = 1 ∨ c = 1) : 6 ≤ bill a c + bill b a + bill c b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  · rcases e with h|h|h <;> contradiction
  all_goals decide

private theorem tickCases (x y : Nat) : ticks x y = 0 ∨ ticks x y = 1 := by
  unfold ticks
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem chooseTwo {a b c : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (h : 2 ≤ a+(b+c)) :
    (a = 1 ∧ b = 1) ∨ (b = 1 ∧ c = 1) ∨ (c = 1 ∧ a = 1) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | decide | exact False.elim ((by decide : ¬ 2 ≤ 0+0) h) |
      exact False.elim ((by decide : ¬ 2 ≤ 1) h)

private theorem chooseThree {a b c n : Nat} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) (m : 3 ≤ n) (h : n ≤ a+(b+c)) :
    n = 3 ∧ a = 1 ∧ b = 1 ∧ c = 1 := by
  have l := Nat.le_trans m h
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    first | exact ⟨Nat.le_antisymm h m,rfl,rfl,rfl⟩ |
      exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans l (by decide)))

private theorem perTriple {s l : Nat} {cs : List α} {d : α → Nat} {f : Nat → Nat}
    {u : α → Nat → Nat} (h : Universal s 3 cs u d) (hd : ∀ x, x ∈ cs → 2 ≤ d x)
    (hl : l ≤ f 3) {p q r : Nat} (hp : p < s) (hq : q < s) (hr : r < s) :
    let a := fun x => u x 0
    let b := fun x => u x 1
    let c := fun x => u x 2
    l*6 ≤ 6 * spot cs d a b c f p q r +
      l*(tax cs d a b c p q r + tax cs d b c a q r p + tax cs d c a b r p q) := by
  intro a b c
  have bound : ∀ i, front p (front q (fun _ => r)) i < s := by
    intro i
    cases i with
    | zero => exact hp
    | succ i => cases i with
      | zero => exact hq
      | succ i => exact hr
  obtain ⟨x,hx,g⟩ := h.2 _ bound
  change d x ≤ ticks p (a x) + (ticks q (b x) + (ticks r (c x)+0)) at g
  rw [Nat.add_zero] at g
  cases Nat.eq_or_lt_of_le (hd x hx) with
  | inl e =>
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    apply Nat.mul_le_mul_left
    unfold tax
    rw [flipEdge cs d a c,flipEdge cs d b a,flipEdge cs d c b]
    apply triangleBill (dichotomy _) (dichotomy _) (dichotomy _)
    have y := chooseTwo (tickCases _ _) (tickCases _ _) (tickCases _ _) (Nat.le_trans (hd _ hx) g)
    rcases y with y | y | y
    · exact Or.inl (matchEdge x hx e.symm y.1 y.2)
    · exact Or.inr (Or.inl (matchEdge x hx e.symm y.1 y.2))
    · exact Or.inr (Or.inr (matchEdge x hx e.symm y.1 y.2))
  | inr e =>
    obtain ⟨z,ha,hb,hc⟩ := chooseThree (tickCases _ _) (tickCases _ _) (tickCases _ _) e g
    rw [Nat.mul_comm l 6]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    obtain ⟨ds,w⟩ := splitAtMem hx
    unfold spot
    rw [w,ha,hb,hc,Nat.mul_one,Nat.mul_one,Nat.mul_one,loose,z,ite_eq_right (by decide : 3 ≠ 2)]
    exact Nat.le_trans hl (Nat.le_add_right _ _)

private theorem priceTotal (d : α → Nat) (cs : List α) (f : Nat → Nat) :
    total cs (fun x => f (d x)) =
    total cs (fun x => loose f (d x)) + f 2 * total cs (fun x => mark (d x)) := by
  rw [← scale,← addSum]
  apply same
  intro x
  unfold loose mark
  cases Nat.decEq (d x) 2 with
  | isTrue g => rw [g,ite_eq_left rfl,ite_eq_left rfl,Nat.zero_add,Nat.mul_one]
  | isFalse g => rw [ite_eq_right g,ite_eq_right g,Nat.mul_zero]; rfl

private theorem combineTax {P T s l b t B : Nat}
    (floor : 2*T + s*t ≤ 2*l*s*s*s)
    (h : s*(s*(s*(l*6))) ≤ 6*P + (2*b*B+s*t + (2*b*B+s*t) + (2*b*B+s*t))) :
    T ≤ P + b*B := by
  have x := Nat.mul_le_mul_left 3 floor
  have z : 3*(2*l*s*s*s) = s*(s*(s*(l*6))) := by
    rw [show (6:Nat) = 3*2 from rfl]
    arrange
  rw [z] at x
  have v : 6*P + (2*b*B+s*t + (2*b*B+s*t) + (2*b*B+s*t)) =
      6*(P+b*B)+3*(s*t) := by
    rw [show (6:Nat) = (1+1+1)*2 from rfl,show (3:Nat)=1+1+1 from rfl]
    arrange
  rw [v] at h
  have g := Nat.le_trans x h
  rw [Nat.mul_add,← assoc 3 2] at g
  exact Nat.le_of_mul_le_mul_left (c := 6) (cancel g) (by decide)

/-- Charge each covered triple to a single row or to its three vertices. -/
theorem three {s T l t : Nat} {f : Nat → Nat}
    (hl : l ≤ f 3) (floor : 2*T+s*t ≤ 2*l*s*s*s)
    (ok : vertex s l (f 2) t = true) : Hard s 3 T f := by
  intro α cs u d h hd
  let a := fun x => u x 0
  let b := fun x => u x 1
  let c := fun x => u x 2
  let Y := spot cs d a b c f
  let A := tax cs d a b c
  let B := tax cs d b c a
  let C := tax cs d c a b
  have g : cube s (fun _ _ _ => l*6) ≤ cube s (fun p q r =>
      6*Y p q r + l*(A p q r + B q r p + C r p q)) := by
    apply boundSum
    intro p hp
    apply boundSum
    intro q hq
    apply boundSum
    intro r hr
    exact perTriple h hd hl (small hp) (small hq) (small hr)
  have ha : ∀ x, a x < s := fun x => h.1 _ _
  have hb : ∀ x, b x < s := fun x => h.1 _ _
  have hc : ∀ x, c x < s := fun x => h.1 _ _
  have cc : cube s (fun p q r => C r p q) = cube s C :=
    (cycleSum s (fun p q r => C q r p)).trans (cycleSum s C)
  rw [cubeK,cubeAdd,cubeMul,cubeMul,cubeAdd,cubeAdd,cycleSum s B,cc,Nat.mul_add,
    Nat.mul_add l,massSpot cs d a b c f ha hb hc] at g
  rw [priceTotal]
  apply combineTax floor
  exact Nat.le_trans g (Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add (taxSum ok cs d _ _ _ ha hb hc) (taxSum ok cs d _ _ _ hb hc ha))
    (taxSum ok cs d _ _ _ hc ha hb)) _)

def rolled (q : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0 => f
  | p+1 => up q (rolled q f p)

private theorem extend {q n T : Nat} {f : Nat → Nat} (h : Score (q+1) n T f) (p : Nat) :
    Score (q+1) (n+p) ((q+1)^p*T) (rolled q f p) := by
  induction p with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; exact h
  | succ p ih =>
    intro α cs u d g
    rw [Nat.pow_succ,Nat.mul_comm _ (q+1),assoc]
    exact liftScore ih g (Nat.le_refl _)

/-- Only the first n symbols of each sequence enter the covering condition. -/
def Word (q : Nat) := {x : Nat → Nat // ∀ i, x i < q}

def Covers (q n r : Nat) (cs : List (Word q)) :=
  ∀ v : Nat → Nat, (∀ i, v i < q) → ∃ x, x ∈ cs ∧ n-r ≤ agreements n v x.val

def Bound (q n r m : Nat) := ∀ cs, Covers q n r cs → m ≤ cs.length

/-- Restore the remaining prefix by summing over its symbols. -/
theorem finalBound {q n r p T M : Nat} {f : Nat → Nat} (h : Score (q+1) n T f)
    (cut : M*rolled q f p (n+p-r) < (q+1)^p*T) :
    Bound (q+1) (n+p) r (M+1) := by
  intro cs hh
  have e := extend h p cs (fun x => x.val) (fun _ => n+p-r) ⟨fun x => x.property,hh⟩
  rw [constant] at e
  exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun l =>
    Nat.not_lt_of_ge (Nat.le_trans e (Nat.mul_le_mul_right _ l)) cut))

#print axioms branch
#print axioms push
#print axioms three
#print axioms finalBound

