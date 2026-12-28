import Init

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Sphere
noncomputable section

structure Quad where
  a : Int
  b : Int
  deriving DecidableEq

def plus (x y : Quad) : Quad := ⟨x.a+y.a, x.b+y.b⟩
def times (x y : Quad) : Quad := ⟨x.a*y.a+x.b*y.b, x.a*y.b+x.b*(y.a+y.b)⟩

structure Root where
  a : Quad
  b : Quad
  c : Quad
  d : Quad

def prod (x y : Root) : Quad :=
  plus (plus (times x.a y.a) (times x.b y.b)) (plus (times x.c y.c) (times x.d y.d))

def spectrum : List Quad :=
  [⟨-4,0⟩,⟨0,-2⟩,⟨-2,0⟩,⟨2,-2⟩,⟨0,0⟩,⟨-2,2⟩,⟨2,0⟩,⟨0,2⟩,⟨4,0⟩]

def cls (x y : Root) : Nat := spectrum.findIdx (fun z => decide (prod x y = z))

structure Row where
  root : Root
  a : List Int
  b : List Int
  c : List Int
  d : List Int
  e : List Int

def gram (w x y : List Int) : Int :=
  List.rec (motive := fun _ => List Int → List Int → Int) (fun _ _ => 0)
    (fun a _ g u v => match u, v with
      | b::bs, c::cs => a*(b*c) + g bs cs
      | _, _ => a*(u.headD 0 * v.headD 0) + g u.tail v.tail) w x y

structure Five where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

def kernels : List Five :=
  [⟨-1000,1500,-4,5,-6⟩,⟨-809,809,-1,0,1⟩,⟨-500,0,1,-1,0⟩,
   ⟨-309,-309,1,0,-1⟩,⟨0,-500,0,1,0⟩,⟨309,-309,-1,0,1⟩,
   ⟨500,0,-1,-1,0⟩,⟨809,809,1,0,-1⟩,⟨1000,1500,4,5,6⟩]

def kernel (i : Nat) := kernels.getD i ⟨0,0,0,0,0⟩


variable {α : Type}

def mass (l : List α) (f : α → Int) : Int := (l.map f).sum
def total (l : List α) (f : α → α → Int) := mass l (fun x => mass l (f x))

theorem addMass (l : List α) (f g : α → Int) :
    mass l (fun x => f x + g x) = mass l f + mass l g := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    omega

theorem mulMass (l : List α) (b : Int) (f : α → Int) :
    mass l (fun x => b * f x) = b * mass l f := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Int.mul_add]

theorem constMass (l : List α) (b : Int) :
    mass l (fun _ => b) = (l.length : Int) * b := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    simp only [mass, List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add] at ih ⊢
    rw [ih]
    grind

theorem leMass (l : List α) (f g : α → Int) (h : ∀ x, f x ≤ g x) :
    mass l f ≤ mass l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons x l ih =>
    simp only [mass, List.map_cons, List.sum_cons]
    exact Int.add_le_add (h x) ih

theorem leTotal (l : List α) (f g : α → α → Int) (h : ∀ x y, f x y ≤ g x y) :
    total l f ≤ total l g := leMass _ _ _ fun x => leMass _ _ _ (h x)

theorem addTotal (l : List α) (f g : α → α → Int) :
    total l (fun x y => f x y + g x y) = total l f + total l g := by
  simp only [total, addMass]

theorem mulTotal (l : List α) (b : Int) (f : α → α → Int) :
    total l (fun x y => b * f x y) = b * total l f := by
  simp only [total, mulMass]

theorem constTotal (l : List α) (b : Int) :
    total l (fun _ _ => b) = (l.length : Int) * (l.length * b) := by
  simp only [total, constMass]

theorem squareTotal (l : List α) (f : α → Int) :
    0 ≤ total l (fun x y => f x * f y) := by
  simp only [total, mulMass]
  conv => rhs; arg 2; ext x; rw [Int.mul_comm]
  rw [mulMass]
  by_cases h : 0 ≤ mass l f
  · exact Int.mul_nonneg h h
  · have g : mass l f ≤ 0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos g g

theorem gram_cons (a : Int) (w x y : List Int) :
    gram (a::w) x y = a * (x.headD 0 * y.headD 0) + gram w x.tail y.tail := by
  cases x <;> cases y <;> rfl

theorem gramPositive (l : List α) (s : α → Int) (w : List Int)
    (hw : w.all (fun a => decide (0 ≤ a)) = true) (v : α → List Int) :
    0 ≤ total l (fun x y => s x * s y * gram w (v x) (v y)) := by
  induction w generalizing v with
  | nil =>
    change 0 ≤ total l (fun x y => s x * s y * 0)
    simp only [Int.mul_zero, constTotal, Int.le_refl]
  | cons a w ih =>
    have hv := Bool.and_eq_true_iff.mp hw
    have ha : 0 ≤ a := of_decide_eq_true hv.1
    let f := fun x => s x * (v x).headD 0
    have eq : (fun x y => s x * s y * gram (a::w) (v x) (v y)) =
        (fun x y => a * (f x * f y) + s x * s y * gram w (v x).tail (v y).tail) := by
      funext x y
      rw [gram_cons]
      unfold f
      grind
    rw [eq, addTotal, mulTotal]
    exact Int.add_nonneg (Int.mul_nonneg ha (squareTotal l f)) (ih hv.2 (fun x => (v x).tail))

theorem psd (l : List α) (s : α → Int) (w : List Int) (v : α → List Int)
    (d : Int) (key : α → α → Int)
    (hw : w.all (fun a => decide (0 ≤ a)) = true)
    (hd : 0 < d) (h : ∀ x y, gram w (v x) (v y) = d * key x y) :
    0 ≤ total l (fun x y => s x * s y * key x y) := by
  have eq : (fun x y => s x * s y * gram w (v x) (v y)) =
      (fun x y => d * (s x * s y * key x y)) := by
    funext x y
    rw [h]
    grind
  have g := gramPositive l s w hw v
  rw [eq, mulTotal] at g
  apply Int.le_of_mul_le_mul_left _ hd
  rwa [Int.mul_zero]
