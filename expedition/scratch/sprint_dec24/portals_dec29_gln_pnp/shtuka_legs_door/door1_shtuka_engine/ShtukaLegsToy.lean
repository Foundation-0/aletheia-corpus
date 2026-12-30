import Init

/-! Finite fragments only. Clear common denominators in degrees and volumes.
    A support is a coordinate of a two-bit sample. Rank is counted in quarters. -/
namespace DoorOne

abbrev WorldToy := Bool → Bool → Bool

namespace WorldToy

def On (s : Bool) (x : WorldToy) : Prop :=
  ∃ f : Bool → Bool, x = fun i j => f (if s then i else j)

def tens (x y : WorldToy) : WorldToy := fun i j => x i j && y i j
def join (x y : WorldToy) : WorldToy := fun i j => x i j || y i j
def unit : WorldToy := fun _ _ => true

def count (x : WorldToy) : Nat :=
  (x false false).toNat + (x false true).toNat +
  (x true false).toNat + (x true true).toNat

theorem valuation (x y : WorldToy) :
    count (join x y) + count (tens x y) = count x + count y := by
  have bit (i j : Bool) :
      (x i j || y i j).toNat + (x i j && y i j).toNat =
      (x i j).toNat + (y i j).toNat := by
    cases x i j <;> cases y i j <;> decide
  unfold count join tens
  have := bit false false
  have := bit false true
  have := bit true false
  have := bit true true
  omega

theorem assoc (x y z : WorldToy) : tens (tens x y) z = tens x (tens y z) := by
  funext i j
  exact Bool.and_assoc _ _ _

theorem symmetry (x y : WorldToy) : tens x y = tens y x := by
  funext i j
  exact Bool.and_comm _ _

theorem unit_right (x : WorldToy) : tens x unit = x := by
  funext i j
  simp [tens, unit]

theorem disjoint_rank {s : Bool} {x y : WorldToy} (hx : On s x) (hy : On (!s) y) :
    4 * count (tens x y) = count x * count y := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  cases s <;> simp [count, tens] <;>
    cases f false <;> cases f true <;> cases g false <;> cases g true <;> decide

theorem reused_site :
    let x : WorldToy := fun i _ => i
    4 * count (tens x x) ≠ count x * count x := by decide

/-- Packing every arity would require numerator k with n*k = N at each n.
    The single test n = N + 1 rules out a fixed positive denominator. -/
theorem no_uniform_grid (N : Nat) (hp : 0 < N) :
    ¬ (∀ n : Nat, 0 < n → ∃ k : Nat, n * k = N) := by
  intro pack
  obtain ⟨k, e⟩ := pack (N+1) (by omega)
  cases k with
  | zero => simp at e; omega
  | succ k => rw [Nat.mul_succ] at e; omega

end WorldToy

/-! A finite coordinate-selection argument for the mean rigidity property.
    First restrict to maximizers of one coordinate, then recurse. -/
section Extreme

variable {α : Type}

private theorem peak (f : α → Int) (xs : List α) (h : xs ≠ []) :
    ∃ b ∈ xs, ∀ y ∈ xs, f y ≤ f b := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases empty : xs = []
    · subst xs
      exact ⟨a, by simp, by simp⟩
    obtain ⟨b, hb, high⟩ := ih empty
    by_cases le : f a ≤ f b
    · refine ⟨b, by simp [hb], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact le
      · exact high _ m
    · refine ⟨a, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact Int.le_refl _
      · have := high y m
        omega

private theorem tight (f : α → Int) (ys : List α) (h : ∀ y ∈ ys, f y ≤ 0) :
    (ys.map f).sum ≤ 0 ∧ (0 ≤ (ys.map f).sum → ∀ y ∈ ys, f y = 0) := by
  induction ys with
  | nil => simp
  | cons a ys ih =>
    have ha := h a (by simp)
    obtain ⟨le, eq⟩ := ih fun y m => h y (by simp [m])
    rw [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    intro pos y m
    rcases List.mem_cons.mp m with rfl | m'
    · omega
    · exact eq (by omega) _ m'

def Dominates (fs : List (α → Int)) (x : α) (ys : List α) : Prop :=
  ∀ f ∈ fs, 0 ≤ (ys.map fun y => f y - f x).sum

theorem exists_extreme (fs : List (α → Int)) (xs : List α) (hne : xs ≠ []) :
    ∃ x ∈ xs, ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → Dominates fs x ys →
      ∀ y ∈ ys, ∀ f ∈ fs, f y = f x := by
  induction fs generalizing xs with
  | nil =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
    exact ⟨x, hx, by simp⟩
  | cons f fs ih =>
    obtain ⟨b, mem, high⟩ := peak f xs hne
    let face := xs.filter fun y => decide (f y = f b)
    have onFace (y) : y ∈ face ↔ y ∈ xs ∧ f y = f b := by simp [face]
    obtain ⟨x, mx, rigid⟩ := ih face (List.ne_nil_of_mem ((onFace b).mpr ⟨mem, rfl⟩))
    obtain ⟨mxs, fx⟩ := (onFace x).mp mx
    refine ⟨x, mxs, ?_⟩
    intro ys sub dom
    have first (y) (m : y ∈ ys) : f y = f x := by
      have bound (z) (mz : z ∈ ys) : f z - f x ≤ 0 := by
        have := high z (sub z mz)
        omega
      have := (tight (fun z => f z - f x) ys bound).2 (dom f (by simp)) y m
      omega
    have rest := rigid ys (fun y m => (onFace y).mpr ⟨sub y m, (first y m).trans fx⟩)
      (fun g mg => dom g (List.mem_cons_of_mem _ mg))
    intro y m g mg
    rcases List.mem_cons.mp mg with rfl | mg'
    · exact first y m
    · exact rest y m g mg'

def Rigid (fs : List (α → Int)) (xs : List α) (x : α) : Prop :=
  ∀ ys : List α, (∀ y ∈ ys, y ∈ xs) → Dominates fs x ys →
    ∀ y ∈ ys, ∀ f ∈ fs, f y = f x

/-- Freeze the short coordinates at their first-stage values. Domination
    on all coordinates forces every member of a family into this fibre. -/
theorem two_stage (short full : List (α → Int)) (xs : List α) (hne : xs ≠ [])
    (incl : ∀ f ∈ short, f ∈ full) :
    ∃ x ∈ xs, Rigid short xs x ∧ Rigid full xs x := by
  obtain ⟨a, ma, first⟩ := exists_extreme short xs hne
  let fibre := xs.filter fun y => short.all fun f => decide (f y = f a)
  have spec (y) : y ∈ fibre ↔ y ∈ xs ∧ ∀ f ∈ short, f y = f a := by
    simp [fibre, List.all_eq_true]
  have ma' := (spec a).mpr ⟨ma, fun _ _ => rfl⟩
  obtain ⟨x, mx, second⟩ := exists_extreme full fibre (List.ne_nil_of_mem ma')
  obtain ⟨mxs, same⟩ := (spec x).mp mx
  have rigid : Rigid short xs x := by
    intro ys sub dom y my f mf
    have dom' : Dominates short a ys := by
      intro g mg
      rw [← same g mg]
      exact dom g mg
    exact (first ys sub dom' y my f mf).trans (same f mf).symm
  refine ⟨x, mxs, rigid, ?_⟩
  intro ys sub dom
  have dom' : Dominates short x ys := fun f mf => dom f (incl f mf)
  apply second ys _ dom
  intro y my
  exact (spec y).mpr ⟨sub y my, fun f mf =>
    (rigid ys sub dom' y my f mf).trans (same f mf)⟩

end Extreme

/-- The complement squeeze after the sharp total has been attained.
    Normalized submodularity implies 'split'. The weaker triangle on
    complementary sets suffices. No monotonicity assumption is needed. -/
theorem submodular_extreme_modular_step (z c total a b : Int)
    (split : total ≤ z + c) (capZ : z ≤ a) (capC : c ≤ b) (long : a + b ≤ total) :
    z = a ∧ c = b ∧ z + c = total := by
  omega

theorem finite_cap_saturation {α : Type} (δ cap : α → Int) (compl : α → α) (u : α)
    (add : ∀ z, cap z + cap (compl z) = cap u) (upper : ∀ z, δ z ≤ cap z)
    (long : cap u ≤ δ u) (split : ∀ z, δ u ≤ δ z + δ (compl z)) :
    ∀ z, δ z = cap z ∧ δ z + δ (compl z) = δ u := by
  intro z
  have h := submodular_extreme_modular_step _ _ _ _ _
    (split z) (upper z) (upper (compl z)) (by rw [add]; exact long)
  exact ⟨h.1, h.2.2⟩

/-- Three integer displacements, one at each edge of a directed triangle. -/
structure LegMod where
  first : Int
  second : Int
  third : Int

namespace LegMod

def degree (x : LegMod) := x.first + x.second + x.third
def Balanced (x : LegMod) := x.degree = 0
def modify (x d : LegMod) : LegMod :=
  ⟨x.first + d.first, x.second + d.second, x.third + d.third⟩

theorem balance (x d : LegMod) : (x.modify d).degree = x.degree ↔ d.Balanced := by
  unfold Balanced degree modify
  dsimp
  omega

theorem commute (x d e : LegMod) : (x.modify d).modify e = (x.modify e).modify d := by
  simp [modify, Int.add_comm, Int.add_left_comm]

/-- With denominators cleared, b represents the dilated endpoint t*a.
    Crossing a cut means that the strict lower-cut indicators disagree. -/
theorem window (a b μ : Int) (ab : a ≤ b) :
    decide (b < μ) ≠ decide (a < μ) ↔ a < μ ∧ μ ≤ b := by
  by_cases ha : a < μ <;> by_cases hb : b < μ <;> simp [ha, hb] <;> omega

/-- For order-one jets let u, v be first-level dimensions and w their
    intersection dimension. The multiplicities at +1 and -1 are v-w and u-w. -/
def jump (u v w : Int) : Int := (v - w) - (u - w)

def closedChain (u v w : Int) : LegMod :=
  ⟨jump 0 u 0, jump u v w, jump v 0 0⟩

theorem closed_balance (u v w : Int) : (closedChain u v w).Balanced := by
  simp only [Balanced, degree, closedChain, jump]
  omega

theorem line_change : closedChain 1 1 0 = ⟨1, 0, -1⟩ := by rfl

end LegMod

namespace Cover

abbrev Matrix := Fin 3 → Fin 3 → Int

def comp (x y : Matrix) : Matrix := fun i j =>
  x i 0 * y 0 j + x i 1 * y 1 j + x i 2 * y 2 j

def edge (a : Int) : Matrix := fun i j =>
  if ((i.val : Int) + a) % 3 = j.val then 1 else 0

def step (a : Int) : Matrix := fun i j => 2 + 3 * edge a i j

def lap (x : Matrix) : Matrix := comp (comp x (step 0)) (step (-1))

def hits (x : Matrix) := x 0 0 + x 1 1 + x 2 2
def frobHits (x : Matrix) := x 0 1 + x 1 2 + x 2 0
def slack (x : Matrix) := 9^3 + 2 * 3^3 - hits (lap x)

def imbalance : Matrix := fun i j => step 1 i j - edge 2 i j + edge 1 i j
def duplicate : Matrix := fun i j => step 1 i j + edge 1 i j
def twist : Matrix := fun i j =>
  step 1 i j - edge 2 i j + edge 1 (if i = 0 then 1 else if i = 1 then 0 else 2) j

theorem witness :
    LegMod.Balanced ⟨1, 0, -1⟩ ∧ hits (lap (step 1)) = 783 ∧
    slack (step 1) = 0 ∧ 9^3 + 2 * 3^3 - frobHits (lap (step 1)) = 81 := by
  unfold LegMod.Balanced
  decide

theorem planted_faults :
    slack imbalance = -27 ∧ slack duplicate = -99 ∧ slack twist = -9 ∧
    slack imbalance < 0 ∧ slack duplicate < 0 ∧ slack twist < 0 := by
  decide

end Cover
end DoorOne
