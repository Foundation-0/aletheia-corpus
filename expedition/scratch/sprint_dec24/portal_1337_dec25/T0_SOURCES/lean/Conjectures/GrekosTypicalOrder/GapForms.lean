import Conjectures.GrekosTypicalOrder.Generic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The formal model of the gap labels (`gap.md`, "The finite set")

The labels of the construction are affine forms in the formal variables `n`, `s_p`, `z`, `t_i`,
`u_y` with integer coefficients.  `Form` is the group of such forms; an equality between sums of
labels holds for the generic realization if and only if it holds in `Form`
(`generic_exists`).  Here we set up the forms and compute the coefficient data used in
`finite.md`.
-/

namespace GrekosTypicalOrder

noncomputable section

namespace GapForms

/-- The formal variables. `u a` is the free half of the mate pair of the element `a ∈ D`. -/
inductive Var
  | n
  | s (p : ℕ)
  | z
  | t (i : ℕ)
  | u (a : ℕ ⊕ ℕ)
  deriving DecidableEq

/-- Affine forms: coefficients of the variables and a constant. -/
abbrev Form := (Var →₀ ℤ) × ℤ

def Form.var (v : Var) : Form := (Finsupp.single v 1, 0)

def Form.const (c : ℤ) : Form := (0, c)

/-- Coefficient of the variable `v`. -/
def Form.coef (v : Var) (f : Form) : ℤ := f.1 v

@[simp] theorem Form.coef_add (v : Var) (f g : Form) : (f + g).coef v = f.coef v + g.coef v := by
  simp [Form.coef]

@[simp] theorem Form.coef_sub (v : Var) (f g : Form) : (f - g).coef v = f.coef v - g.coef v := by
  simp [Form.coef]

@[simp] theorem Form.coef_neg (v : Var) (f : Form) : (-f).coef v = - f.coef v := by
  simp [Form.coef]

@[simp] theorem Form.coef_var (v w : Var) : (Form.var w).coef v = if v = w then 1 else 0 := by
  simp only [Form.coef, Form.var, Finsupp.single_apply]
  by_cases h : v = w <;> simp [h, eq_comm]

@[simp] theorem Form.coef_const (v : Var) (c : ℤ) : (Form.const c).coef v = 0 := by
  simp [Form.coef, Form.const]

@[simp] theorem Form.coef_nsmul (v : Var) (k : ℕ) (f : Form) :
    (k • f).coef v = k * f.coef v := by
  simp [Form.coef]

/-- Elements `y` of `D`: an element `o` of `O` (`inl o`) or the second representative of `p`
(`inr p`). -/
abbrev Y := ℕ ⊕ ℕ

/-- The form of an element of `D`. -/
def Y.form : Y → Form
  | Sum.inl o => Form.const o
  | Sum.inr p => Form.var (Var.s p)

/-- The labels of the set `R` (before the prescribed elements of class `c`).
`b` is the mark. -/
inductive RL
  | y (a : Y)
  | z
  | u (a : Y)
  | v (a : Y)
  | t (i : ℕ)
  deriving DecidableEq

/-- The form of a label of `R`; `v a = n - b - y - u a`. -/
def RL.form (b : ℕ) : RL → Form
  | RL.y a => a.form
  | RL.z => Form.var Var.z
  | RL.u a => Form.var (Var.u a)
  | RL.v a => Form.var Var.n - Form.const b - a.form - Form.var (Var.u a)
  | RL.t i => Form.var (Var.t i)

/-- The coefficient of `n` of a label of `R`. -/
def RL.nu : RL → ℤ
  | RL.v _ => 1
  | _ => 0

theorem RL.coef_n (b : ℕ) (a : RL) : (a.form b).coef Var.n = a.nu := by
  cases a with
  | y a => cases a <;> simp [RL.form, Y.form, RL.nu]
  | z => simp [RL.form, RL.nu]
  | u a => simp [RL.form, RL.nu]
  | v a => cases a <;> simp [RL.form, Y.form, RL.nu]
  | t i => simp [RL.form, RL.nu]

/-- A pair of labels of `R` (the two terms of `P`). -/
abbrev Pr := RL × RL

def Pr.sum (b : ℕ) (P : Pr) : Form := P.1.form b + P.2.form b

/-- The labels of class `c`: `k_i` and `l_P`.  `Q` is the form of the assigned auxiliary sum. -/
def kForm (b : ℕ) (i : ℕ) : Form :=
  Form.var Var.n - Form.const b - Form.var Var.z - Form.var (Var.t i)

def lForm (b : ℕ) (P : Pr) (Q : Form) : Form :=
  Form.var Var.n + Form.const b - P.sum b - Q

theorem kForm_coef_n (b i : ℕ) : (kForm b i).coef Var.n = 1 := by simp [kForm]

theorem kForm_coef_t (b i j : ℕ) :
    (kForm b i).coef (Var.t j) = if j = i then -1 else 0 := by
  simp [kForm]
  by_cases h : j = i <;> simp [h]

theorem lForm_coef_n (b : ℕ) (P : Pr) (Q : Form) :
    (lForm b P Q).coef Var.n = 1 - P.1.nu - P.2.nu - Q.coef Var.n := by
  simp [lForm, Pr.sum, RL.coef_n]
  ring

/-- Mates: the pair `u_a, v_a`. -/
theorem mates_sum (b : ℕ) (a : Y) :
    RL.form b (RL.u a) + RL.form b (RL.v a) =
      Form.var Var.n - Form.const b - a.form := by
  simp only [RL.form]
  abel

end GapForms

end

end GrekosTypicalOrder
