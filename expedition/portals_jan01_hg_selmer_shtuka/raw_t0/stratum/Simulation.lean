import PostMillenniumProblems.Complexity.PolyTime
import PostMillenniumProblems.Complexity.Circuits
import PostMillenniumProblems.Complexity.PvsNPSuccessor

namespace PostMillenniumProblems.Complexity

open Turing

/-- Maximum number of `push` operations along any execution path of a `TM2.Stmt`. -/
def stmtMaxPush {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPush q
  | .peek _ _ q => stmtMaxPush q
  | .pop _ _ q => stmtMaxPush q
  | .load _ q => stmtMaxPush q
  | .branch _ q₁ q₂ => max (stmtMaxPush q₁) (stmtMaxPush q₂)
  | .goto _ => 0
  | .halt => 0

/-- Executing `TM2.stepAux` increases the length of any stack by at most `stmtMaxPush q`. -/
theorem tm2_stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_tail] at h
      omega
    · simp only [Function.update_of_ne hk] at h
      omega
  | load f q ih =>
    simp only [TM2.stepAux, stmtMaxPush]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtMaxPush]
    cases p v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto _ =>
    simp [TM2.stepAux, stmtMaxPush]
  | halt =>
    simp [TM2.stepAux, stmtMaxPush]

/-- Maximum number of `push` operations in any single step of a `FinTM2` machine. -/
def finTM2MaxPush (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtMaxPush (tm.m l))

/-- Padded single step of a `FinTM2` machine: stutters on halted configurations. -/
def finTM2Step (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
  (TM2.step tm.m c).getD c

/-- Each padded step of a `FinTM2` machine increases the length of any stack by at most
`finTM2MaxPush tm`. -/
theorem finTM2_step_stk_length_le (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((finTM2Step tm c).stk k).length ≤ (c.stk k).length + finTM2MaxPush tm := by
  let _ := tm.ΛFin
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => simp [finTM2Step, TM2.step]
  | some l =>
    simp only [finTM2Step, TM2.step, Option.getD_some]
    have h1 := tm2_stepAux_stk_length_le (tm.m l) v S k
    have h2 : stmtMaxPush (tm.m l) ≤ finTM2MaxPush tm :=
      Finset.le_sup (f := fun l => stmtMaxPush (tm.m l)) (Finset.mem_univ l)
    omega

/-- Run `finTM2Step` for `t` steps (total, stuttering once halted). -/
def finTM2StepN (tm : FinTM2) : ℕ → TM2.Cfg tm.Γ tm.Λ tm.σ → TM2.Cfg tm.Γ tm.Λ tm.σ
  | 0, c => c
  | t + 1, c => finTM2StepN tm t (finTM2Step tm c)

/-- Cumulative stack-length bound: after `t` padded steps, every stack's length increases by
at most `t * finTM2MaxPush tm`. -/
theorem finTM2_steps_stk_length_le (tm : FinTM2) (t : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (k : tm.K) :
    ((finTM2StepN tm t c).stk k).length ≤ (c.stk k).length + t * finTM2MaxPush tm := by
  induction t generalizing c with
  | zero => simp [finTM2StepN]
  | succ t ih =>
    simp only [finTM2StepN]
    have h1 := finTM2_step_stk_length_le tm c k
    have h2 := ih (finTM2Step tm c)
    rw [Nat.succ_mul]
    omega

/-- Maximum number of atomic operations along any execution path of a `TM2.Stmt`. -/
def stmtMaxOps {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxOps q
  | .peek _ _ q => 1 + stmtMaxOps q
  | .pop _ _ q => 1 + stmtMaxOps q
  | .load _ q => 1 + stmtMaxOps q
  | .branch _ q₁ q₂ => 1 + max (stmtMaxOps q₁) (stmtMaxOps q₂)
  | .goto _ => 1
  | .halt => 1

/-- Maximum number of atomic operations in any single macro step of a `FinTM2` machine. -/
def finTM2MaxOps (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtMaxOps (tm.m l))

/-- Exact number of atomic operations executed by `TM2.stepAux q v S`. -/
def stmtOpsCount {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → ℕ
  | .push k f q, v, S => 1 + stmtOpsCount q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => 1 + stmtOpsCount q (f v (S k).head?) S
  | .pop k f q, v, S => 1 + stmtOpsCount q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load f q, v, S => 1 + stmtOpsCount q (f v) S
  | .branch p q₁ q₂, v, S => 1 + (bif p v then stmtOpsCount q₁ v S else stmtOpsCount q₂ v S)
  | .goto _, _, _ => 1
  | .halt, _, _ => 1

/-- Every execution path of `TM2.stepAux` performs at most `stmtMaxOps q` atomic operations. -/
theorem stmtOpsCount_le_stmtMaxOps {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stmtOpsCount q v S ≤ stmtMaxOps q := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih v (Function.update S k (f v :: S k))
    omega
  | peek k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v (S k).head?) S
    omega
  | pop k f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v (S k).head?) (Function.update S k (S k).tail)
    omega
  | load f q ih =>
    simp only [stmtOpsCount, stmtMaxOps]
    have h := ih (f v) S
    omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stmtOpsCount, stmtMaxOps]
    cases p v
    · have h := ih₂ v S; simp; omega
    · have h := ih₁ v S; simp; omega
  | goto _ => simp [stmtOpsCount, stmtMaxOps]
  | halt => simp [stmtOpsCount, stmtMaxOps]

/-- Any macro step of `tm` performs at most `finTM2MaxOps tm` atomic operations. -/
theorem finTM2_step_ops_le (tm : FinTM2) (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    stmtOpsCount (tm.m l) v S ≤ finTM2MaxOps tm := by
  let _ := tm.ΛFin
  have h1 := stmtOpsCount_le_stmtMaxOps (tm.m l) v S
  have h2 : stmtMaxOps (tm.m l) ≤ finTM2MaxOps tm :=
    Finset.le_sup (f := fun l => stmtMaxOps (tm.m l)) (Finset.mem_univ l)
  omega

/-- Intermediate state `(v, S)` after executing `j` atomic operations of `TM2.stepAux`. -/
def stepAuxState {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    ℕ → TM2.Stmt Γ Λ σ → σ → (∀ k, List (Γ k)) → σ × (∀ k, List (Γ k))
  | 0, _, v, S => (v, S)
  | j + 1, .push k f q, v, S => stepAuxState j q v (Function.update S k (f v :: S k))
  | j + 1, .peek k f q, v, S => stepAuxState j q (f v (S k).head?) S
  | j + 1, .pop k f q, v, S => stepAuxState j q (f v (S k).head?) (Function.update S k (S k).tail)
  | j + 1, .load f q, v, S => stepAuxState j q (f v) S
  | j + 1, .branch p q₁ q₂, v, S =>
    bif p v then stepAuxState j q₁ v S else stepAuxState j q₂ v S
  | _ + 1, .goto _, v, S => (v, S)
  | _ + 1, .halt, v, S => (v, S)

/-- Per-layer stack-length bound: after `j` atomic operations, every stack's length is at most
its starting length plus `j`. -/
theorem stepAuxState_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (j : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAuxState j q v S).2 k).length ≤ (S k).length + j := by
  induction j generalizing q v S with
  | zero => simp [stepAuxState]
  | succ j ih =>
    cases q with
    | push k' f q =>
      simp only [stepAuxState]
      have h := ih q v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        omega
    | peek k' f q =>
      simp only [stepAuxState]
      have h := ih q (f v (S k').head?) S
      omega
    | pop k' f q =>
      simp only [stepAuxState]
      have h := ih q (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h
        omega
      · simp only [Function.update_of_ne hk] at h
        omega
    | load f q =>
      simp only [stepAuxState]
      have h := ih q (f v) S
      omega
    | branch p q₁ q₂ =>
      simp only [stepAuxState]
      cases p v
      · simp; have h := ih q₂ v S; omega
      · simp; have h := ih q₁ v S; omega
    | goto _ => simp [stepAuxState]
    | halt => simp [stepAuxState]

/-- Saturation of `stepAuxState`: once `j ≥ stmtOpsCount q v S`, `stepAuxState` is constant
and agrees with `TM2.stepAux`. -/
theorem stepAuxState_saturate {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (j : ℕ) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (hj : stmtOpsCount q v S ≤ j) :
    stepAuxState j q v S = stepAuxState (stmtOpsCount q v S) q v S := by
  induction q generalizing j v S with
  | push k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j v (Function.update S k (f v :: S k)) (by omega)
  | peek k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v (S k).head?) S (by omega)
  | pop k f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v (S k).head?) (Function.update S k (S k).tail) (by omega)
  | load f q ih =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState]
      exact ih j (f v) S (by omega)
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j =>
      simp only [stmtOpsCount] at hj ⊢
      cases hp : p v
      · simp only [hp, Bool.cond_false] at hj ⊢
        rw [Nat.add_comm 1 _]
        simp only [stepAuxState, hp, Bool.cond_false]
        exact ih₂ j v S (by omega)
      · simp only [hp, Bool.cond_true] at hj ⊢
        rw [Nat.add_comm 1 _]
        simp only [stepAuxState, hp, Bool.cond_true]
        exact ih₁ j v S (by omega)
  | goto _ =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j => simp [stmtOpsCount, stepAuxState]
  | halt =>
    cases j with
    | zero => simp [stmtOpsCount] at hj
    | succ j => simp [stmtOpsCount, stepAuxState]

/-- At `stmtOpsCount q v S`, `stepAuxState` agrees with `(TM2.stepAux q v S).var` and `.stk`. -/
theorem stepAuxState_eq_stepAux {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    stepAuxState (stmtOpsCount q v S) q v S =
      ((TM2.stepAux q v S).var, (TM2.stepAux q v S).stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _]
    simp only [stepAuxState]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stmtOpsCount, TM2.stepAux]
    cases hp : p v
    · simp only [Bool.cond_false]
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState, hp, Bool.cond_false]
      exact ih₂ v S
    · simp only [Bool.cond_true]
      rw [Nat.add_comm 1 _]
      simp only [stepAuxState, hp, Bool.cond_true]
      exact ih₁ v S
  | goto _ => simp [stmtOpsCount, stepAuxState, TM2.stepAux]
  | halt => simp [stmtOpsCount, stepAuxState, TM2.stepAux]

/-!
## Unindexed Circuit Builder `Prog`

`Prog n` pairs a gate count `size : ℕ` with `circ : Circuits.Circuit n size`, allowing
gate-pushing primitives to index wires by plain `ℕ` with zero dependent casts.
-/

structure Prog (n : ℕ) : Type where
  size : ℕ
  circ : Circuits.Circuit n size

def Prog.val {n : ℕ} (P : Prog n) (inp : Fin n → Bool) (w : ℕ) : Bool :=
  if h : w < P.size then P.circ.evalWires inp ⟨w, h⟩ else false

def Prog.Subprog {n : ℕ} (P₁ P₂ : Prog n) : Prop :=
  P₁.size ≤ P₂.size ∧ ∀ inp w, w < P₁.size → P₂.val inp w = P₁.val inp w

theorem Prog.Subprog.refl {n : ℕ} (P : Prog n) : P.Subprog P :=
  ⟨le_refl _, fun _ _ _ => rfl⟩

theorem Prog.Subprog.trans {n : ℕ} {P₁ P₂ P₃ : Prog n}
    (h₁₂ : P₁.Subprog P₂) (h₂₃ : P₂.Subprog P₃) : P₁.Subprog P₃ :=
  ⟨le_trans h₁₂.1 h₂₃.1, fun inp w hw =>
    (h₂₃.2 inp w (lt_of_lt_of_le hw h₁₂.1)).trans (h₁₂.2 inp w hw)⟩

theorem Prog.Subprog.val_eq {n : ℕ} {P₁ P₂ : Prog n}
    (h : P₁.Subprog P₂) (inp : Fin n → Bool) {w : ℕ} (hw : w < P₁.size) :
    P₂.val inp w = P₁.val inp w :=
  h.2 inp w hw

def Prog.empty (n : ℕ) : Prog n := ⟨0, .nil⟩

private theorem evalWires_cons_lt {n m : ℕ} (g : Circuits.Gate n m) (c : Circuits.Circuit n m)
    (inp : Fin n → Bool) {w : ℕ} (hw : w < m) :
    (Circuits.Circuit.cons g c).evalWires inp ⟨w, Nat.lt_succ_of_lt hw⟩ =
      c.evalWires inp ⟨w, hw⟩ := by
  simp only [Circuits.Circuit.evalWires]
  have hcast : (⟨w, Nat.lt_succ_of_lt hw⟩ : Fin (m + 1)) = Fin.castSucc ⟨w, hw⟩ := rfl
  rw [hcast, Fin.snoc_castSucc]

private theorem evalWires_cons_last {n m : ℕ} (g : Circuits.Gate n m) (c : Circuits.Circuit n m)
    (inp : Fin n → Bool) :
    (Circuits.Circuit.cons g c).evalWires inp ⟨m, Nat.lt_succ_self m⟩ =
      g.eval inp (c.evalWires inp) := by
  simp only [Circuits.Circuit.evalWires]
  erw [Fin.snoc_last]

private def Prog.pushGate {n : ℕ} (P : Prog n) (g : Circuits.Gate n P.size) : Prog n × ℕ :=
  (⟨P.size + 1, .cons g P.circ⟩, P.size)

private theorem Prog.pushGate_subprog {n : ℕ} (P : Prog n) (g : Circuits.Gate n P.size) :
    P.Subprog (P.pushGate g).1 := by
  refine ⟨Nat.le_succ _, fun inp w hw => ?_⟩
  simp only [Prog.val, Prog.pushGate, Nat.lt_succ_of_lt hw, ↓reduceDIte, hw]
  exact evalWires_cons_lt g P.circ inp hw

private theorem Prog.pushGate_val {n : ℕ} (P : Prog n) (g : Circuits.Gate n P.size)
    (inp : Fin n → Bool) :
    (P.pushGate g).1.val inp (P.pushGate g).2 = g.eval inp (P.circ.evalWires inp) := by
  simp only [Prog.val, Prog.pushGate, Nat.lt_succ_self, ↓reduceDIte]
  exact evalWires_cons_last g P.circ inp

def Prog.pushConst {n : ℕ} (P : Prog n) (b : Bool) : Prog n × ℕ :=
  P.pushGate (.const b)

theorem Prog.pushConst_subprog {n : ℕ} (P : Prog n) (b : Bool) : P.Subprog (P.pushConst b).1 :=
  P.pushGate_subprog (.const b)

theorem Prog.pushConst_val {n : ℕ} (P : Prog n) (b : Bool) (inp : Fin n → Bool) :
    (P.pushConst b).1.val inp (P.pushConst b).2 = b :=
  (P.pushGate_val (.const b) inp)

def Prog.pushInput {n : ℕ} (P : Prog n) (i : Fin n) : Prog n × ℕ :=
  P.pushGate (.input i)

theorem Prog.pushInput_subprog {n : ℕ} (P : Prog n) (i : Fin n) : P.Subprog (P.pushInput i).1 :=
  P.pushGate_subprog (.input i)

theorem Prog.pushInput_val {n : ℕ} (P : Prog n) (i : Fin n) (inp : Fin n → Bool) :
    (P.pushInput i).1.val inp (P.pushInput i).2 = inp i :=
  (P.pushGate_val (.input i) inp)

def Prog.pushNot {n : ℕ} (P : Prog n) (a : ℕ) : Prog n × ℕ :=
  if ha : a < P.size then P.pushGate (.not ⟨a, ha⟩) else P.pushGate (.const true)

theorem Prog.pushNot_subprog {n : ℕ} (P : Prog n) (a : ℕ) : P.Subprog (P.pushNot a).1 := by
  by_cases ha : a < P.size <;> simp [Prog.pushNot, ha, Prog.pushGate_subprog]

theorem Prog.pushNot_val {n : ℕ} (P : Prog n) (a : ℕ) (inp : Fin n → Bool) :
    (P.pushNot a).1.val inp (P.pushNot a).2 = !(P.val inp a) := by
  by_cases ha : a < P.size
  · simp only [Prog.pushNot, ha, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha]
  · simp only [Prog.pushNot, ha, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha]

def Prog.pushAnd {n : ℕ} (P : Prog n) (a b : ℕ) : Prog n × ℕ :=
  if ha : a < P.size then
    if hb : b < P.size then P.pushGate (.and ⟨a, ha⟩ ⟨b, hb⟩)
    else P.pushGate (.const false)
  else P.pushGate (.const false)

theorem Prog.pushAnd_subprog {n : ℕ} (P : Prog n) (a b : ℕ) : P.Subprog (P.pushAnd a b).1 := by
  by_cases ha : a < P.size <;> by_cases hb : b < P.size <;>
    simp [Prog.pushAnd, ha, hb, Prog.pushGate_subprog]

theorem Prog.pushAnd_val {n : ℕ} (P : Prog n) (a b : ℕ) (inp : Fin n → Bool) :
    (P.pushAnd a b).1.val inp (P.pushAnd a b).2 = (P.val inp a && P.val inp b) := by
  by_cases ha : a < P.size <;> by_cases hb : b < P.size
  · simp only [Prog.pushAnd, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushAnd, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushAnd, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushAnd, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]

def Prog.pushOr {n : ℕ} (P : Prog n) (a b : ℕ) : Prog n × ℕ :=
  if ha : a < P.size then
    if hb : b < P.size then P.pushGate (.or ⟨a, ha⟩ ⟨b, hb⟩)
    else P.pushGate (.or ⟨a, ha⟩ ⟨a, ha⟩)
  else
    if hb : b < P.size then P.pushGate (.or ⟨b, hb⟩ ⟨b, hb⟩)
    else P.pushGate (.const false)

theorem Prog.pushOr_subprog {n : ℕ} (P : Prog n) (a b : ℕ) : P.Subprog (P.pushOr a b).1 := by
  by_cases ha : a < P.size <;> by_cases hb : b < P.size <;>
    simp [Prog.pushOr, ha, hb, Prog.pushGate_subprog]

theorem Prog.pushOr_val {n : ℕ} (P : Prog n) (a b : ℕ) (inp : Fin n → Bool) :
    (P.pushOr a b).1.val inp (P.pushOr a b).2 = (P.val inp a || P.val inp b) := by
  by_cases ha : a < P.size <;> by_cases hb : b < P.size
  · simp only [Prog.pushOr, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushOr, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushOr, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]
  · simp only [Prog.pushOr, ha, hb, ↓reduceDIte]
    rw [Prog.pushGate_val]; simp [Circuits.Gate.eval, Prog.val, ha, hb]

def Prog.pushAndList {n : ℕ} (P : Prog n) : List ℕ → Prog n × ℕ
  | [] => P.pushConst true
  | w :: ws =>
    let (P₁, acc) := P.pushAndList ws
    P₁.pushAnd w acc

theorem Prog.pushAndList_spec {n : ℕ} (P : Prog n) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < P.size) :
    let res := P.pushAndList ws
    P.Subprog res.1 ∧ res.2 < res.1.size ∧
      res.1.size = P.size + ws.length + 1 ∧
      ∀ inp, res.1.val inp res.2 = ws.all (P.val inp) := by
  induction ws with
  | nil =>
    refine ⟨P.pushConst_subprog true, ?_, rfl, fun inp => ?_⟩
    · simp [Prog.pushAndList, Prog.pushConst, Prog.pushGate]
    · simp [Prog.pushAndList, Prog.pushConst_val]
  | cons w ws ih =>
    have hw : w < P.size := hws w (List.mem_cons_self)
    have hws' : ∀ u ∈ ws, u < P.size := fun u hu => hws u (List.mem_cons_of_mem w hu)
    rcases ih hws' with ⟨hsub, hlt, hsz, hval⟩
    dsimp only [Prog.pushAndList]
    set P₁ := (P.pushAndList ws).1
    set acc := (P.pushAndList ws).2
    have hsub2 := P₁.pushAnd_subprog w acc
    refine ⟨hsub.trans hsub2, ?_, ?_, fun inp => ?_⟩
    · simp only [Prog.pushAnd, Prog.pushGate]
      split_ifs <;> simp
    · simp only [Prog.pushAnd, Prog.pushGate, List.length_cons]
      split_ifs <;> simp [hsz] <;> omega
    · rw [Prog.pushAnd_val, hval inp, hsub.val_eq inp hw, List.all_cons]

def Prog.pushOrList {n : ℕ} (P : Prog n) : List ℕ → Prog n × ℕ
  | [] => P.pushConst false
  | w :: ws =>
    let (P₁, acc) := P.pushOrList ws
    P₁.pushOr w acc

theorem Prog.pushOrList_spec {n : ℕ} (P : Prog n) (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < P.size) :
    let res := P.pushOrList ws
    P.Subprog res.1 ∧ res.2 < res.1.size ∧
      res.1.size = P.size + ws.length + 1 ∧
      ∀ inp, res.1.val inp res.2 = ws.any (P.val inp) := by
  induction ws with
  | nil =>
    refine ⟨P.pushConst_subprog false, ?_, rfl, fun inp => ?_⟩
    · simp [Prog.pushOrList, Prog.pushConst, Prog.pushGate]
    · simp [Prog.pushOrList, Prog.pushConst_val]
  | cons w ws ih =>
    have hw : w < P.size := hws w (List.mem_cons_self)
    have hws' : ∀ u ∈ ws, u < P.size := fun u hu => hws u (List.mem_cons_of_mem w hu)
    rcases ih hws' with ⟨hsub, hlt, hsz, hval⟩
    dsimp only [Prog.pushOrList]
    set P₁ := (P.pushOrList ws).1
    set acc := (P.pushOrList ws).2
    have hsub2 := P₁.pushOr_subprog w acc
    refine ⟨hsub.trans hsub2, ?_, ?_, fun inp => ?_⟩
    · simp only [Prog.pushOr, Prog.pushGate]
      split_ifs <;> simp
    · simp only [Prog.pushOr, Prog.pushGate, List.length_cons]
      split_ifs <;> simp [hsz] <;> omega
    · rw [Prog.pushOr_val, hval inp, hsub.val_eq inp hw, List.any_cons]

def Prog.pushMuxByMatch {n : ℕ} (P : Prog n) (pairs : List (ℕ × ℕ)) : Prog n × ℕ :=
  let rec go (P : Prog n) : List (ℕ × ℕ) → List ℕ → Prog n × ℕ
    | [], acc => P.pushOrList acc
    | (mW, vW) :: rest, acc =>
      let (P₁, w) := P.pushAnd mW vW
      go P₁ rest (w :: acc)
  go P pairs []

theorem Prog.pushMuxByMatch_go_spec {n : ℕ} (P : Prog n) (pairs : List (ℕ × ℕ))
    (acc : List ℕ)
    (hpairs : ∀ p ∈ pairs, p.1 < P.size ∧ p.2 < P.size)
    (hacc : ∀ w ∈ acc, w < P.size) :
    let res := Prog.pushMuxByMatch.go P pairs acc
    P.Subprog res.1 ∧ res.2 < res.1.size ∧
      res.1.size = P.size + 2 * pairs.length + acc.length + 1 ∧
      ∀ inp, res.1.val inp res.2 =
        (pairs.any (fun p => P.val inp p.1 && P.val inp p.2) || acc.any (P.val inp)) := by
  induction pairs generalizing P acc with
  | nil =>
    rcases P.pushOrList_spec acc hacc with ⟨hsub, hlt, hsz, hval⟩
    refine ⟨hsub, hlt, ?_, fun inp => ?_⟩
    · simp [Prog.pushMuxByMatch.go, hsz]
    · simp [Prog.pushMuxByMatch.go, hval inp]
  | cons p rest ih =>
    rcases p with ⟨mW, vW⟩
    have hm : mW < P.size := (hpairs (mW, vW) List.mem_cons_self).1
    have hv : vW < P.size := (hpairs (mW, vW) List.mem_cons_self).2
    set P₁ := (P.pushAnd mW vW).1
    set w := (P.pushAnd mW vW).2
    have hsub1 : P.Subprog P₁ := P.pushAnd_subprog mW vW
    have hw_lt : w < P₁.size := by
      simp [w, P₁, Prog.pushAnd, hm, hv, Prog.pushGate]
    have hP₁_sz : P₁.size = P.size + 1 := by
      simp [P₁, Prog.pushAnd, hm, hv, Prog.pushGate]
    have hrest : ∀ q ∈ rest, q.1 < P₁.size ∧ q.2 < P₁.size := fun q hq =>
      ⟨lt_of_lt_of_le (hpairs q (List.mem_cons_of_mem _ hq)).1 hsub1.1,
       lt_of_lt_of_le (hpairs q (List.mem_cons_of_mem _ hq)).2 hsub1.1⟩
    have hacc1 : ∀ u ∈ w :: acc, u < P₁.size := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hw_lt
      · exact lt_of_lt_of_le (hacc u hu') hsub1.1
    rcases ih P₁ (w :: acc) hrest hacc1 with ⟨hsub2, hlt2, hsz2, hval2⟩
    refine ⟨hsub1.trans hsub2, hlt2, ?_, fun inp => ?_⟩
    · simp only [Prog.pushMuxByMatch.go, List.length_cons] at hsz2 ⊢
      dsimp only [w, P₁] at hsz2 hP₁_sz
      omega
    · simp only [Prog.pushMuxByMatch.go]
      rw [hval2 inp, List.any_cons, List.any_cons]
      have hw_val : P₁.val inp w = (P.val inp mW && P.val inp vW) := P.pushAnd_val mW vW inp
      rw [hw_val]
      have h_any_rest : ∀ (l : List (ℕ × ℕ)), (∀ q ∈ l, q.1 < P.size ∧ q.2 < P.size) →
          l.any (fun q => P₁.val inp q.1 && P₁.val inp q.2) =
          l.any (fun q => P.val inp q.1 && P.val inp q.2) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons q qs ihqs =>
          simp only [List.any_cons]
          rw [hsub1.val_eq inp (hl q List.mem_cons_self).1,
              hsub1.val_eq inp (hl q List.mem_cons_self).2,
              ihqs (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
      have h_any_acc : ∀ (l : List ℕ), (∀ u ∈ l, u < P.size) →
          l.any (P₁.val inp) = l.any (P.val inp) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons u us ihus =>
          simp only [List.any_cons]
          rw [hsub1.val_eq inp (hl u List.mem_cons_self),
              ihus (fun r hr => hl r (List.mem_cons_of_mem _ hr))]
      rw [h_any_rest rest (fun q hq => hpairs q (List.mem_cons_of_mem _ hq)), h_any_acc acc hacc]
      simp [Bool.or_assoc, Bool.or_comm]

theorem Prog.pushMuxByMatch_spec {n : ℕ} (P : Prog n) (pairs : List (ℕ × ℕ))
    (hpairs : ∀ p ∈ pairs, p.1 < P.size ∧ p.2 < P.size) :
    let res := P.pushMuxByMatch pairs
    P.Subprog res.1 ∧ res.2 < res.1.size ∧
      res.1.size = P.size + 2 * pairs.length + 1 ∧
      ∀ inp, res.1.val inp res.2 = pairs.any (fun p => P.val inp p.1 && P.val inp p.2) := by
  have h := Prog.pushMuxByMatch_go_spec P pairs [] hpairs (fun _ h => by simp at h)
  simpa [Prog.pushMuxByMatch] using h

def Prog.finish {n : ℕ} (P : Prog n) (out : ℕ) : Prog n :=
  ⟨P.size + 1,
    .cons (if ha : out < P.size then .or ⟨out, ha⟩ ⟨out, ha⟩ else .const false) P.circ⟩

theorem Prog.finish_eval {n : ℕ} (P : Prog n) (out : ℕ) (inp : Fin n → Bool) :
    (P.finish out).circ.eval inp = P.val inp out := by
  simp only [Prog.finish, Circuits.Circuit.eval, evalWires_cons_last, Prog.val]
  split_ifs with ha
  · simp [Circuits.Gate.eval]
  · simp [Circuits.Gate.eval]

def Prog.buildFin {n : ℕ} (step : Prog n → ℕ → Prog n × ℕ) :
    (M : ℕ) → Prog n → Prog n × (ℕ → ℕ)
  | 0, P => (P, fun _ => 0)
  | m + 1, P =>
    let (P₁, f) := Prog.buildFin step m P
    let (P₂, w) := step P₁ m
    (P₂, fun i => if i = m then w else f i)

theorem Prog.buildFin_spec {n : ℕ} (step : Prog n → ℕ → Prog n × ℕ) (M K : ℕ)
    (P₀ : Prog n) (inp : Fin n → Bool) (target : ℕ → Bool)
    (hstep : ∀ (P : Prog n) (i : ℕ), i < M → P₀.Subprog P →
      P.Subprog (step P i).1 ∧ (step P i).2 < (step P i).1.size ∧
        (step P i).1.size ≤ P.size + K ∧ (step P i).1.val inp (step P i).2 = target i) :
    let res := Prog.buildFin step M P₀
    P₀.Subprog res.1 ∧ res.1.size ≤ P₀.size + M * K ∧
      ∀ i, i < M → res.2 i < res.1.size ∧ res.1.val inp (res.2 i) = target i := by
  induction M with
  | zero =>
    refine ⟨Prog.Subprog.refl P₀, by simp [Prog.buildFin], fun i hi => by omega⟩
  | succ m ih =>
    have hstep_m : ∀ (P : Prog n) (i : ℕ), i < m → P₀.Subprog P →
        P.Subprog (step P i).1 ∧ (step P i).2 < (step P i).1.size ∧
          (step P i).1.size ≤ P.size + K ∧ (step P i).1.val inp (step P i).2 = target i :=
      fun P i hi hP => hstep P i (Nat.lt_succ_of_lt hi) hP
    rcases ih hstep_m with ⟨hsub1, hsz1, hf1⟩
    set P₁ := (Prog.buildFin step m P₀).1
    set f := (Prog.buildFin step m P₀).2
    rcases hstep P₁ m (Nat.lt_succ_self m) hsub1 with ⟨hsub2, hlt2, hsz2, hval2⟩
    refine ⟨hsub1.trans hsub2, ?_, fun i hi => ?_⟩
    · simp only [Prog.buildFin, Nat.succ_mul]
      dsimp only [P₁] at hsz1 hsz2
      omega
    · simp only [Prog.buildFin]
      by_cases him : i = m
      · subst him; simp only [ite_true]; exact ⟨hlt2, hval2⟩
      · simp only [him, ite_false]
        have hi' : i < m := by omega
        rcases hf1 i hi' with ⟨hfi_lt, hfi_val⟩
        exact ⟨lt_of_lt_of_le hfi_lt hsub2.1, (hsub2.val_eq inp hfi_lt).trans hfi_val⟩

noncomputable def Prog.buildFintype {n : ℕ} (α : Type*) [Fintype α]
    (step : Prog n → α → Prog n × ℕ) (P₀ : Prog n) : Prog n × (α → ℕ) :=
  let e := Fintype.equivFin α
  let stepNat : Prog n → ℕ → Prog n × ℕ := fun P i =>
    if h : i < Fintype.card α then step P (e.symm ⟨i, h⟩) else (P, 0)
  let res := Prog.buildFin stepNat (Fintype.card α) P₀
  (res.1, fun a => res.2 (e a).1)

theorem Prog.buildFintype_spec {n : ℕ} (α : Type*) [Fintype α]
    (step : Prog n → α → Prog n × ℕ) (K : ℕ)
    (P₀ : Prog n) (inp : Fin n → Bool) (target : α → Bool)
    (hstep : ∀ (P : Prog n) (a : α), P₀.Subprog P →
      P.Subprog (step P a).1 ∧ (step P a).2 < (step P a).1.size ∧
        (step P a).1.size ≤ P.size + K ∧ (step P a).1.val inp (step P a).2 = target a) :
    let res := Prog.buildFintype α step P₀
    P₀.Subprog res.1 ∧ res.1.size ≤ P₀.size + Fintype.card α * K ∧
      ∀ a, res.2 a < res.1.size ∧ res.1.val inp (res.2 a) = target a := by
  let e := Fintype.equivFin α
  let stepNat : Prog n → ℕ → Prog n × ℕ := fun P i =>
    if h : i < Fintype.card α then step P (e.symm ⟨i, h⟩) else (P, 0)
  have hnat : ∀ (P : Prog n) (i : ℕ), i < Fintype.card α → P₀.Subprog P →
      P.Subprog (stepNat P i).1 ∧ (stepNat P i).2 < (stepNat P i).1.size ∧
        (stepNat P i).1.size ≤ P.size + K ∧
        (stepNat P i).1.val inp (stepNat P i).2 =
          (fun j => if hj : j < Fintype.card α then target (e.symm ⟨j, hj⟩) else false) i := by
    intro P i hi hP
    simp only [stepNat, hi, ↓reduceDIte]
    exact hstep P (e.symm ⟨i, hi⟩) hP
  rcases Prog.buildFin_spec stepNat (Fintype.card α) K P₀ inp
    (fun j => if hj : j < Fintype.card α then target (e.symm ⟨j, hj⟩) else false) hnat with
    ⟨hsub, hsz, hf⟩
  refine ⟨hsub, hsz, fun a => ?_⟩
  rcases hf (e a).1 (e a).2 with ⟨hlt, hval⟩
  simpa [Prog.buildFintype, e, (e a).2] using And.intro hlt hval

/-!
## Time-Homogeneous Micro-Step Semantics for `FinTM2`
-/

/-- Number of sub-statement nodes in a `TM2.Stmt`. -/
def stmtNodeCount {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtNodeCount q
  | .peek _ _ q => 1 + stmtNodeCount q
  | .pop _ _ q => 1 + stmtNodeCount q
  | .load _ q => 1 + stmtNodeCount q
  | .branch _ q₁ q₂ => 1 + stmtNodeCount q₁ + stmtNodeCount q₂
  | .goto _ => 1
  | .halt => 1

theorem stmtNodeCount_pos {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) : 0 < stmtNodeCount q := by
  cases q <;> simp [stmtNodeCount]

/-- Finite micro-program counter for a `FinTM2` machine: `none` for halted, or
`some ⟨l, idx⟩` for node `idx` inside `tm.m l`. -/
abbrev MicroPC (tm : FinTM2) : Type :=
  Option (Sigma fun l : tm.Λ => Fin (stmtNodeCount (tm.m l)))

/-- Micro-configuration of a `FinTM2` machine. -/
structure MicroCfg (tm : FinTM2) : Type where
  pc : MicroPC tm
  var : tm.σ
  stk : ∀ k, List (tm.Γ k)

/-- Embed a `TM2.Cfg` at the entry node `0` of its label (or `none` if halted). -/
def cfgToMicro (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : MicroCfg tm :=
  ⟨c.l.map (fun l => ⟨l, ⟨0, stmtNodeCount_pos _⟩⟩), c.var, c.stk⟩

/-- Atomic stack action performed by a single micro-step. -/
inductive StackAct (α : Type*) : Type _
  | keep : StackAct α
  | push : α → StackAct α
  | pop : StackAct α

def StackAct.applyList {α : Type*} : StackAct α → List α → List α
  | .keep, xs => xs
  | .push a, xs => a :: xs
  | .pop, xs => xs.tail

theorem StackAct.applyList_length_le {α : Type*} (act : StackAct α) (xs : List α) :
    (act.applyList xs).length ≤ xs.length + 1 := by
  cases act <;> simp [StackAct.applyList]; omega

/-- One atomic micro-step inside a statement `q` at node index `idx`. -/
def localMicroDelta {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ → σ → (∀ k, Option (Γ k)) →
      (ℕ ⊕ Option Λ) × σ × (∀ k, StackAct (Γ k))
  | .push k f _, 0, v, _ =>
    (.inl 1, v, Function.update (fun _ => .keep) k (.push (f v)))
  | .push _ _ q', idx + 1, v, tops =>
    let res := localMicroDelta q' idx v tops
    (res.1.map (· + 1) id, res.2)
  | .peek k f _, 0, v, tops =>
    (.inl 1, f v (tops k), fun _ => .keep)
  | .peek _ _ q', idx + 1, v, tops =>
    let res := localMicroDelta q' idx v tops
    (res.1.map (· + 1) id, res.2)
  | .pop k f _, 0, v, tops =>
    (.inl 1, f v (tops k), Function.update (fun _ => .keep) k .pop)
  | .pop _ _ q', idx + 1, v, tops =>
    let res := localMicroDelta q' idx v tops
    (res.1.map (· + 1) id, res.2)
  | .load f _, 0, v, _ =>
    (.inl 1, f v, fun _ => .keep)
  | .load _ q', idx + 1, v, tops =>
    let res := localMicroDelta q' idx v tops
    (res.1.map (· + 1) id, res.2)
  | .branch p q₁ _, 0, v, _ =>
    if p v then (.inl 1, v, fun _ => .keep)
    else (.inl (1 + stmtNodeCount q₁), v, fun _ => .keep)
  | .branch _ q₁ q₂, idx + 1, v, tops =>
    if idx < stmtNodeCount q₁ then
      let res := localMicroDelta q₁ idx v tops
      (res.1.map (· + 1) id, res.2)
    else
      let res := localMicroDelta q₂ (idx - stmtNodeCount q₁) v tops
      (res.1.map (fun i => 1 + stmtNodeCount q₁ + i) id, res.2)
  | .goto f, _, v, _ =>
    (.inr (some (f v)), v, fun _ => .keep)
  | .halt, _, v, _ =>
    (.inr none, v, fun _ => .keep)

theorem localMicroDelta_lt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (idx : ℕ) (v : σ) (tops : ∀ k, Option (Γ k))
    (hidx : idx < stmtNodeCount q) {idx' : ℕ}
    (heq : (localMicroDelta q idx v tops).1 = .inl idx') :
    idx' < stmtNodeCount q := by
  induction q generalizing idx idx' with
  | push k f q ih =>
    cases idx with
    | zero =>
      simp only [localMicroDelta, Sum.inl.injEq] at heq
      subst heq
      have := stmtNodeCount_pos q
      simp [stmtNodeCount]; omega
    | succ idx =>
      simp only [localMicroDelta] at heq
      cases hsub : (localMicroDelta q idx v tops).1 with
      | inr _ => simp [hsub] at heq
      | inl j =>
        rw [hsub] at heq
        simp only [Sum.map_inl, Sum.inl.injEq] at heq
        subst heq
        simp only [stmtNodeCount] at hidx ⊢
        have := ih idx (by omega) hsub
        omega
  | peek k f q ih =>
    cases idx with
    | zero =>
      simp only [localMicroDelta, Sum.inl.injEq] at heq
      subst heq
      have := stmtNodeCount_pos q
      simp [stmtNodeCount]; omega
    | succ idx =>
      simp only [localMicroDelta] at heq
      cases hsub : (localMicroDelta q idx v tops).1 with
      | inr _ => simp [hsub] at heq
      | inl j =>
        rw [hsub] at heq
        simp only [Sum.map_inl, Sum.inl.injEq] at heq
        subst heq
        simp only [stmtNodeCount] at hidx ⊢
        have := ih idx (by omega) hsub
        omega
  | pop k f q ih =>
    cases idx with
    | zero =>
      simp only [localMicroDelta, Sum.inl.injEq] at heq
      subst heq
      have := stmtNodeCount_pos q
      simp [stmtNodeCount]; omega
    | succ idx =>
      simp only [localMicroDelta] at heq
      cases hsub : (localMicroDelta q idx v tops).1 with
      | inr _ => simp [hsub] at heq
      | inl j =>
        rw [hsub] at heq
        simp only [Sum.map_inl, Sum.inl.injEq] at heq
        subst heq
        simp only [stmtNodeCount] at hidx ⊢
        have := ih idx (by omega) hsub
        omega
  | load f q ih =>
    cases idx with
    | zero =>
      simp only [localMicroDelta, Sum.inl.injEq] at heq
      subst heq
      have := stmtNodeCount_pos q
      simp [stmtNodeCount]; omega
    | succ idx =>
      simp only [localMicroDelta] at heq
      cases hsub : (localMicroDelta q idx v tops).1 with
      | inr _ => simp [hsub] at heq
      | inl j =>
        rw [hsub] at heq
        simp only [Sum.map_inl, Sum.inl.injEq] at heq
        subst heq
        simp only [stmtNodeCount] at hidx ⊢
        have := ih idx (by omega) hsub
        omega
  | branch p q₁ q₂ ih₁ ih₂ =>
    cases idx with
    | zero =>
      simp only [localMicroDelta] at heq
      split_ifs at heq
      · simp only [Sum.inl.injEq] at heq; subst heq
        have := stmtNodeCount_pos q₁; have := stmtNodeCount_pos q₂
        simp [stmtNodeCount]; omega
      · simp only [Sum.inl.injEq] at heq; subst heq
        have := stmtNodeCount_pos q₂
        simp [stmtNodeCount]; omega
    | succ idx =>
      simp only [localMicroDelta] at heq
      split_ifs at heq with hq₁
      · cases hsub : (localMicroDelta q₁ idx v tops).1 with
        | inr _ => simp [hsub] at heq
        | inl j =>
          rw [hsub] at heq
          simp only [Sum.map_inl, Sum.inl.injEq] at heq; subst heq
          have := ih₁ idx hq₁ hsub
          simp [stmtNodeCount]; omega
      · cases hsub : (localMicroDelta q₂ (idx - stmtNodeCount q₁) v tops).1 with
        | inr _ => simp [hsub] at heq
        | inl j =>
          rw [hsub] at heq
          simp only [Sum.map_inl, Sum.inl.injEq] at heq; subst heq
          simp only [stmtNodeCount] at hidx ⊢
          have := ih₂ (idx - stmtNodeCount q₁) (by omega) hsub
          omega
  | goto _ => simp [localMicroDelta] at heq
  | halt => simp [localMicroDelta] at heq

/-- Global micro-transition function on `(MicroPC tm, var, tops)`. -/
def microDelta (tm : FinTM2) :
    MicroPC tm × tm.σ × (∀ k, Option (tm.Γ k)) →
      MicroPC tm × tm.σ × (∀ k, StackAct (tm.Γ k))
  | (none, v, _) => (none, v, fun _ => .keep)
  | (some ⟨l, idx⟩, v, tops) =>
    let res := localMicroDelta (tm.m l) idx.1 v tops
    let pc' : MicroPC tm :=
      match h : res.1 with
      | .inl idx' =>
        some ⟨l, ⟨idx', localMicroDelta_lt (tm.m l) idx.1 v tops idx.2 h⟩⟩
      | .inr l' =>
        l'.map (fun l'' => ⟨l'', ⟨0, stmtNodeCount_pos _⟩⟩)
    (pc', res.2.1, res.2.2)

/-- Execute one micro-step on `MicroCfg tm`. -/
def microStep (tm : FinTM2) (mc : MicroCfg tm) : MicroCfg tm :=
  let d := microDelta tm (mc.pc, mc.var, fun k => (mc.stk k).head?)
  ⟨d.1, d.2.1, fun k => (d.2.2 k).applyList (mc.stk k)⟩

/-- Iterate `microStep` `t` times. -/
def microStepN (tm : FinTM2) : ℕ → MicroCfg tm → MicroCfg tm
  | 0, mc => mc
  | t + 1, mc => microStepN tm t (microStep tm mc)

theorem microStep_stk_length_le (tm : FinTM2) (mc : MicroCfg tm) (k : tm.K) :
    ((microStep tm mc).stk k).length ≤ (mc.stk k).length + 1 :=
  StackAct.applyList_length_le _ _

theorem microStepN_stk_length_le (tm : FinTM2) (t : ℕ) (mc : MicroCfg tm) (k : tm.K) :
    ((microStepN tm t mc).stk k).length ≤ (mc.stk k).length + t := by
  induction t generalizing mc with
  | zero => simp [microStepN]
  | succ t ih =>
    simp only [microStepN]
    have h1 := microStep_stk_length_le tm mc k
    have h2 := ih (microStep tm mc)
    omega

theorem microStepN_add (tm : FinTM2) (a b : ℕ) (mc : MicroCfg tm) :
    microStepN tm (a + b) mc = microStepN tm b (microStepN tm a mc) := by
  induction a generalizing mc with
  | zero => simp [microStepN]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [microStepN]
    exact ih (microStep tm mc)

theorem microStepN_none (tm : FinTM2) (t : ℕ) (mc : MicroCfg tm) (hpc : mc.pc = none) :
    microStepN tm t mc = mc := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : microStep tm mc = mc := by
      rcases mc with ⟨pc, var, stk⟩
      simp only at hpc
      subst hpc
      simp [microStep, microDelta, StackAct.applyList]
    simp only [microStepN, hstep, ih]

private theorem microStep_of_local_inl (tm : FinTM2) (l : tm.Λ)
    (idx : Fin (stmtNodeCount (tm.m l))) (v v' : tm.σ) (S : ∀ k, List (tm.Γ k))
    (idx' : ℕ) (hidx' : idx' < stmtNodeCount (tm.m l))
    (acts : ∀ k, StackAct (tm.Γ k))
    (heq : localMicroDelta (tm.m l) idx.1 v (fun k => (S k).head?) = (.inl idx', v', acts)) :
    microStep tm ⟨some ⟨l, idx⟩, v, S⟩ =
      ⟨some ⟨l, ⟨idx', hidx'⟩⟩, v', fun k => (acts k).applyList (S k)⟩ := by
  simp only [microStep, microDelta, heq]
  congr 1
  split
  · rename_i j hj; rw [heq] at hj; simp only [Sum.inl.injEq] at hj; subst hj; rfl
  · rename_i l' hj; rw [heq] at hj; simp at hj

private theorem microStepN_stepAux_gen (tm : FinTM2) (l : tm.Λ)
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (ctx : ℕ → ℕ)
    (hctx_lt : ∀ idx, idx < stmtNodeCount q → ctx idx < stmtNodeCount (tm.m l))
    (hctx_eq : ∀ idx v tops, idx < stmtNodeCount q →
      localMicroDelta (tm.m l) (ctx idx) v tops =
        let res := localMicroDelta q idx v tops
        (res.1.map ctx id, res.2))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    microStepN tm (stmtOpsCount q v S)
        ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos q)⟩⟩, v, S⟩ =
      cfgToMicro tm (TM2.stepAux q v S) := by
  induction q generalizing ctx v S with
  | push k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _, microStepN]
    have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
        ⟨some ⟨l, ⟨ctx 1, hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)⟩⟩,
          v, Function.update S k (f v :: S k)⟩ := by
      have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
      simp only [localMicroDelta, Sum.map_inl] at heq
      apply (microStep_of_local_inl tm l ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩ v v S
        (ctx 1) (hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)) _ heq).trans
      congr 1
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [Function.update_self, StackAct.applyList]
      · simp [Function.update_of_ne hk, StackAct.applyList]
    rw [hstep]
    exact ih (fun i => ctx (i + 1))
      (fun i hi => hctx_lt (i + 1) (by simp [stmtNodeCount]; omega))
      (fun i v' tops hi => by
        have := hctx_eq (i + 1) v' tops (by simp [stmtNodeCount]; omega)
        simp only [localMicroDelta] at this
        rw [this]
        cases h : (localMicroDelta q i v' tops).1 <;> simp [h])
      v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _, microStepN]
    have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
        ⟨some ⟨l, ⟨ctx 1, hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)⟩⟩,
          f v (S k).head?, S⟩ := by
      have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
      simp only [localMicroDelta, Sum.map_inl] at heq
      apply (microStep_of_local_inl tm l ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩ v (f v (S k).head?) S
        (ctx 1) (hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)) _ heq).trans
      simp [StackAct.applyList]
    rw [hstep]
    exact ih (fun i => ctx (i + 1))
      (fun i hi => hctx_lt (i + 1) (by simp [stmtNodeCount]; omega))
      (fun i v' tops hi => by
        have := hctx_eq (i + 1) v' tops (by simp [stmtNodeCount]; omega)
        simp only [localMicroDelta] at this
        rw [this]
        cases h : (localMicroDelta q i v' tops).1 <;> simp [h])
      (f v (S k).head?) S
  | pop k f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _, microStepN]
    have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
        ⟨some ⟨l, ⟨ctx 1, hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)⟩⟩,
          f v (S k).head?, Function.update S k (S k).tail⟩ := by
      have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
      simp only [localMicroDelta, Sum.map_inl] at heq
      apply (microStep_of_local_inl tm l ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩ v (f v (S k).head?) S
        (ctx 1) (hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)) _ heq).trans
      congr 1
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [Function.update_self, StackAct.applyList]
      · simp [Function.update_of_ne hk, StackAct.applyList]
    rw [hstep]
    exact ih (fun i => ctx (i + 1))
      (fun i hi => hctx_lt (i + 1) (by simp [stmtNodeCount]; omega))
      (fun i v' tops hi => by
        have := hctx_eq (i + 1) v' tops (by simp [stmtNodeCount]; omega)
        simp only [localMicroDelta] at this
        rw [this]
        cases h : (localMicroDelta q i v' tops).1 <;> simp [h])
      (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [stmtOpsCount, TM2.stepAux]
    rw [Nat.add_comm 1 _, microStepN]
    have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
        ⟨some ⟨l, ⟨ctx 1, hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)⟩⟩,
          f v, S⟩ := by
      have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
      simp only [localMicroDelta, Sum.map_inl] at heq
      apply (microStep_of_local_inl tm l ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩ v (f v) S
        (ctx 1) (hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q; omega)) _ heq).trans
      simp [StackAct.applyList]
    rw [hstep]
    exact ih (fun i => ctx (i + 1))
      (fun i hi => hctx_lt (i + 1) (by simp [stmtNodeCount]; omega))
      (fun i v' tops hi => by
        have := hctx_eq (i + 1) v' tops (by simp [stmtNodeCount]; omega)
        simp only [localMicroDelta] at this
        rw [this]
        cases h : (localMicroDelta q i v' tops).1 <;> simp [h])
      (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stmtOpsCount, TM2.stepAux]
    cases hp : p v
    · simp only [Bool.cond_false]
      rw [Nat.add_comm 1 _, microStepN]
      have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
          ⟨some ⟨l, ⟨ctx (1 + stmtNodeCount q₁),
            hctx_lt (1 + stmtNodeCount q₁) (by simp [stmtNodeCount]; have := stmtNodeCount_pos q₂; omega)⟩⟩,
            v, S⟩ := by
        have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
        simp only [localMicroDelta, hp, Bool.false_eq_true, ↓reduceIte, Sum.map_inl] at heq
        simp only [microStep, microDelta, heq, StackAct.applyList]
        congr 1
        split
        · rename_i idx' h1; rw [heq] at h1; simp at h1; simp [h1]
        · rename_i l' h1; rw [heq] at h1; simp at h1
      rw [hstep]
      exact ih₂ (fun i => ctx (1 + stmtNodeCount q₁ + i))
        (fun i hi => hctx_lt (1 + stmtNodeCount q₁ + i) (by simp [stmtNodeCount]; omega))
        (fun i v' tops hi => by
          have := hctx_eq (1 + stmtNodeCount q₁ + i) v' tops (by simp [stmtNodeCount]; omega)
          have hnot : ¬ (stmtNodeCount q₁ + i < stmtNodeCount q₁) := by omega
          have hsub : stmtNodeCount q₁ + i - stmtNodeCount q₁ = i := by omega
          rw [Nat.add_assoc, Nat.add_comm 1 (stmtNodeCount q₁ + i)] at this ⊢
          simp only [localMicroDelta, hnot, ↓reduceIte, hsub] at this
          rw [this]
          cases h : (localMicroDelta q₂ i v' tops).1 <;> simp [h, Nat.add_assoc])
        v S
    · simp only [Bool.cond_true]
      rw [Nat.add_comm 1 _, microStepN]
      have hstep : microStep tm ⟨some ⟨l, ⟨ctx 0, hctx_lt 0 (stmtNodeCount_pos _)⟩⟩, v, S⟩ =
          ⟨some ⟨l, ⟨ctx 1, hctx_lt 1 (by simp [stmtNodeCount]; have := stmtNodeCount_pos q₁; omega)⟩⟩,
            v, S⟩ := by
        have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
        simp only [localMicroDelta, hp, ↓reduceIte, Sum.map_inl] at heq
        simp only [microStep, microDelta, heq, StackAct.applyList]
        congr 1
        split
        · rename_i idx' h1; rw [heq] at h1; simp at h1; simp [h1]
        · rename_i l' h1; rw [heq] at h1; simp at h1
      rw [hstep]
      exact ih₁ (fun i => ctx (1 + i))
        (fun i hi => hctx_lt (1 + i) (by simp [stmtNodeCount]; omega))
        (fun i v' tops hi => by
          have := hctx_eq (1 + i) v' tops (by simp [stmtNodeCount]; omega)
          rw [Nat.add_comm 1 i] at this ⊢
          simp only [localMicroDelta, hi, ↓reduceIte] at this
          rw [this]
          cases h : (localMicroDelta q₁ i v' tops).1 <;> simp [h, Nat.add_comm])
        v S
  | goto f =>
    simp only [stmtOpsCount, TM2.stepAux, microStepN]
    have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
    simp only [localMicroDelta, Sum.map_inr, id_eq] at heq
    simp only [microStep, microDelta, cfgToMicro, heq, StackAct.applyList]
    congr 1
    split
    · rename_i idx' h1; rw [heq] at h1; simp at h1
    · simp_all
  | halt =>
    simp only [stmtOpsCount, TM2.stepAux, microStepN]
    have heq := hctx_eq 0 v (fun k => (S k).head?) (stmtNodeCount_pos _)
    simp only [localMicroDelta, Sum.map_inr, id_eq] at heq
    simp only [microStep, microDelta, cfgToMicro, heq, StackAct.applyList]
    congr 1
    split
    · rename_i idx' h1; rw [heq] at h1; simp at h1
    · simp_all

theorem microStepN_stepAux (tm : FinTM2) (l : tm.Λ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    microStepN tm (stmtOpsCount (tm.m l) v S) (cfgToMicro tm ⟨some l, v, S⟩) =
      cfgToMicro tm (TM2.stepAux (tm.m l) v S) := by
  exact microStepN_stepAux_gen tm l (tm.m l) id
    (fun _ hi => hi)
    (fun idx v' tops _ => by
      apply Prod.ext
      · cases h : (localMicroDelta (tm.m l) idx v' tops).1 <;> simp [h]
      · rfl)
    v S

theorem microStepN_of_outputsInTime (tm : FinTM2) (l : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (T : ℕ) (h : TM2OutputsInTime tm l (some out) T) :
    microStepN tm (T * finTM2MaxOps tm) (cfgToMicro tm (initList tm l)) =
      cfgToMicro tm (haltList tm out) := by
  rcases h with ⟨⟨steps, hiter⟩, hle⟩
  have hrun : ∀ (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ),
      (flip Option.bind (TM2.step tm.m))^[t] (some c) = some c' →
      ∃ D ≤ t * finTM2MaxOps tm, microStepN tm D (cfgToMicro tm c) = cfgToMicro tm c' := by
    intro t
    induction t with
    | zero =>
      intro c c' hc
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hc
      subst hc
      exact ⟨0, by simp, rfl⟩
    | succ t ih =>
      intro c c' hc
      rw [Function.iterate_succ_apply] at hc
      simp only [flip, Option.bind_some] at hc
      cases hstep : TM2.step tm.m c with
      | none =>
        rw [hstep] at hc
        have hnone : ∀ n, (flip Option.bind (TM2.step tm.m))^[n] none = none := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply, flip, Option.bind_none, ihn]
        rw [hnone] at hc
        cases hc
      | some c₁ =>
        rw [hstep] at hc
        obtain ⟨D₂, hD₂_le, hD₂_eq⟩ := ih c₁ c' hc
        rcases c with ⟨cl, cv, cS⟩
        cases cl with
        | none => simp [TM2.step] at hstep
        | some l₀ =>
          simp only [TM2.step, Option.some.injEq] at hstep
          subst hstep
          have hD₁_le : stmtOpsCount (tm.m l₀) cv cS ≤ finTM2MaxOps tm :=
            finTM2_step_ops_le tm l₀ cv cS
          have hD₁_eq := microStepN_stepAux tm l₀ cv cS
          refine ⟨stmtOpsCount (tm.m l₀) cv cS + D₂, ?_, ?_⟩
          · rw [Nat.succ_mul]; omega
          · rw [microStepN_add, hD₁_eq, hD₂_eq]
  obtain ⟨D, hD_le, hD_eq⟩ := hrun steps (initList tm l) (haltList tm out) hiter
  have hD_le_T : D ≤ T * finTM2MaxOps tm :=
    le_trans hD_le (Nat.mul_le_mul_right _ hle)
  have hadd : D + (T * finTM2MaxOps tm - D) = T * finTM2MaxOps tm := Nat.add_sub_of_le hD_le_T
  rw [← hadd, microStepN_add, hD_eq, microStepN_none]
  simp [cfgToMicro, haltList]

/-- Total width bound on the input and output stacks after `t` padded steps. -/
theorem finTM2_width_le (tm : FinTM2) (t : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    ((finTM2StepN tm t c).stk tm.k₀).length + ((finTM2StepN tm t c).stk tm.k₁).length ≤
      (c.stk tm.k₀).length + (c.stk tm.k₁).length + 2 * t * finTM2MaxPush tm := by
  have h0 := finTM2_steps_stk_length_le tm t c tm.k₀
  have h1 := finTM2_steps_stk_length_le tm t c tm.k₁
  rw [Nat.mul_assoc]
  omega

/-- If the `Option`-iterated `TM2.step` reaches `some c'` in `t` steps, then `finTM2StepN`
reaches `c'` in `t` steps. -/
theorem finTM2StepN_eq_of_iterate (tm : FinTM2) (t : ℕ) (c c' : TM2.Cfg tm.Γ tm.Λ tm.σ)
    (h : (flip Option.bind (TM2.step tm.m))^[t] (some c) = some c') :
    finTM2StepN tm t c = c' := by
  induction t generalizing c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    simp only [flip, Option.bind_some] at h
    cases hstep : TM2.step tm.m c with
    | none =>
      rw [hstep] at h
      have hnone : ∀ n, (flip Option.bind (TM2.step tm.m))^[n] none = none := by
        intro n
        induction n with
        | zero => rfl
        | succ n ihn => rw [Function.iterate_succ_apply, flip, Option.bind_none, ihn]
      rw [hnone] at h
      cases h
    | some c₁ =>
      rw [hstep] at h
      simp only [finTM2StepN, finTM2Step, hstep, Option.getD_some]
      exact ih c₁ h

/-- `haltList` is a fixed point of `finTM2StepN`. -/
theorem finTM2StepN_haltList (tm : FinTM2) (t : ℕ) (out : List (tm.Γ tm.k₁)) :
    finTM2StepN tm t (haltList tm out) = haltList tm out := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [finTM2StepN, finTM2Step, haltList, TM2.step, Option.getD]
    exact ih

/-- Additive law for `finTM2StepN`. -/
theorem finTM2StepN_add (tm : FinTM2) (a b : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    finTM2StepN tm (a + b) c = finTM2StepN tm b (finTM2StepN tm a c) := by
  induction a generalizing c with
  | zero => simp [finTM2StepN]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [finTM2StepN]
    exact ih (finTM2Step tm c)

/-- Bridge from `TM2OutputsInTime` to `finTM2StepN`: if `tm` outputs `out` within `m` steps,
then the padded run at time `m` is `haltList tm out`. -/
theorem finTM2StepN_of_outputsInTime (tm : FinTM2) (l : List (tm.Γ tm.k₀))
    (out : List (tm.Γ tm.k₁)) (m : ℕ) (h : TM2OutputsInTime tm l (some out) m) :
    finTM2StepN tm m (initList tm l) = haltList tm out := by
  rcases h with ⟨⟨steps, hiter⟩, hle⟩
  have h1 := finTM2StepN_eq_of_iterate tm steps (initList tm l) (haltList tm out) hiter
  have hadd : steps + (m - steps) = m := Nat.add_sub_of_le hle
  rw [← hadd]
  erw [finTM2StepN_add, h1, finTM2StepN_haltList]

/-- Width bound from `initList tm l` (safe whether `tm.k₀ = tm.k₁` or `tm.k₀ ≠ tm.k₁`). -/
theorem finTM2_width_le_initList (tm : FinTM2) (t : ℕ) (l : List (tm.Γ tm.k₀)) :
    ((finTM2StepN tm t (initList tm l)).stk tm.k₀).length +
      ((finTM2StepN tm t (initList tm l)).stk tm.k₁).length ≤
      2 * l.length + 2 * t * finTM2MaxPush tm := by
  have hw := finTM2_width_le tm t (initList tm l)
  have hk₀ : ((initList tm l).stk tm.k₀).length = l.length := by
    simp [initList]
  have hk₁ : ((initList tm l).stk tm.k₁).length ≤ l.length := by
    by_cases h : tm.k₁ = tm.k₀
    · simp [initList, h]
      have hlen : ∀ {α β : Type} (heq : α = β) (x : List α),
          (cast (congrArg List heq) x).length = x.length := by
        rintro α _ rfl x; rfl
      rw [hlen (congrArg tm.Γ h.symm)]
    · simp [initList, h]
  omega

/-- Total width bound across all stacks `k : tm.K` from `initList tm l`:
`∑ k, (stk k).length ≤ l.length + Fintype.card tm.K * t * finTM2MaxPush tm`. -/
theorem finTM2_total_width_le_initList (tm : FinTM2) (t : ℕ) (l : List (tm.Γ tm.k₀)) :
    letI := tm.kFin
    ∑ k : tm.K, ((finTM2StepN tm t (initList tm l)).stk k).length ≤
      l.length + Fintype.card tm.K * t * finTM2MaxPush tm := by
  let _ := tm.kFin
  have hsum : ∑ k : tm.K, ((finTM2StepN tm t (initList tm l)).stk k).length ≤
      ∑ k : tm.K, (((initList tm l).stk k).length + t * finTM2MaxPush tm) :=
    Finset.sum_le_sum fun k _ => finTM2_steps_stk_length_le tm t (initList tm l) k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hinit : ∑ k : tm.K, ((initList tm l).stk k).length = l.length := by
    rw [Finset.sum_eq_single tm.k₀]
    · simp [initList]
    · intro k _ hk
      simp [initList, hk]
    · intro hk
      exact absurd (Finset.mem_univ tm.k₀) hk
  rw [hinit] at hsum
  rw [Nat.mul_assoc]
  exact hsum

/-!
## Gate-Level Tableau Simulation (`tm2_to_polyCircuitFamily_of_fintype`)
-/

section GateTableau

variable (tm : FinTM2)
variable [hΓFin : ∀ k, Fintype (tm.Γ k)]
variable [hΛDec : DecidableEq tm.Λ] [hσDec : DecidableEq tm.σ]
variable [hΓDec : ∀ k, DecidableEq (tm.Γ k)]

local instance : Fintype tm.K := tm.kFin
local instance : Fintype tm.Λ := tm.ΛFin
local instance : Fintype tm.σ := tm.σFin

abbrev MicroGuard : Type :=
  MicroPC tm × tm.σ × (∀ k : tm.K, Option (tm.Γ k))

abbrev StkWireIdx (W : ℕ) : Type :=
  Sigma fun k : tm.K => Fin W × Option (tm.Γ k)

omit hΛDec hσDec hΓDec in
theorem card_stkWireIdx (W : ℕ) :
    Fintype.card (StkWireIdx tm W) = W * ∑ k : tm.K, Fintype.card (Option (tm.Γ k)) := by
  simp only [StkWireIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.mul_sum]

structure WireState (W : ℕ) where
  pc : MicroPC tm → ℕ
  var : tm.σ → ℕ
  stk : ∀ k : tm.K, Fin W → Option (tm.Γ k) → ℕ

def WireState.Valid {n W : ℕ} (P : Prog n) (inp : Fin n → Bool)
    (ws : WireState tm W) (mc : MicroCfg tm) : Prop :=
  (∀ p : MicroPC tm, ws.pc p < P.size ∧ P.val inp (ws.pc p) = decide (mc.pc = p)) ∧
  (∀ v : tm.σ, ws.var v < P.size ∧ P.val inp (ws.var v) = decide (mc.var = v)) ∧
  (∀ (k : tm.K) (pos : Fin W) (s : Option (tm.Γ k)),
    ws.stk k pos s < P.size ∧ P.val inp (ws.stk k pos s) = decide ((mc.stk k)[pos.1]? = s))

omit hΓFin in
theorem WireState.Valid.mono {n W : ℕ} {P P' : Prog n} {inp : Fin n → Bool}
    {ws : WireState tm W} {mc : MicroCfg tm}
    (hsub : P.Subprog P') (hv : WireState.Valid tm P inp ws mc) :
    WireState.Valid tm P' inp ws mc := by
  refine ⟨fun p => ?_, fun v => ?_, fun k pos s => ?_⟩
  · rcases hv.1 p with ⟨hlt, heq⟩
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩
  · rcases hv.2.1 v with ⟨hlt, heq⟩
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩
  · rcases hv.2.2 k pos s with ⟨hlt, heq⟩
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩

noncomputable def buildInitState (inAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) :
    Prog n × WireState tm W :=
  let resPC := Prog.buildFintype (MicroPC tm)
    (fun P p => P.pushConst (decide (some ⟨tm.main, ⟨0, stmtNodeCount_pos _⟩⟩ = p)))
    (Prog.empty n)
  let resVar := Prog.buildFintype tm.σ
    (fun P v => P.pushConst (decide (tm.initialState = v)))
    resPC.1
  let resStk := Prog.buildFintype (StkWireIdx tm W)
    (fun P idx =>
      let k := idx.1
      let pos := idx.2.1
      let s := idx.2.2
      if hk : k = tm.k₀ then
        if hpos : pos.1 < n then
          match s with
          | none => P.pushConst false
          | some sym =>
            if inAlpha (cast (congrArg tm.Γ hk) sym) then
              P.pushInput ⟨pos.1, hpos⟩
            else
              let (P₁, w) := P.pushInput ⟨pos.1, hpos⟩
              P₁.pushNot w
        else P.pushConst s.isNone
      else P.pushConst s.isNone)
    resVar.1
  (resStk.1, ⟨resPC.2, resVar.2, fun k pos s => resStk.2 ⟨k, (pos, s)⟩⟩)

theorem buildInitState_spec (inAlpha : tm.Γ tm.k₀ ≃ Bool) (n W : ℕ) (inp : Fin n → Bool) :
    let res := buildInitState tm inAlpha n W
    let l := (List.ofFn inp).map inAlpha.invFun
    res.1.size ≤
      2 * Fintype.card (MicroPC tm) + 2 * Fintype.card tm.σ + 2 * Fintype.card (StkWireIdx tm W) ∧
    WireState.Valid tm res.1 inp res.2 (cfgToMicro tm (initList tm l)) := by
  dsimp only [buildInitState]
  set l := (List.ofFn inp).map inAlpha.invFun
  have hPC := Prog.buildFintype_spec (MicroPC tm)
    (fun P p => P.pushConst (decide (some ⟨tm.main, ⟨0, stmtNodeCount_pos _⟩⟩ = p))) 2
    (Prog.empty n) inp
    (fun p => decide (some ⟨tm.main, ⟨0, stmtNodeCount_pos _⟩⟩ = p))
    (fun P p _ => by
      refine ⟨P.pushConst_subprog _, ?_, ?_, P.pushConst_val _ inp⟩
      · simp [Prog.pushConst, Prog.pushGate]
      · simp [Prog.pushConst, Prog.pushGate])
  set P_PC := (Prog.buildFintype (MicroPC tm)
    (fun P p => P.pushConst (decide (some ⟨tm.main, ⟨0, stmtNodeCount_pos _⟩⟩ = p)))
    (Prog.empty n)).1
  have hVar := Prog.buildFintype_spec tm.σ
    (fun P v => P.pushConst (decide (tm.initialState = v))) 2
    P_PC inp (fun v => decide (tm.initialState = v))
    (fun P v _ => by
      refine ⟨P.pushConst_subprog _, ?_, ?_, P.pushConst_val _ inp⟩
      · simp [Prog.pushConst, Prog.pushGate]
      · simp [Prog.pushConst, Prog.pushGate])
  set P_Var := (Prog.buildFintype tm.σ
    (fun P v => P.pushConst (decide (tm.initialState = v))) P_PC).1
  have hStk := Prog.buildFintype_spec (StkWireIdx tm W)
    (fun P idx =>
      let k := idx.1
      let pos := idx.2.1
      let s := idx.2.2
      if hk : k = tm.k₀ then
        if hpos : pos.1 < n then
          match s with
          | none => P.pushConst false
          | some sym =>
            if inAlpha (cast (congrArg tm.Γ hk) sym) then
              P.pushInput ⟨pos.1, hpos⟩
            else
              let (P₁, w) := P.pushInput ⟨pos.1, hpos⟩
              P₁.pushNot w
        else P.pushConst s.isNone
      else P.pushConst s.isNone) 2
    P_Var inp
    (fun idx => decide (((cfgToMicro tm (initList tm l)).stk idx.1)[idx.2.1.1]? = idx.2.2))
    (fun P idx _ => by
      rcases idx with ⟨k, pos, s⟩
      dsimp only
      by_cases hk : k = tm.k₀
      · subst hk
        simp only [↓reduceDIte, cast_eq, cfgToMicro, initList]
        by_cases hpos : pos.1 < n
        · simp only [hpos, ↓reduceDIte]
          cases s with
          | none =>
            refine ⟨P.pushConst_subprog false, ?_, ?_, ?_⟩
            · simp [Prog.pushConst, Prog.pushGate]
            · simp [Prog.pushConst, Prog.pushGate]
            · simp [Prog.pushConst_val, l, hpos]
          | some sym =>
            by_cases hsym : inAlpha sym = true
            · simp only [hsym, ↓reduceIte]
              refine ⟨P.pushInput_subprog _, ?_, ?_, ?_⟩
              · simp [Prog.pushInput, Prog.pushGate]
              · simp [Prog.pushInput, Prog.pushGate]
              · rw [P.pushInput_val]
                cases hbin : inp ⟨pos.1, hpos⟩
                · simp [l, hpos, hbin]
                  intro h; have := inAlpha.symm_apply_eq.mp h; simp [hsym] at this
                · simp [l, hpos, hbin]
                  exact inAlpha.symm_apply_eq.mpr hsym.symm
            · simp only [hsym, Bool.false_eq_true, ↓reduceIte]
              have hsub1 := P.pushInput_subprog ⟨pos.1, hpos⟩
              have hsub2 := (P.pushInput ⟨pos.1, hpos⟩).1.pushNot_subprog (P.pushInput ⟨pos.1, hpos⟩).2
              refine ⟨hsub1.trans hsub2, ?_, ?_, ?_⟩
              · simp [Prog.pushNot, Prog.pushInput, Prog.pushGate]
              · simp [Prog.pushNot, Prog.pushInput, Prog.pushGate]
              · rw [Prog.pushNot_val, P.pushInput_val]
                have hsymF : inAlpha sym = false := Bool.eq_false_iff.mpr hsym
                cases hbin : inp ⟨pos.1, hpos⟩
                · simp [l, hpos, hbin]
                  exact inAlpha.symm_apply_eq.mpr hsymF.symm
                · simp [l, hpos, hbin]
                  intro h; have := inAlpha.symm_apply_eq.mp h; simp [hsymF] at this
        · simp only [hpos, ↓reduceDIte]
          refine ⟨P.pushConst_subprog _, ?_, ?_, ?_⟩
          · simp [Prog.pushConst, Prog.pushGate]
          · simp [Prog.pushConst, Prog.pushGate]
          · rw [P.pushConst_val]
            have hlen : l.length ≤ pos.1 := by simp [l]; omega
            simp [List.getElem?_eq_none hlen]
            cases s <;> simp
      · simp only [hk, ↓reduceDIte]
        refine ⟨P.pushConst_subprog _, ?_, ?_, ?_⟩
        · simp [Prog.pushConst, Prog.pushGate]
        · simp [Prog.pushConst, Prog.pushGate]
        · rw [P.pushConst_val]
          simp only [cfgToMicro, initList, hk, ↓reduceDIte, List.getElem?_nil]
          cases s <;> simp)
  rcases hPC with ⟨_, hPC_sz, hPC_val⟩
  rcases hVar with ⟨hVar_sub, hVar_sz, hVar_val⟩
  rcases hStk with ⟨hStk_sub, hStk_sz, hStk_val⟩
  refine ⟨?_, ⟨fun p => ?_, fun v => ?_, fun k pos s => ?_⟩⟩
  · dsimp only [P_PC, P_Var] at hPC_sz hVar_sz hStk_sz ⊢
    simp only [Prog.empty] at hPC_sz hVar_sz hStk_sz ⊢
    omega
  · rcases hPC_val p with ⟨hlt, heq⟩
    have hsub := hVar_sub.trans hStk_sub
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩
  · rcases hVar_val v with ⟨hlt, heq⟩
    exact ⟨lt_of_lt_of_le hlt hStk_sub.1, (hStk_sub.val_eq inp hlt).trans heq⟩
  · exact hStk_val ⟨k, (pos, s)⟩

private theorem list_any_decide_eq_and {α : Type*} [DecidableEq α]
    (xs : List α) (x : α) (hx : x ∈ xs) (F : α → Bool) :
    xs.any (fun g => decide (x = g) && F g) = F x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.any_cons]
    rcases List.mem_cons.mp hx with rfl | hy
    · simp
    · by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, ih hy]

private theorem applyList_getElem? {α : Type*} (act : StackAct α) (xs : List α)
    (W : ℕ) (pos : Fin W) (hlen : xs.length < W) :
    (act.applyList xs)[pos.1]? =
      match act with
      | .keep => xs[pos.1]?
      | .push a => if pos.1 = 0 then some a else xs[pos.1 - 1]?
      | .pop => if pos.1 + 1 < W then xs[pos.1 + 1]? else none := by
  cases act with
  | keep => rfl
  | push a =>
    simp only [StackAct.applyList]
    cases h : pos.1 with
    | zero => simp
    | succ m => simp
  | pop =>
    simp only [StackAct.applyList]
    have htail : xs.tail[pos.1]? = xs[pos.1 + 1]? := by
      cases xs with
      | nil => simp
      | cons _ _ => simp
    rw [htail]
    split_ifs with h1
    · rfl
    · exact List.getElem?_eq_none (le_of_lt (lt_of_lt_of_le hlen (Nat.not_lt.mp h1)))

noncomputable def buildMicroStep {n : ℕ} (W : ℕ) (hW : 0 < W)
    (P₀ : Prog n) (ws : WireState tm W) : Prog n × WireState tm W :=
  let kList : List tm.K := Finset.univ.toList
  let guardList : List (MicroGuard tm) := Finset.univ.toList
  let resG := Prog.buildFintype (MicroGuard tm)
    (fun P g =>
      let p := g.1
      let v := g.2.1
      let tops := g.2.2
      P.pushAndList (ws.pc p :: ws.var v :: kList.map (fun k => ws.stk k ⟨0, hW⟩ (tops k))))
    P₀
  let guardW := resG.2
  let resPC := Prog.buildFintype (MicroPC tm)
    (fun P p' =>
      P.pushOrList ((guardList.filter (fun g => decide ((microDelta tm g).1 = p'))).map guardW))
    resG.1
  let resVar := Prog.buildFintype tm.σ
    (fun P v' =>
      P.pushOrList ((guardList.filter (fun g => decide ((microDelta tm g).2.1 = v'))).map guardW))
    resPC.1
  let (P_f, falseW) := resVar.1.pushConst false
  let (P_t, trueW) := P_f.pushConst true
  let resStk := Prog.buildFintype (StkWireIdx tm W)
    (fun P idx =>
      let k := idx.1
      let pos := idx.2.1
      let s := idx.2.2
      let srcWire (act : StackAct (tm.Γ k)) : ℕ :=
        match act with
        | .keep => ws.stk k pos s
        | .push a =>
          if pos.1 = 0 then (if decide (some a = s) then trueW else falseW)
          else ws.stk k ⟨pos.1 - 1, by omega⟩ s
        | .pop =>
          if h1 : pos.1 + 1 < W then ws.stk k ⟨pos.1 + 1, h1⟩ s
          else (if s.isNone then trueW else falseW)
      P.pushMuxByMatch (guardList.map (fun g => (guardW g, srcWire ((microDelta tm g).2.2 k)))))
    P_t
  (resStk.1, ⟨resPC.2, resVar.2, fun k pos s => resStk.2 ⟨k, (pos, s)⟩⟩)

def stepGateBudget (W : ℕ) : ℕ :=
  Fintype.card (MicroGuard tm) * (Fintype.card tm.K + 3) +
  Fintype.card (MicroPC tm) * (Fintype.card (MicroGuard tm) + 1) +
  Fintype.card tm.σ * (Fintype.card (MicroGuard tm) + 1) +
  2 +
  W * (∑ k : tm.K, Fintype.card (Option (tm.Γ k))) * (2 * Fintype.card (MicroGuard tm) + 1)

theorem buildMicroStep_spec {n : ℕ} (W : ℕ) (hW : 0 < W)
    (P₀ : Prog n) (inp : Fin n → Bool) (ws : WireState tm W) (mc : MicroCfg tm)
    (hvalid : WireState.Valid tm P₀ inp ws mc)
    (hlen : ∀ k : tm.K, (mc.stk k).length < W) :
    let res := buildMicroStep tm W hW P₀ ws
    P₀.Subprog res.1 ∧
    res.1.size ≤ P₀.size + stepGateBudget tm W ∧
    WireState.Valid tm res.1 inp res.2 (microStep tm mc) := by
  dsimp only [buildMicroStep]
  set kList : List tm.K := Finset.univ.toList
  set guardList : List (MicroGuard tm) := Finset.univ.toList
  set g₀ : MicroGuard tm := (mc.pc, mc.var, fun k => (mc.stk k).head?)
  have hkList_len : kList.length = Fintype.card tm.K := Finset.length_toList _
  have hguardList_len : guardList.length = Fintype.card (MicroGuard tm) := Finset.length_toList _
  have hg₀_mem : g₀ ∈ guardList := by simp [guardList]
  have hG := Prog.buildFintype_spec (MicroGuard tm)
    (fun P g =>
      P.pushAndList (ws.pc g.1 :: ws.var g.2.1 :: kList.map (fun k => ws.stk k ⟨0, hW⟩ (g.2.2 k))))
    (Fintype.card tm.K + 3) P₀ inp (fun g => decide (g₀ = g))
    (fun P g hP => by
      have hws : ∀ w ∈ (ws.pc g.1 :: ws.var g.2.1 :: kList.map (fun k => ws.stk k ⟨0, hW⟩ (g.2.2 k))),
          w < P.size := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw1
        · exact lt_of_lt_of_le (hvalid.1 g.1).1 hP.1
        · rcases List.mem_cons.mp hw1 with rfl | hw2
          · exact lt_of_lt_of_le (hvalid.2.1 g.2.1).1 hP.1
          · rcases List.mem_map.mp hw2 with ⟨k, _, rfl⟩
            exact lt_of_lt_of_le (hvalid.2.2 k ⟨0, hW⟩ (g.2.2 k)).1 hP.1
      rcases P.pushAndList_spec _ hws with ⟨hsub, hlt, hsz, hval⟩
      refine ⟨hsub, hlt, ?_, ?_⟩
      · simp only [List.length_cons, List.length_map, hkList_len] at hsz; omega
      · rw [hval inp, List.all_cons, List.all_cons, List.all_map]
        rw [hP.val_eq inp (hvalid.1 g.1).1, (hvalid.1 g.1).2]
        rw [hP.val_eq inp (hvalid.2.1 g.2.1).1, (hvalid.2.1 g.2.1).2]
        have hstk_all : (kList.all (fun k => P.val inp (ws.stk k ⟨0, hW⟩ (g.2.2 k)))) =
            decide ((fun k => (mc.stk k).head?) = g.2.2) := by
          by_cases heq : (fun k => (mc.stk k).head?) = g.2.2
          · rw [← heq]
            simp only [decide_true, List.all_eq_true]
            intro k _
            rw [hP.val_eq inp (hvalid.2.2 k ⟨0, hW⟩ _).1, (hvalid.2.2 k ⟨0, hW⟩ _).2]
            simp [List.head?_eq_getElem?]
          · simp only [heq, decide_false]
            apply Bool.eq_false_iff.mpr
            intro hall
            rw [List.all_eq_true] at hall
            apply heq
            funext k
            have hk := hall k (by simp [kList])
            rw [hP.val_eq inp (hvalid.2.2 k ⟨0, hW⟩ _).1, (hvalid.2.2 k ⟨0, hW⟩ _).2] at hk
            simp only [decide_eq_true_eq] at hk
            rw [List.head?_eq_getElem?]
            exact hk
        dsimp only [Function.comp_def]
        rw [hstk_all]
        by_cases h1 : mc.pc = g.1 <;> by_cases h2 : mc.var = g.2.1 <;>
          by_cases h3 : (fun k => (mc.stk k).head?) = g.2.2 <;>
          simp [g₀, h1, h2, h3, Prod.ext_iff])
  rcases hG with ⟨hG_sub, hG_sz, hG_val⟩
  set P_G := (Prog.buildFintype (MicroGuard tm) _ P₀).1
  set guardW := (Prog.buildFintype (MicroGuard tm) _ P₀).2
  have hPC := Prog.buildFintype_spec (MicroPC tm)
    (fun P p' =>
      P.pushOrList ((guardList.filter (fun g => decide ((microDelta tm g).1 = p'))).map guardW))
    (Fintype.card (MicroGuard tm) + 1) P_G inp (fun p' => decide ((microStep tm mc).pc = p'))
    (fun P p' hP => by
      have hws : ∀ w ∈ ((guardList.filter (fun g => decide ((microDelta tm g).1 = p'))).map guardW),
          w < P.size := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨g, _, rfl⟩
        exact lt_of_lt_of_le (hG_val g).1 hP.1
      rcases P.pushOrList_spec _ hws with ⟨hsub, hlt, hsz, hval⟩
      refine ⟨hsub, hlt, ?_, ?_⟩
      · have hflen : (guardList.filter (fun g => decide ((microDelta tm g).1 = p'))).length ≤
            guardList.length := List.length_filter_le _ _
        simp only [List.length_map, hguardList_len] at hsz hflen
        omega
      · rw [hval inp, List.any_map, List.any_filter]
        dsimp only [Function.comp_def]
        have hcongr : guardList.any (fun x => decide ((microDelta tm x).1 = p') && P.val inp (guardW x)) =
            guardList.any (fun x => decide (g₀ = x) && decide ((microDelta tm x).1 = p')) := by
          congr 1; funext x
          rw [hP.val_eq inp (hG_val x).1, (hG_val x).2]
          exact Bool.and_comm _ _
        rw [hcongr, list_any_decide_eq_and guardList g₀ hg₀_mem]
        rfl)
  rcases hPC with ⟨hPC_sub, hPC_sz, hPC_val⟩
  set P_PC := (Prog.buildFintype (MicroPC tm) _ P_G).1
  have hVar := Prog.buildFintype_spec tm.σ
    (fun P v' =>
      P.pushOrList ((guardList.filter (fun g => decide ((microDelta tm g).2.1 = v'))).map guardW))
    (Fintype.card (MicroGuard tm) + 1) P_PC inp (fun v' => decide ((microStep tm mc).var = v'))
    (fun P v' hP => by
      have hws : ∀ w ∈ ((guardList.filter (fun g => decide ((microDelta tm g).2.1 = v'))).map guardW),
          w < P.size := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨g, _, rfl⟩
        exact lt_of_lt_of_le (hG_val g).1 (hPC_sub.trans hP).1
      rcases P.pushOrList_spec _ hws with ⟨hsub, hlt, hsz, hval⟩
      refine ⟨hsub, hlt, ?_, ?_⟩
      · have hflen : (guardList.filter (fun g => decide ((microDelta tm g).2.1 = v'))).length ≤
            guardList.length := List.length_filter_le _ _
        simp only [List.length_map, hguardList_len] at hsz hflen
        omega
      · rw [hval inp, List.any_map, List.any_filter]
        dsimp only [Function.comp_def]
        have hcongr : guardList.any (fun x => decide ((microDelta tm x).2.1 = v') && P.val inp (guardW x)) =
            guardList.any (fun x => decide (g₀ = x) && decide ((microDelta tm x).2.1 = v')) := by
          congr 1; funext x
          rw [hP.val_eq inp (lt_of_lt_of_le (hG_val x).1 hPC_sub.1),
              hPC_sub.val_eq inp (hG_val x).1, (hG_val x).2]
          exact Bool.and_comm _ _
        rw [hcongr, list_any_decide_eq_and guardList g₀ hg₀_mem]
        rfl)
  rcases hVar with ⟨hVar_sub, hVar_sz, hVar_val⟩
  set P_Var := (Prog.buildFintype tm.σ _ P_PC).1
  set P_f := (P_Var.pushConst false).1
  set falseW := (P_Var.pushConst false).2
  set P_t := (P_f.pushConst true).1
  set trueW := (P_f.pushConst true).2
  have hsub_f : P_Var.Subprog P_f := P_Var.pushConst_subprog false
  have hsub_t : P_f.Subprog P_t := P_f.pushConst_subprog true
  have hfalse_lt : falseW < P_t.size := by
    refine lt_of_lt_of_le ?_ hsub_t.1
    simp [falseW, P_f, Prog.pushConst, Prog.pushGate]
  have htrue_lt : trueW < P_t.size := by
    simp [trueW, P_t, Prog.pushConst, Prog.pushGate]
  have hfalse_val : P_t.val inp falseW = false :=
    (hsub_t.val_eq inp (by simp [falseW, P_f, Prog.pushConst, Prog.pushGate])).trans
      (P_Var.pushConst_val false inp)
  have htrue_val : P_t.val inp trueW = true := P_f.pushConst_val true inp
  have hPt_sz : P_t.size = P_Var.size + 2 := by
    simp [P_t, P_f, Prog.pushConst, Prog.pushGate]
  have hP0_Pt : P₀.Subprog P_t := ((hG_sub.trans hPC_sub).trans hVar_sub).trans (hsub_f.trans hsub_t)
  set P_Var := (Prog.buildFintype tm.σ
    (fun P v => P.pushConst (decide (tm.initialState = v))) P_PC).1
  have hStk := Prog.buildFintype_spec (StkWireIdx tm W)
    (fun P idx =>
      let k := idx.1
      let pos := idx.2.1
      let s := idx.2.2
      let srcWire (act : StackAct (tm.Γ k)) : ℕ :=
        match act with
        | .keep => ws.stk k pos s
        | .push a =>
          if pos.1 = 0 then (if decide (some a = s) then trueW else falseW)
          else ws.stk k ⟨pos.1 - 1, by omega⟩ s
        | .pop =>
          if h1 : pos.1 + 1 < W then ws.stk k ⟨pos.1 + 1, h1⟩ s
          else (if s.isNone then trueW else falseW)
      P.pushMuxByMatch (guardList.map (fun g => (guardW g, srcWire ((microDelta tm g).2.2 k)))))
    (2 * Fintype.card (MicroGuard tm) + 1) P_t inp
    (fun idx => decide (((microStep tm mc).stk idx.1)[idx.2.1.1]? = idx.2.2))
    (fun P idx hP => by
      rcases idx with ⟨k, pos, s⟩
      dsimp only
      set srcWire : StackAct (tm.Γ k) → ℕ := fun act =>
        match act with
        | .keep => ws.stk k pos s
        | .push a =>
          if pos.1 = 0 then (if decide (some a = s) then trueW else falseW)
          else ws.stk k ⟨pos.1 - 1, by omega⟩ s
        | .pop =>
          if h1 : pos.1 + 1 < W then ws.stk k ⟨pos.1 + 1, h1⟩ s
          else (if s.isNone then trueW else falseW)
      have hsrc_lt : ∀ act, srcWire act < P_t.size := by
        intro act
        cases act with
        | keep => exact lt_of_lt_of_le (hvalid.2.2 k pos s).1 hP0_Pt.1
        | push a =>
          dsimp only [srcWire]
          split_ifs
          · exact htrue_lt
          · exact hfalse_lt
          · exact lt_of_lt_of_le (hvalid.2.2 k ⟨pos.1 - 1, by omega⟩ s).1 hP0_Pt.1
        | pop =>
          dsimp only [srcWire]
          split_ifs with h1
          · exact lt_of_lt_of_le (hvalid.2.2 k ⟨pos.1 + 1, h1⟩ s).1 hP0_Pt.1
          · exact htrue_lt
          · exact hfalse_lt
      have hpairs : ∀ p ∈ guardList.map (fun g => (guardW g, srcWire ((microDelta tm g).2.2 k))),
          p.1 < P.size ∧ p.2 < P.size := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨g, _, rfl⟩
        exact ⟨lt_of_lt_of_le (hG_val g).1 ((hPC_sub.trans hVar_sub).trans (hsub_f.trans hsub_t) |>.trans hP).1,
               lt_of_lt_of_le (hsrc_lt _) hP.1⟩
      rcases P.pushMuxByMatch_spec _ hpairs with ⟨hsub, hlt, hsz, hval⟩
      refine ⟨hsub, hlt, ?_, ?_⟩
      · simp only [List.length_map, hguardList_len] at hsz; dsimp only [srcWire] at hsz ⊢; omega
      · rw [hval inp, List.any_map]
        dsimp only [Function.comp_def]
        have hcongr : guardList.any (fun x => P.val inp (guardW x) && P.val inp (srcWire ((microDelta tm x).2.2 k))) =
            guardList.any (fun x => decide (g₀ = x) && P.val inp (srcWire ((microDelta tm x).2.2 k))) := by
          congr 1; funext x
          have hxg := lt_of_lt_of_le (hG_val x).1 ((hPC_sub.trans hVar_sub).trans (hsub_f.trans hsub_t)).1
          rw [hP.val_eq inp hxg,
              ((hPC_sub.trans hVar_sub).trans (hsub_f.trans hsub_t)).val_eq inp (hG_val x).1,
              (hG_val x).2]
        rw [hcongr, list_any_decide_eq_and guardList g₀ hg₀_mem]
        have hsrc_val : P.val inp (srcWire ((microDelta tm g₀).2.2 k)) =
            decide (((microStep tm mc).stk k)[pos.1]? = s) := by
          have hP0_P : P₀.Subprog P := hP0_Pt.trans hP
          have hact : ((microStep tm mc).stk k) = ((microDelta tm g₀).2.2 k).applyList (mc.stk k) := rfl
          rw [hact, applyList_getElem? _ (mc.stk k) W pos (hlen k)]
          cases (microDelta tm g₀).2.2 k with
          | keep =>
            exact (hP0_P.val_eq inp (hvalid.2.2 k pos s).1).trans (hvalid.2.2 k pos s).2
          | push a =>
            dsimp only [srcWire]
            split_ifs with h0 hd
            · rw [hP.val_eq inp htrue_lt, htrue_val]; simp [hd]
            · rw [hP.val_eq inp hfalse_lt, hfalse_val]; simp [hd]
            · rw [hP0_P.val_eq inp (hvalid.2.2 k ⟨pos.1 - 1, by omega⟩ s).1,
                  (hvalid.2.2 k ⟨pos.1 - 1, by omega⟩ s).2]
          | pop =>
            dsimp only [srcWire]
            split_ifs with h1 hs
            · rw [hP0_P.val_eq inp (hvalid.2.2 k ⟨pos.1 + 1, h1⟩ s).1,
                  (hvalid.2.2 k ⟨pos.1 + 1, h1⟩ s).2]
            · rw [hP.val_eq inp htrue_lt, htrue_val]
              cases s <;> simp at hs ⊢
            · rw [hP.val_eq inp hfalse_lt, hfalse_val]
              cases s <;> simp at hs ⊢
        exact hsrc_val)
  rcases hStk with ⟨hStk_sub, hStk_sz, hStk_val⟩
  refine ⟨hP0_Pt.trans hStk_sub, ?_, ⟨fun p => ?_, fun v => ?_, fun k pos s => ?_⟩⟩
  · rw [card_stkWireIdx] at hStk_sz
    simp only [stepGateBudget]
    dsimp only at hStk_sz ⊢
    omega
  · rcases hPC_val p with ⟨hlt, heq⟩
    have hsub := hVar_sub.trans (hsub_f.trans (hsub_t.trans hStk_sub))
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩
  · rcases hVar_val v with ⟨hlt, heq⟩
    have hsub := hsub_f.trans (hsub_t.trans hStk_sub)
    exact ⟨lt_of_lt_of_le hlt hsub.1, (hsub.val_eq inp hlt).trans heq⟩
  · exact hStk_val ⟨k, (pos, s)⟩

noncomputable def buildMicroStepN {n : ℕ} (W : ℕ) (hW : 0 < W) :
    ℕ → Prog n → WireState tm W → Prog n × WireState tm W
  | 0, P, ws => (P, ws)
  | t + 1, P, ws =>
    let res := buildMicroStep tm W hW P ws
    buildMicroStepN W hW t res.1 res.2

theorem buildMicroStepN_spec {n : ℕ} (W : ℕ) (hW : 0 < W) (t : ℕ)
    (P₀ : Prog n) (inp : Fin n → Bool) (ws : WireState tm W) (mc : MicroCfg tm)
    (hvalid : WireState.Valid tm P₀ inp ws mc)
    (hlen : ∀ k : tm.K, (mc.stk k).length + t ≤ W) :
    let res := buildMicroStepN tm W hW t P₀ ws
    P₀.Subprog res.1 ∧
    res.1.size ≤ P₀.size + t * stepGateBudget tm W ∧
    WireState.Valid tm res.1 inp res.2 (microStepN tm t mc) := by
  induction t generalizing P₀ ws mc with
  | zero =>
    exact ⟨Prog.Subprog.refl P₀, by simp [buildMicroStepN], hvalid⟩
  | succ t ih =>
    have hlen0 : ∀ k : tm.K, (mc.stk k).length < W := fun k => by
      have := hlen k; omega
    rcases buildMicroStep_spec tm W hW P₀ inp ws mc hvalid hlen0 with ⟨hsub1, hsz1, hval1⟩
    set P₁ := (buildMicroStep tm W hW P₀ ws).1
    set ws₁ := (buildMicroStep tm W hW P₀ ws).2
    have hlen1 : ∀ k : tm.K, ((microStep tm mc).stk k).length + t ≤ W := fun k => by
      have h1 := microStep_stk_length_le tm mc k
      have h2 := hlen k
      omega
    rcases ih P₁ ws₁ (microStep tm mc) hval1 hlen1 with ⟨hsub2, hsz2, hval2⟩
    refine ⟨hsub1.trans hsub2, ?_, hval2⟩
    dsimp only [buildMicroStepN]
    calc (buildMicroStepN tm W hW t P₁ ws₁).1.size
        ≤ P₁.size + t * stepGateBudget tm W := hsz2
      _ ≤ (P₀.size + stepGateBudget tm W) + t * stepGateBudget tm W := Nat.add_le_add_right hsz1 _
      _ = P₀.size + (t + 1) * stepGateBudget tm W := by rw [Nat.succ_mul]; ac_rfl

end GateTableau

/-- Build a `PolyCircuitFamily L` from any `TM2ComputableInPolyTime` machine whose
stack alphabets `tm.Γ k` are all `Fintype`. -/
noncomputable def tm2_to_polyCircuitFamily_of_fintype {L : List Bool → Bool}
    (M : Turing.TM2ComputableInPolyTime (α := List Bool) (β := Bool)
      (αΓ := Bool) (βΓ := Bool) id (fun b => [b]) L)
    (hΓFin : ∀ k, Fintype (M.tm.Γ k)) :
    PolyCircuitFamily L :=
  letI : ∀ k, Fintype (M.tm.Γ k) := hΓFin
  letI : DecidableEq M.tm.Λ := Classical.decEq _
  letI : DecidableEq M.tm.σ := Classical.decEq _
  letI : ∀ k, DecidableEq (M.tm.Γ k) := fun _ => Classical.decEq _
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  let tm := M.tm
  let N_fn (n : ℕ) : ℕ := M.time.eval n * finTM2MaxOps tm
  let W_fn (n : ℕ) : ℕ := n + N_fn n + 1
  let hW_fn (n : ℕ) : 0 < W_fn n := Nat.succ_pos _
  let buildFinal (n : ℕ) : Prog n :=
    let init := buildInitState tm M.inputAlphabet n (W_fn n)
    let afterN := buildMicroStepN tm (W_fn n) (hW_fn n) (N_fn n) init.1 init.2
    let outW := afterN.2.stk tm.k₁ ⟨0, hW_fn n⟩ (some (M.outputAlphabet.invFun true))
    afterN.1.finish outW
  let C_stk : ℕ := ∑ k : tm.K, Fintype.card (Option (tm.Γ k))
  let C_init : ℕ := 2 * Fintype.card (MicroPC tm) + 2 * Fintype.card tm.σ +
    2 * (finTM2MaxOps tm + 1) * C_stk
  let C_ctrl : ℕ :=
    Fintype.card (MicroGuard tm) * (Fintype.card tm.K + 3) +
    Fintype.card (MicroPC tm) * (Fintype.card (MicroGuard tm) + 1) +
    Fintype.card tm.σ * (Fintype.card (MicroGuard tm) + 1) + 2
  let C_step_coeff : ℕ := C_ctrl + C_stk * (2 * Fintype.card (MicroGuard tm) + 1)
  let K_total : ℕ := C_init + (finTM2MaxOps tm + 1) ^ 2 * C_step_coeff + 1
  let q : Polynomial ℕ := Polynomial.X + M.time + Polynomial.C 1
  { sizeBound := Polynomial.C K_total * q * q
    size := fun n => (buildFinal n).size
    circuit := fun n => (buildFinal n).circ
    size_le := fun n => by
      have hinit := (buildInitState_spec tm M.inputAlphabet n (W_fn n) (fun _ => false)).1
      have hN := (buildMicroStepN_spec tm (W_fn n) (hW_fn n) (N_fn n)
        (buildInitState tm M.inputAlphabet n (W_fn n)).1 (fun _ => false)
        (buildInitState tm M.inputAlphabet n (W_fn n)).2
        (cfgToMicro tm (initList tm ((List.ofFn (fun _ : Fin n => false)).map M.inputAlphabet.invFun)))
        (buildInitState_spec tm M.inputAlphabet n (W_fn n) (fun _ => false)).2
        (fun k => by
          simp only [cfgToMicro, initList]
          split_ifs with hk
          · subst hk; simp [W_fn]
          · simp [W_fn]; omega)).2.1
      have hfin_sz : (buildFinal n).size =
          (buildMicroStepN tm (W_fn n) (hW_fn n) (N_fn n)
            (buildInitState tm M.inputAlphabet n (W_fn n)).1
            (buildInitState tm M.inputAlphabet n (W_fn n)).2).1.size + 1 := rfl
      have hq : q.eval n = n + M.time.eval n + 1 := by
        simp [q]
      have hW_le_q : W_fn n ≤ (finTM2MaxOps tm + 1) * q.eval n := by
        rw [hq]
        simp only [W_fn, N_fn]
        nlinarith
      have hN_le_q : N_fn n ≤ (finTM2MaxOps tm + 1) * q.eval n := by
        rw [hq]
        simp only [N_fn]
        nlinarith
      have hcard_stk : Fintype.card (StkWireIdx tm (W_fn n)) ≤
          W_fn n * C_stk := by
        rw [card_stkWireIdx]
      have hinit_le : 2 * Fintype.card (MicroPC tm) + 2 * Fintype.card tm.σ +
          2 * Fintype.card (StkWireIdx tm (W_fn n)) ≤ C_init * q.eval n := by
        have h1 : 1 ≤ q.eval n := by rw [hq]; omega
        dsimp only [C_init]
        nlinarith
      have hstep_le : stepGateBudget tm (W_fn n) ≤ C_step_coeff * W_fn n := by
        simp only [stepGateBudget, C_step_coeff, C_ctrl, C_stk]
        have h1 : 1 ≤ W_fn n := by simp [W_fn]
        have hctrl : C_ctrl ≤ C_ctrl * W_fn n := Nat.le_mul_of_pos_right C_ctrl h1
        dsimp only [C_ctrl] at hctrl
        linarith
      have hmul : (Polynomial.C K_total * q * q).eval n = K_total * (q.eval n * q.eval n) := by
        simp [Polynomial.eval_mul]; ring
      rw [hmul, hfin_sz]
      have h1 : 1 ≤ q.eval n := by rw [hq]; omega
      have hN_step : N_fn n * stepGateBudget tm (W_fn n) ≤
          (finTM2MaxOps tm + 1) ^ 2 * C_step_coeff * (q.eval n * q.eval n) := by
        calc N_fn n * stepGateBudget tm (W_fn n)
            ≤ ((finTM2MaxOps tm + 1) * q.eval n) * (C_step_coeff * W_fn n) :=
              Nat.mul_le_mul hN_le_q hstep_le
          _ ≤ ((finTM2MaxOps tm + 1) * q.eval n) * (C_step_coeff * ((finTM2MaxOps tm + 1) * q.eval n)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW_le_q)
          _ = (finTM2MaxOps tm + 1) ^ 2 * C_step_coeff * (q.eval n * q.eval n) := by ring
      dsimp only [K_total]
      nlinarith
    correct := fun n x => by
      dsimp only [buildFinal]
      rw [Prog.finish_eval]
      have hinit := buildInitState_spec tm M.inputAlphabet n (W_fn n) x
      set l := (List.ofFn x).map M.inputAlphabet.invFun
      have hN := buildMicroStepN_spec tm (W_fn n) (hW_fn n) (N_fn n)
        (buildInitState tm M.inputAlphabet n (W_fn n)).1 x
        (buildInitState tm M.inputAlphabet n (W_fn n)).2
        (cfgToMicro tm (initList tm l)) hinit.2
        (fun k => by
          simp only [cfgToMicro, initList]
          split_ifs with hk
          · subst hk; simp [l, W_fn]
          · simp [W_fn]; omega)
      have hout := M.outputsFun (List.ofFn x)
      simp only [id_eq, List.length_ofFn] at hout
      have hmicro := microStepN_of_outputsInTime tm l [M.outputAlphabet.invFun (L (List.ofFn x))]
        (M.time.eval n) hout
      have hvalidN := hN.2.2
      rw [hmicro] at hvalidN
      have hstk := (hvalidN.2.2 tm.k₁ ⟨0, hW_fn n⟩ (some (M.outputAlphabet.invFun true))).2
      rw [hstk]
      simp only [cfgToMicro, haltList, ↓reduceDIte, eq_mpr_eq_cast, cast_eq,
        List.getElem?_cons_zero, Option.some.injEq]
      cases hL : L (List.ofFn x)
      · simp only [decide_eq_false_iff_not]
        intro heq
        have := congrArg M.outputAlphabet heq
        simp at this
      · simp }

/-!
## Reachable-Alphabet Reduction, `P ⊆ P/poly`, and Concrete `TM2` Models
-/

section ReachableAlphabet

noncomputable def stmtPushedSyms (tm : FinTM2) [DecidableEq tm.K]
    [∀ k, DecidableEq (tm.Γ k)] (k : tm.K) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → Finset (tm.Γ k)
  | .push k' f q =>
    letI := tm.σFin
    (if hk : k' = k then Finset.univ.image (fun v => hk ▸ f v) else ∅) ∪ stmtPushedSyms tm k q
  | .peek _ _ q => stmtPushedSyms tm k q
  | .pop _ _ q => stmtPushedSyms tm k q
  | .load _ q => stmtPushedSyms tm k q
  | .branch _ q₁ q₂ => stmtPushedSyms tm k q₁ ∪ stmtPushedSyms tm k q₂
  | .goto _ => ∅
  | .halt => ∅

noncomputable def reachableFinset (M : Turing.TM2ComputableAux Bool Bool)
    [∀ k, DecidableEq (M.tm.Γ k)] (k : M.tm.K) : Finset (M.tm.Γ k) :=
  letI := M.tm.ΛFin
  letI := M.tm.kDecidableEq
  ((Finset.univ : Finset M.tm.Λ).biUnion (fun l => stmtPushedSyms M.tm k (M.tm.m l))) ∪
  (if h₀ : k = M.tm.k₀ then {h₀ ▸ M.inputAlphabet.invFun false, h₀ ▸ M.inputAlphabet.invFun true} else ∅) ∪
  (if h₁ : k = M.tm.k₁ then {h₁ ▸ M.outputAlphabet.invFun false, h₁ ▸ M.outputAlphabet.invFun true} else ∅)

abbrev RestrictΓ (M : Turing.TM2ComputableAux Bool Bool)
    [∀ k, DecidableEq (M.tm.Γ k)] (k : M.tm.K) : Type :=
  { a : M.tm.Γ k // a ∈ reachableFinset M k }

noncomputable def restrictStmt (M : Turing.TM2ComputableAux Bool Bool)
    [∀ k, DecidableEq (M.tm.Γ k)] :
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) →
    (∀ k, stmtPushedSyms M.tm k q ⊆ reachableFinset M k) →
    TM2.Stmt (RestrictΓ M) M.tm.Λ M.tm.σ
  | .push k' f q, hq =>
    letI := M.tm.σFin
    letI := M.tm.kDecidableEq
    .push k' (fun v => ⟨f v, hq k' (by
      apply Finset.mem_union_left
      simp only [↓reduceDIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩)
      (restrictStmt M q (fun k a ha => hq k (Finset.mem_union_right _ ha)))
  | .peek k' f q, hq =>
    .peek k' (fun v o => f v (o.map Subtype.val)) (restrictStmt M q hq)
  | .pop k' f q, hq =>
    .pop k' (fun v o => f v (o.map Subtype.val)) (restrictStmt M q hq)
  | .load f q, hq =>
    .load f (restrictStmt M q hq)
  | .branch p q₁ q₂, hq =>
    .branch p
      (restrictStmt M q₁ (fun k a ha => hq k (Finset.mem_union_left _ ha)))
      (restrictStmt M q₂ (fun k a ha => hq k (Finset.mem_union_right _ ha)))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

def mapCfg (M : Turing.TM2ComputableAux Bool Bool) [∀ k, DecidableEq (M.tm.Γ k)]
    (c' : TM2.Cfg (RestrictΓ M) M.tm.Λ M.tm.σ) : TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ :=
  ⟨c'.l, c'.var, fun k => (c'.stk k).map Subtype.val⟩

theorem mapCfg_injective (M : Turing.TM2ComputableAux Bool Bool) [∀ k, DecidableEq (M.tm.Γ k)] :
    Function.Injective (mapCfg M) := by
  intro c₁ c₂ h
  rcases c₁ with ⟨l₁, v₁, S₁⟩
  rcases c₂ with ⟨l₂, v₂, S₂⟩
  simp only [mapCfg, TM2.Cfg.mk.injEq] at h
  rcases h with ⟨rfl, rfl, hS⟩
  congr 1
  funext k
  have hk := congrFun hS k
  exact (List.map_injective_iff.mpr Subtype.val_injective) hk

theorem mapCfg_stepAux (M : Turing.TM2ComputableAux Bool Bool) [∀ k, DecidableEq (M.tm.Γ k)]
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (hq : ∀ k, stmtPushedSyms M.tm k q ⊆ reachableFinset M k)
    (v : M.tm.σ) (S : ∀ k, List (RestrictΓ M k)) :
    mapCfg M (TM2.stepAux (restrictStmt M q hq) v S) =
      TM2.stepAux q v (fun k => (S k).map Subtype.val) := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [restrictStmt, TM2.stepAux]
    rw [ih]
    congr 1
    funext k
    by_cases hk : k = k'
    · subst hk; simp [Function.update_self]
    · simp [Function.update_of_ne hk]
  | peek k' f q ih =>
    simp only [restrictStmt, TM2.stepAux]
    rw [ih hq]
    cases S k' <;> simp
  | pop k' f q ih =>
    simp only [restrictStmt, TM2.stepAux]
    rw [ih hq]
    congr 1
    · cases S k' <;> simp
    · funext k
      by_cases hk : k = k'
      · subst hk; simp [Function.update_self, List.map_tail]
      · simp [Function.update_of_ne hk]
  | load f q ih =>
    simp only [restrictStmt, TM2.stepAux]
    exact ih hq _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [restrictStmt, TM2.stepAux]
    cases p v
    · simp only [Bool.cond_false]; exact ih₂ _ _ _
    · simp only [Bool.cond_true]; exact ih₁ _ _ _
  | goto f => rfl
  | halt => rfl

end ReachableAlphabet

/-- Restrict a `TM2ComputableInPolyTime` machine to its finite reachable alphabet `RestrictΓ`,
producing an equivalent machine whose `tm.Γ k` are all `Fintype`. -/
noncomputable def restrictTM2ComputableInPolyTime {L : List Bool → Bool}
    (M : Turing.TM2ComputableInPolyTime (α := List Bool) (β := Bool)
      (αΓ := Bool) (βΓ := Bool) id (fun b => [b]) L) :
    Σ' M' : Turing.TM2ComputableInPolyTime (α := List Bool) (β := Bool)
      (αΓ := Bool) (βΓ := Bool) id (fun b => [b]) L, ∀ k, Fintype (M'.tm.Γ k) := by
  letI : ∀ k, DecidableEq (M.tm.Γ k) := fun _ => Classical.decEq _
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  letI := M.tm.σFin
  letI := M.tm.kDecidableEq
  let tm' : FinTM2 :=
    { K := M.tm.K
      kDecidableEq := M.tm.kDecidableEq
      kFin := M.tm.kFin
      k₀ := M.tm.k₀
      k₁ := M.tm.k₁
      Γ := RestrictΓ M.toTM2ComputableAux
      Λ := M.tm.Λ
      main := M.tm.main
      ΛFin := M.tm.ΛFin
      σ := M.tm.σ
      initialState := M.tm.initialState
      σFin := M.tm.σFin
      Γk₀Fin := inferInstance
      m := fun l => restrictStmt M.toTM2ComputableAux (M.tm.m l) (fun k a ha => by
        simp only [reachableFinset]
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, ha⟩))) }
  let inAlpha' : tm'.Γ tm'.k₀ ≃ Bool :=
    { toFun := fun a => M.inputAlphabet a.1
      invFun := fun b => ⟨M.inputAlphabet.invFun b, by
        dsimp only [tm']
        simp only [reachableFinset]
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [↓reduceDIte]
        cases b <;> simp⟩
      left_inv := fun a => by
        ext
        exact M.inputAlphabet.left_inv a.1
      right_inv := fun b => M.inputAlphabet.right_inv b }
  let outAlpha' : tm'.Γ tm'.k₁ ≃ Bool :=
    { toFun := fun a => M.outputAlphabet a.1
      invFun := fun b => ⟨M.outputAlphabet.invFun b, by
        dsimp only [tm']
        simp only [reachableFinset]
        apply Finset.mem_union_right
        simp only [↓reduceDIte]
        cases b <;> simp⟩
      left_inv := fun a => by
        ext
        exact M.outputAlphabet.left_inv a.1
      right_inv := fun b => M.outputAlphabet.right_inv b }
  have hstep : ∀ c' : TM2.Cfg (RestrictΓ M.toTM2ComputableAux) M.tm.Λ M.tm.σ,
      (TM2.step tm'.m c').map (mapCfg M.toTM2ComputableAux) =
        TM2.step M.tm.m (mapCfg M.toTM2ComputableAux c') := by
    intro c'
    rcases c' with ⟨cl, cv, cS⟩
    cases cl with
    | none => rfl
    | some l =>
      simp only [TM2.step, mapCfg, Option.map_some]
      congr 1
      exact mapCfg_stepAux M.toTM2ComputableAux (M.tm.m l) _ cv cS
  have hiter : ∀ (t : ℕ) (c' : TM2.Cfg (RestrictΓ M.toTM2ComputableAux) M.tm.Λ M.tm.σ),
      ((flip Option.bind (TM2.step tm'.m))^[t] (some c')).map (mapCfg M.toTM2ComputableAux) =
        (flip Option.bind (TM2.step M.tm.m))^[t] (some (mapCfg M.toTM2ComputableAux c')) := by
    intro t
    induction t with
    | zero => intro c'; rfl
    | succ t ih =>
      intro c'
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [flip, Option.bind_some]
      cases h1 : TM2.step tm'.m c' with
      | none =>
        have hnone : ∀ n, (flip Option.bind (TM2.step tm'.m))^[n] none = none := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [Function.iterate_succ_apply, flip, ihn]
        have hnone2 : ∀ n, (flip Option.bind (TM2.step M.tm.m))^[n] none = none := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [Function.iterate_succ_apply, flip, ihn]
        have h2 := hstep c'
        rw [h1, Option.map_none] at h2
        rw [← h2, hnone, hnone2]
        rfl
      | some c₁' =>
        have h2 := hstep c'
        rw [h1, Option.map_some] at h2
        rw [← h2]
        exact ih c₁'
  refine ⟨⟨⟨tm', inAlpha', outAlpha'⟩, M.time, fun a => ?_⟩, fun k => inferInstance⟩
  obtain ⟨⟨steps, hsteps⟩, hle⟩ := M.outputsFun a
  refine ⟨⟨steps, ?_⟩, hle⟩
  have hmap := hiter steps (Turing.initList tm' (List.map inAlpha'.invFun a))
  have hinit : mapCfg M.toTM2ComputableAux (Turing.initList tm' (List.map inAlpha'.invFun a)) =
      Turing.initList M.tm (List.map M.inputAlphabet.invFun a) := by
    simp only [mapCfg, Turing.initList]
    congr 1
    funext k
    by_cases hk : k = M.tm.k₀
    · subst hk; dsimp only [tm']; simp [inAlpha']
    · dsimp only [tm']; simp [hk]
  have hhalt : mapCfg M.toTM2ComputableAux (Turing.haltList tm' (List.map outAlpha'.invFun [L a])) =
      Turing.haltList M.tm (List.map M.outputAlphabet.invFun [L a]) := by
    simp only [mapCfg, Turing.haltList]
    congr 1
    funext k
    by_cases hk : k = M.tm.k₁
    · subst hk; dsimp only [tm']; simp [outAlpha']
    · dsimp only [tm']; simp [hk]
  simp only [Turing.FinTM2.step, id_eq, Option.map_some] at hsteps
  erw [hinit, hsteps] at hmap
  cases hres : (flip Option.bind (TM2.step tm'.m))^[steps]
      (some (Turing.initList tm' (List.map inAlpha'.invFun a))) with
  | none => rw [hres] at hmap; simp at hmap
  | some c_out =>
    rw [hres, Option.map_some] at hmap
    have hmap' : mapCfg M.toTM2ComputableAux c_out =
        Turing.haltList M.tm (List.map M.outputAlphabet.invFun [L a]) :=
      Option.some.inj hmap
    rw [← hhalt] at hmap'
    have heq := mapCfg_injective M.toTM2ComputableAux hmap'
    simp only [Turing.FinTM2.step, id_eq, Option.map_some]
    erw [hres]
    exact congrArg some heq

/-- **`P ⊆ P/poly` for `FinTM2`:** every language computable in polynomial time by a
`FinTM2` Turing machine has a non-uniform polynomial-size Boolean circuit family. -/
theorem inP_subset_inPPoly : ∀ L : List Bool → Bool, InP L → InPPoly L := by
  intro L ⟨M⟩
  obtain ⟨M', hΓFin⟩ := restrictTM2ComputableInPolyTime M
  exact ⟨tm2_to_polyCircuitFamily_of_fintype M' hΓFin⟩

/-- Concrete `ComplexityModel` instantiated over `FinTM2` polynomial-time machines (`InP`),
`FinTM2` polynomial-time verifiers (`InNP`), and non-uniform polynomial-size Boolean
circuit families (`InPPoly`), with `p_subset_ppoly` proved unconditionally. -/
def tm2ComplexityModel : ComplexityModel where
  Language := List Bool → Bool
  inP := InP
  inNP := InNP
  inPPoly := InPPoly
  p_subset_ppoly := inP_subset_inPPoly

/-- Concrete circuit-lower-bound corollary: if `NP ⊈ P/poly` in `tm2ComplexityModel`,
then `P ≠ NP` in `tm2ComplexityModel`. -/
theorem tm2_np_not_in_ppoly_implies_p_ne_np
    (h : NPNotInPPoly tm2ComplexityModel) : PNeNP tm2ComplexityModel :=
  np_not_in_ppoly_implies_p_ne_np tm2ComplexityModel h

/-- Functional polynomial time over `FinTM2`: functions `List Bool → List Bool` computable
in polynomial time. -/
def InFP (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (α := List Bool) (β := List Bool)
    (αΓ := Bool) (βΓ := Bool) id id f)

/-- Heuristic average-case `NP` easiness over `FinTM2`: every `L ∈ NP` and every
poly-time sampler `G` admits a poly-time heuristic `H` with negligible error. -/
def TM2HasAvgCaseNP : Prop :=
  ∀ (L : List Bool → Bool), InNP L →
  ∀ (G : List Bool → List Bool), InFP G →
  ∀ (k : ℕ), ∃ (H : List Bool → Bool), InP H ∧
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (n + 1) ^ k *
        (Finset.univ.filter (fun r : Fin n → Bool =>
          H (G (List.ofFn r)) ≠ L (G (List.ofFn r)))).card < 2 ^ n

/-- One-way functions over `FinTM2`: a poly-time function `f` that no poly-time inverter `A`
can invert on more than a negligible fraction of `n`-bit inputs. -/
def TM2HasOWF : Prop :=
  ∃ f : List Bool → List Bool, InFP f ∧
    ∀ (A : List Bool → List Bool), InFP A →
    ∀ (k : ℕ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (n + 1) ^ k *
        (Finset.univ.filter (fun x : Fin n → Bool =>
          f (A (f (List.ofFn x))) = f (List.ofFn x))).card < 2 ^ n

/-- Unconditional worst-case-to-average-case bridge over `FinTM2`: if `NP` is not easy on
average (`¬ TM2HasAvgCaseNP`), then `P ≠ NP` in `tm2ComplexityModel`. -/
theorem tm2_not_avgCaseNP_implies_pNeNP (h : ¬ TM2HasAvgCaseNP) :
    PNeNP tm2ComplexityModel := by
  by_contra hP
  apply h
  intro L hL G _ k
  have hInP : InP L := by
    by_contra hnP
    exact hP ⟨L, hL, hnP⟩
  refine ⟨L, hInP, 0, fun n _ => ?_⟩
  have hzero : (Finset.univ.filter (fun r : Fin n → Bool =>
      L (G (List.ofFn r)) ≠ L (G (List.ofFn r)))).card = 0 := by
    simp
  rw [hzero, mul_zero]
  exact Nat.two_pow_pos n

/-- Concrete `ImpagliazzoModel` grounded on `tm2ComplexityModel`, `TM2HasAvgCaseNP`,
`TM2HasOWF`, and `tm2_not_avgCaseNP_implies_pNeNP`, taking the two cryptographic
reductions (`pke_implies_owf`, `owf_implies_not_avgCaseNP`) as explicit named
hypotheses. -/
def tm2ImpagliazzoModel (hasPKE : Prop)
    (pke_implies_owf : hasPKE → TM2HasOWF)
    (owf_implies_not_avgCaseNP : TM2HasOWF → ¬ TM2HasAvgCaseNP) :
    ImpagliazzoModel where
  toComplexityModel := tm2ComplexityModel
  hasAvgCaseNP := TM2HasAvgCaseNP
  hasOWF := TM2HasOWF
  hasPKE := hasPKE
  pke_implies_owf := pke_implies_owf
  owf_implies_not_avgCaseNP := owf_implies_not_avgCaseNP
  not_avgCaseNP_implies_pNeNP := tm2_not_avgCaseNP_implies_pNeNP

theorem tm2_impagliazzo_five_worlds_exhaustive (hasPKE : Prop)
    (pke_implies_owf : hasPKE → TM2HasOWF)
    (owf_implies_not_avgCaseNP : TM2HasOWF → ¬ TM2HasAvgCaseNP) :
    let M := tm2ImpagliazzoModel hasPKE pke_implies_owf owf_implies_not_avgCaseNP
    Algorithmica M ∨ Heuristica M ∨ Pessiland M ∨ Minicrypt M ∨ Cryptomania M :=
  impagliazzo_five_worlds_exhaustive _

theorem tm2_impagliazzo_five_worlds_pairwise_disjoint (hasPKE : Prop)
    (pke_implies_owf : hasPKE → TM2HasOWF)
    (owf_implies_not_avgCaseNP : TM2HasOWF → ¬ TM2HasAvgCaseNP) :
    let M := tm2ImpagliazzoModel hasPKE pke_implies_owf owf_implies_not_avgCaseNP
    (Algorithmica M → ¬ Heuristica M) ∧
    (Algorithmica M → ¬ Pessiland M) ∧
    (Algorithmica M → ¬ Minicrypt M) ∧
    (Algorithmica M → ¬ Cryptomania M) ∧
    (Heuristica M → ¬ Pessiland M) ∧
    (Heuristica M → ¬ Minicrypt M) ∧
    (Heuristica M → ¬ Cryptomania M) ∧
    (Pessiland M → ¬ Minicrypt M) ∧
    (Pessiland M → ¬ Cryptomania M) ∧
    (Minicrypt M → ¬ Cryptomania M) :=
  impagliazzo_five_worlds_pairwise_disjoint _

end PostMillenniumProblems.Complexity
