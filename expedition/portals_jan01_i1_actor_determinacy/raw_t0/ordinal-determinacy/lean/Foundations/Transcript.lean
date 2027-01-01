import UniversalDet.CompanionRestrict
import UniversalDet.SearchRecursive

/-! Internal evaluation of a deterministic state machine. The state
may be an arbitrary set. There is a transition at every visible move. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Search.Code Companion
variable {X B H : Z}

def Table {Y : Z} (H : Z) (step : Letter B → Letter X → Letter Y) :=
  ∀ r x t, pair (pair r.val x.val) t ∈ H ↔ (step r x).val = t

def Run (ω zero X B A H start n p f : Z) :=
  IsFunc n X p ∧ (∃ j ∈ ω, Succ n j ∧ IsFunc j B f) ∧ pair zero start ∈ f ∧
    ∀ i ∈ n, ∃ j ∈ ω, Succ i j ∧ ∃ r ∈ B, ∃ x ∈ X, ∃ t ∈ B,
      pair i r ∈ f ∧ pair i x ∈ p ∧ pair j t ∈ f ∧ ∃ q ∈ A, q = pair r x ∧ pair q t ∈ H

variable (a : Letter B) (step : Letter B → Letter X → Letter B)

def run (l : List (Letter X)) : ℕ → Letter B
  | 0 => a
  | i+1 => if h : i < l.length then step (run l i) l[i] else run l i

def current (l : List (Letter X)) := run a step l l.length
def transcript (l : List (Letter X)) := posZ (prefixAt (run a step l) (l.length+1))

theorem exists_run (table : Table H step) (l : List (Letter X)) :
    Run omegaZ (natZ 0) X B (prod B X) H a.val (natZ l.length) (posZ l)
      (transcript a step l) := by
  refine ⟨posZ_isFunc l,⟨_,natZ_in_omega (l.length+1),(succ_iff _ _).mpr rfl,Match.history _ _⟩,
    (Match.history_mem _ _ _).mpr ⟨0,Nat.zero_lt_succ _,rfl⟩,?_⟩
  intro i hi
  obtain ⟨n,hn,rfl⟩ := natZ_cases hi
  refine ⟨_,natZ_in_omega (n+1),(succ_iff _ _).mpr rfl,_,(run a step l n).property,
    _,l[n].property,_,(run a step l (n+1)).property,
    (Match.history_mem _ _ _).mpr ⟨n,hn.trans (Nat.lt_succ_self _),rfl⟩,posZ_at l n hn,
    (Match.history_mem _ _ _).mpr ⟨n+1,Nat.succ_lt_succ hn,rfl⟩,_,
    pair_mem_prod.mpr ⟨(run a step l n).property,l[n].property⟩,rfl,(table _ _ _).mpr ?_⟩
  rw [run,dite_eq_left hn]

theorem unique_run (table : Table H step) (l : List (Letter X)) {f : Z}
    (h : Run omegaZ (natZ 0) X B (prod B X) H a.val (natZ l.length) (posZ l) f) :
    ∀ i ≤ l.length, pair (natZ i) (run a step l i).val ∈ f := by
  obtain ⟨_,⟨_,_,_,fn⟩,start,k⟩ := h
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    obtain ⟨j,_,s,r,_,x,_,t,_,b,p',c,_,_,rfl,e⟩ := k _ (natZ_lt.mpr hi)
    obtain rfl := (succ_iff i _).mp s
    obtain rfl := (isFunc_iff.mp fn).2.1 (ih (Nat.le_of_succ_le hi)) b
    obtain rfl := (isFunc_iff.mp (posZ_isFunc l)).2.1 (posZ_at l i hi) p'
    rw [run,dite_eq_left (show i < l.length from hi),(table _ _ _).mp e]
    exact c

def path (x : Play (Letter X)) : ℕ → Letter B
  | 0 => a
  | n+1 => step (path x n) (x n)

theorem stable (x : Play (Letter X)) (n : ℕ) (i : ℕ) (h : i ≤ n) :
    run a step (prefixAt x n) i = path a step x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,dite_eq_left (by rw [Search.prefix_length]; exact h),
      ih (Nat.le_of_succ_le h),path]
    simp [prefixAt]

theorem current_path (x : Play (Letter X)) (n : ℕ) :
    current a step (prefixAt x n) = path a step x n := by
  rw [current,Search.prefix_length]
  exact stable a step x n n le_rfl

end
end UniversalDet.Foundations.Machine
