import Foundations.ProgramAsk

/-! Input, constants, pairing, projections, graph evaluation and
conditionals for internal tables. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
namespace Base
variable (d : Base M P) (l o r : Op M P)

def arg : Op M P where
  run := id
  maps := fun _ h => h
  graph := by
    have e : graphOn P id = unitMap P := by
      ext z
      constructor
      · intro i
        obtain ⟨_,a,rfl⟩ := mem_graphOn.mp i
        exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,a⟩,rfl⟩
      intro i
      unfold unitMap filterPairs at i
      obtain ⟨_,a,_,_,rfl⟩ := mem_prod.mp (mem_sep.mp i).1
      exact pair_graphOn.mpr ⟨a,(pair_filterPairs.mp i).2.symm⟩
    rw [e]
    exact (Lift.identity d.outer.1 d.domain).member

def lit (i : a ∈ P) : Op M P where
  run := fun _ => a
  maps := fun _ _ => i
  graph := by
    have e : graphOn P (fun _ => a) = prod P ({a} : Z) := by
      ext z
      constructor
      · intro h
        obtain ⟨_,k,rfl⟩ := mem_graphOn.mp h
        exact pair_mem_prod.mpr ⟨k,mem_singleton.mpr rfl⟩
      intro h
      obtain ⟨_,k,_,u,rfl⟩ := mem_prod.mp h
      exact pair_graphOn.mpr ⟨k,mem_singleton.mp u⟩
    rw [e]
    exact d.outer.1.product d.domain (d.outer.1.sing (d.outer.1.trans _ d.domain i))

def num (n : ℕ) := d.lit (natZ_mem d.inner.1 n)

def pairOp : Copy.One (Fin 2) := fun _ v z => z = pair (v 0) (v 1)
theorem pair_code : Copy.Coded pairOp := by intro β f z; unfold pairOp; firstOrder

def both := (single d ![l,r] pair_code).choose

theorem both_at (h : x ∈ P) : d.both l r x = pair (l x) (r x) :=
  (single d ![l,r] pair_code).choose_spec x h
    ⟨_,d.inner.1.ordered (l.maps x h) (r.maps x h),rfl⟩

def leftOp : Copy.One (Fin 1) := fun W v z => ∃ y ∈ W, v 0 = pair z y
def rightOp : Copy.One (Fin 1) := fun W v z => ∃ y ∈ W, v 0 = pair y z
theorem left_code : Copy.Coded leftOp := by intro β f z; unfold leftOp; firstOrder
theorem right_code : Copy.Coded rightOp := by intro β f z; unfold rightOp; firstOrder

def left := (single d (fun _ => l) left_code).choose
def right := (single d (fun _ => l) right_code).choose

theorem left_at (h : x ∈ P) (e : l x = pair a b) : d.left l x = a := by
  have s := d.inner.1.trans
  have p : pair a b ∈ P := e ▸ l.maps _ h
  obtain ⟨_,_,t⟩ := (single d (fun _ => l) left_code).choose_spec x h
    ⟨_,fst_in s p,_,snd_in s p,e⟩
  exact (pair_inj.mp (t.symm.trans e)).1

theorem right_at (h : x ∈ P) (e : l x = pair a b) : d.right l x = b := by
  have s := d.inner.1.trans
  have p : pair a b ∈ P := e ▸ l.maps _ h
  obtain ⟨_,_,t⟩ := (single d (fun _ => l) right_code).choose_spec x h
    ⟨_,snd_in s p,_,fst_in s p,e⟩
  exact (pair_inj.mp (t.symm.trans e)).2

def readOp : Copy.One (Fin 2) := fun _ v z => pair (v 1) z ∈ v 0
theorem read_code : Copy.Coded readOp := by intro β f z; unfold readOp; firstOrder

def read := (single d ![l,r] read_code).choose

theorem read_at (h : x ∈ P) (u : UniqueValues (l x)) (e : pair (r x) y ∈ l x) :
    d.read l r x = y :=
  u ((single d ![l,r] read_code).choose_spec x h
    ⟨_,snd_in d.inner.1.trans (d.inner.1.trans _ (l.maps _ h) e),e⟩) e

theorem apply_at (h : x ∈ P) (g : l x = graphOn Q j) (i : r x ∈ Q) :
    d.read l r x = j (r x) := by
  apply d.read_at _ _ h
  · rw [g]
    exact fun {_ _ _} a b => (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm
  rw [g]
  exact pair_graphOn.mpr ⟨i,rfl⟩

def ifOp : Copy.One (Fin 4) := fun _ v z =>
  (v 0 = v 1 → z = v 2) ∧ (¬ v 0 = v 1 → z = v 3)
theorem if_code : Copy.Coded ifOp := by intro β f z; unfold ifOp; firstOrder

def branch (p : Op M P) := (single d ![l,o,r,p] if_code).choose

theorem yes (p : Op M P) (h : x ∈ P) (e : l x = o x) : d.branch l o r p x = r x :=
  ((single d ![l,o,r,p] if_code).choose_spec x h
    ⟨_,r.maps _ h,fun _ => rfl,fun a => (a e).elim⟩).1 e

theorem no (p : Op M P) (h : x ∈ P) (e : l x ≠ o x) : d.branch l o r p x = p x :=
  ((single d ![l,o,r,p] if_code).choose_spec x h
    ⟨_,p.maps _ h,fun a => (e a).elim,fun _ => rfl⟩).2 e

end Base
end
end UniversalDet.Foundations.Program
