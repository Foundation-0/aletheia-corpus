import Literature.CannotWin
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}
open Game CodesAD
variable {n' m' : ℕ}


/-- A set of finite histories on which Choose retains the named side. -/
def answers (G : Z) (f : Z → Z) (i : Z) := graphOn (insert i i) f ∈ G

def Keeps (P G a : Z) (f : Z → Z) (i : Z) :=
  a ∈ ev P (f i) ↔ answers G f i

def ChooseWins (D I P : Z) :=
  ∃ G ∈ D, ∀ q ∈ D, IsFunc omegaZ (Cantor D) q → ∀ a ∈ I, ¬∀ i ∈ omegaZ, Keeps P G a (ev q) i

def roundsPlayed (D s : Z) :=
  if col D (natZ 0) s ∈ omegaZ then col D (natZ 0) s else natZ 0

def row (D s i : Z) := col D i (col D (natZ 1) s)

def Step (D s t : Z) := roundsPlayed D t = insert (roundsPlayed D s) (roundsPlayed D s) ∧
  ∀ i ∈ roundsPlayed D s, row D t i = row D s i

def present (D P G s a : Z) := ∀ i ∈ roundsPlayed D s, Keeps P G a (row D s) i

theorem count (D s : Z) : roundsPlayed D s ∈ omegaZ := by
  unfold roundsPlayed
  split
  · assumption
  exact natZ_in_omega _

theorem row_in (m : ModelsZF D) (a : s ∈ Cantor D) (i' : i ∈ omegaZ) :
    row D s i ∈ Cantor D :=
  mem_powers.mpr ⟨(col_fn m (m.trans _ m.omega_mem i')).val
    ((col_fn m (natZ_mem m 1)).val (mem_powers.mp a).1),by unfold row col; exact sep_subset⟩

theorem add (m : ModelsZF D) (a : s ∈ Cantor D) (b : x ∈ Cantor D) :
    ∃ t ∈ Cantor D, Step D s t ∧ row D t (roundsPlayed D s) = x := by
  obtain ⟨n,e⟩ := omegaZ_cases (count D s)
  let f := fun i => if i = natZ n then x else row D s i
  have v := (mem_powers.mp a).1
  have l := (mem_powers.mp b).1
  have k := natZ_mem m n
  have o := m.omega_mem
  have num' := table_mem m
  have j := natZ_mem m 1
  have fn : Fn D f := by unfold f row col num; model
  have d := graph_mem m o fn
  obtain ⟨h,r,u,_⟩ := links m (n+1) (join_real m d) a
  refine ⟨_,h,⟨?_,?_⟩,?_⟩
  · unfold roundsPlayed at e ⊢
    rw [← e,r,ite_eq_left (natZ_in_omega _),natZ_step]
  · intro i z
    rw [← e] at z
    obtain ⟨v,lt,rfl⟩ := natZ_cases z
    have y : ev (graphOn omegaZ f) (natZ v) = row D s (natZ v) := by
      simp only [ev_graph (natZ_in_omega _),f,natZ_inj,lt.ne,ite_false]
    rw [row,u,unjoin m (natZ_in_omega _) (y.symm ▸ row_in m a (natZ_in_omega _)),y]
  have y : ev (graphOn omegaZ f) (natZ n) = x := by simp [ev_graph (natZ_in_omega _),f]
  rw [← e,row,u,unjoin m (natZ_in_omega _) (y.symm ▸ b),y]

end Cuts
end
end UniversalDet.Literature
