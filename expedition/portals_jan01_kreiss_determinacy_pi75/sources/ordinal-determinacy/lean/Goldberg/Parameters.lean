import Goldberg.Restricted

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

open CodesAD

def arg (D x : Z) := col D (natZ 1) x
def param (D x : Z) := col D (natZ 2) x
def extend (D : Z) (A : Z → Prop) (x : Z) := A (arg D x)

theorem arg_cont (m : ModelsZF D) : ContinuousAt D A₀ (arg D) :=
  ⟨col_fn m (natZ_mem m 1),fun _ j _ => col_mem m 1 j,fun _ _ l _ => l.column m 1⟩

theorem param_cont (m : ModelsZF D) : ContinuousAt D A₀ (param D) :=
  ⟨col_fn m (natZ_mem m 2),fun _ j _ => col_mem m 2 j,fun _ _ l _ => l.column m 2⟩

theorem extend_pos (m : ModelsZF D) (a : Positive D A₀) : Positive D (extend D A₀) :=
  Positive.iff (Project.restrict m (top m) a (arg_cont m) (arg_cont m))
    (by intro _ _; simp [extend])

theorem ContinuousAt.shift (m : ModelsZF D) (h : ContinuousAt D A₀ f) :
    ContinuousAt D (extend D A₀) (fun x => f (arg D x)) := by
  have a := arg_cont (A₀ := extend D A₀) m
  refine ⟨h.1.use (a.1.use (by model)),fun _ j e => h.2.1 _ (a.2.1 _ j e) e,?_⟩
  intro x s j e l t
  exact h.2.2 (a.2.1 _ j e) e (a.2.2 j e l t)
    (t.map fun _ u => ⟨a.2.1 _ u.1 u.2,u.2⟩)

theorem Positive.split (m : ModelsZF D) (a : Positive D p₀) (n : ℕ) :
    Project D fun x y => p₀ (link D (natZ n) x y) := by
  obtain ⟨K,d,T,c,r⟩ := Project.bound m a
  let b := fun x y t => SuslinSelect.At T (link D (natZ n) x y) y t
  have e : Explicit D b := by
    have z := c.old
    have o := m.omega_mem
    have u := table_mem m
    have j := natZ_mem m n
    have g := natZ_mem m 0
    have v := natZ_mem m 1
    unfold Explicit Pred b SuslinSelect.At link CodesAD.triple joinReal num left right
    model
  have st : Stable D K b := by
    intro x y t f g h i j k X Y Z E
    exact c.stable (links m n i j).1 j k
      (RealLim.linked m n i j X Y (E.map fun _ e => ⟨e.1,e.2.1⟩)) Y Z
      (E.map fun _ e => ⟨(links m n e.1 e.2.1).1,e.2⟩)
  exact ⟨_,represented d e st (fun _ i _ j => r _ (links m n i j).1 _ j)⟩

theorem bind (m : ModelsZF D) (a : On D (extend D A₀) (fun x => p₂ (arg D x) (param D x))) :
    Project D fun x y => A₀ x ∧ p₂ x y := by
  apply Project.iff (Positive.split m a 0)
  intro x i y j
  obtain ⟨_,_,u,v⟩ := links m 0 i j
  unfold extend arg param
  simp only [u,v]

theorem some_real (m : ModelsZF D)
    (a : On D (extend D A₀) (fun x => p₂ (arg D x) (param D x))) :
    On D A₀ (fun x => ∃ y ∈ Cantor D, p₂ x y) := by
  apply Positive.iff ((bind m a).exists_real m)
  intro x _
  exact ⟨fun ⟨y,j,k,v⟩ => ⟨k,y,j,v⟩,fun ⟨k,y,j,v⟩ => ⟨y,j,k,v⟩⟩

theorem all_real (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : On D (extend D A₀) (fun x => p₂ (arg D x) (param D x))) :
    On D A₀ (fun x => ∀ y ∈ Cantor D, p₂ x y) := by
  apply Positive.iff ((bind m a).all_real m dc ad)
  intro x _
  exact ⟨fun e => ⟨(e _ (empty_real m)).1,fun _ j => (e _ j).2⟩,
    fun e _ j => ⟨e.1,e.2 _ j⟩⟩

end
end VerificationMaster.Goldberg
