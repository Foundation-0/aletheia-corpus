import Goldberg.Observation

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E : Z}

theorem note_bound (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (s : Dense D S) (h : Assign D A K H) :
    ∃ L ∈ D, L.IsOrdinal ∧ ∀ x ∈ A, notes D A K S H x ∈ sequences D L := by
  have f := notes_fn m d a s.1 h.1
  let B := im A (notes D A K S H)
  have b : B ∈ D := im_mem m a f
  refine ⟨_,m.rankOrdinal b,isOrdinal_toZFSet _,?_⟩
  intro x e
  apply stream.mpr
  refine ⟨f.val (m.trans _ a e),graph_fn ?_⟩
  intro i t
  have g := desk_old m d a h.1 (width_nat D i) (view_real s i)
  have o := game_order m dc ad a g (rating m dc d k h (width_nat D i) (view_real s i))
  have l : (mark D A K S H i x).IsOrdinal := o.ordinal.mem (im_iff.mpr ⟨_,e,rfl⟩)
  have y : pair i (mark D A K S H i x) ∈ notes D A K S H x := pair_graphOn.mpr ⟨t,rfl⟩
  have z : notes D A K S H x ∈ B := im_iff.mpr ⟨_,e,rfl⟩
  have u : ({i,mark D A K S H i x} : Z) ∈ pair i (mark D A K S H i x) := by simp [pair]
  have v : mark D A K S H i x ∈ ({i,mark D A K S H i x} : Z) := by simp
  have r := Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((rank_lt_of_mem v).trans ((rank_lt_of_mem u).trans ((rank_lt_of_mem y).trans (rank_lt_of_mem z))))
  rwa [l.toZFSet_rank_eq] at r

def Accumulates (A E x t : Z) :=
  ∀ n ∈ omegaZ, ∃ y ∈ A, Prefix x y n ∧ SameTo n t (ev E y)

/-- No choice of a preferred approximating sequence. -/
def Tracks (D A E : Z) := ∀ x ∈ Cantor D, ∀ t ∈ D,
  Accumulates A E x t → x ∈ A

theorem represent (m : ModelsZF D) (a : A ∈ D) (l : L ∈ D) (o : L.IsOrdinal) (e : E ∈ D)
    (h : ∀ x ∈ A, ev E x ∈ sequences D L) (r : Tracks D A E) :
    Represented D L (fun x _ => x ∈ A) := by
  let V := tree D L fun x _ t => Accumulates A E x t
  have old : V ∈ D := by
    have z := m.empty
    have w := m.omega_mem
    apply Rel.sep m (Space.old m l)
    unfold Accumulates Prefix SameTo left right
    model
  refine ⟨V,⟨l,o,old,sep_subset,?_⟩,?_⟩
  · intro x b y c t v g
    apply at_tree.mpr
    refine ⟨⟨b,c,v⟩,?_⟩
    intro n q
    obtain ⟨_,_,_,_,_,_,w,p,u⟩ := g _ q
    obtain ⟨_,j,f,s⟩ := (at_tree.mp w).2 _ q
    exact ⟨_,j,fun _ t => (p _ t).trans (f _ t),fun _ t => (u _ t).2.trans (s _ t)⟩
  intro x b y c
  constructor
  · intro v
    exact ⟨_,h _ v,at_tree.mpr ⟨⟨b,c,h _ v⟩,fun _ _ =>
      ⟨_,v,fun _ _ => Iff.rfl,fun _ _ => rfl⟩⟩⟩
  rintro ⟨_,t,q⟩
  exact r _ b _ (stream.mp t).1 (at_tree.mp q).2

end
end VerificationMaster.Goldberg
