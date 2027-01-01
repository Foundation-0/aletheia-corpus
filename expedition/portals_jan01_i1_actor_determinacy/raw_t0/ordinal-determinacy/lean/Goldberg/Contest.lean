import Goldberg.Order

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def pay (G x u : Z) := ev (ev G x) u

def Rated (D A K G : Z) :=
  K.IsOrdinal ∧ ∀ x ∈ A, ∀ u ∈ Cantor D, pay G x u ∈ K

def Controls (D G x y F : Z) :=
  Lip D F ∧ ∀ u ∈ Cantor D, pay G y (ev F u) ∉ pay G x u

def Beats (D G x y F : Z) :=
  Lip D F ∧ Delayed D F ∧ ∀ u ∈ Cantor D, pay G y u ∈ pay G x (ev F u)

def Precedes (D G x y : Z) := ∃ F ∈ D, Controls D G x y F

def gaps (D A G : Z) := (prod A A).sep fun z => ¬ Precedes D G (left z) (right z)

theorem gap (a : x ∈ A) (b : y ∈ A) :
    pair x y ∈ gaps D A G ↔ ¬Precedes D G x y := by
  rw [gaps,mem_sep,left_pair,right_pair,and_iff_right (pair_mem_prod.mpr ⟨a,b⟩)]

theorem gaps_in (m : ModelsZF D) (a : A ∈ D) (g : G ∈ D) : gaps D A G ∈ D := by
  have o := m.omega_mem
  have c := cantor_mem m
  have z := m.empty
  apply Rel.sep m (m.product a a)
  have t : Fn D left := by unfold left; model
  have d : Fn D right := by unfold right; model
  unfold Precedes Controls Lip Prefix pay
  uniform

theorem reflects (m : ModelsZF D) (ad : AD D) (g : G ∈ D) (a : x ∈ D) (b : y ∈ D)
    (u : ¬ Precedes D G x y) : ∃ F ∈ D, Beats D G x y F := by
  have r : Pred₂ D (fun v w => pay G y w ∈ pay G x v) := by unfold pay; model
  rcases dichotomy m ad r with ⟨F,z,t⟩|⟨F,z,t⟩
  · exact ⟨_,z,t⟩
  exact (u ⟨_,z,t⟩).elim

theorem total (m : ModelsZF D) (ad : AD D) (a : A ∈ D) (g : G ∈ D)
    (b : x ∈ A) (c : y ∈ A) :
    Precedes D G x y ∨ Precedes D G y x := by
  apply or_iff_not_imp_left.mpr
  intro r
  obtain ⟨F,z,v,_,d⟩ := reflects m ad g (m.trans _ a b) (m.trans _ a c) r
  exact ⟨_,z,v,fun _ l => mem_asymm (d _ l)⟩

theorem compose (m : ModelsZF D) (h : Rated D A K G)
    (a : x ∈ A) (b : y ∈ A) (c : z ∈ A) (p : Precedes D G x y) (q : Precedes D G y z) :
    Precedes D G x z := by
  obtain ⟨F,f,v,d⟩ := p
  obtain ⟨H,l,w,e⟩ := q
  let r := fun u => ev H (ev F u)
  have j (u) (t : u ∈ Cantor D) : r u ∈ Cantor D := value w.1 (value v.1 t)
  refine ⟨_,graph_mem m (cantor_mem m) (q := r) (by unfold r; model),⟨graph_fn j,?_⟩,?_⟩
  · intro u t v' k i r' y'
    rw [ev_graph t,ev_graph k]
    exact w.2 _ (value v.1 t) _ (value v.1 k) _ r' (v.2 _ t _ k _ r' y')
  intro u t
  rw [ev_graph t]
  let z' := h.1.mem (h.2 _ c _ (j u t))
  let y' := h.1.mem (h.2 _ b _ (value v.1 t))
  let x' := h.1.mem (h.2 _ a _ t)
  apply (z'.notMem_iff_subset x').mpr
  exact fun _ k => (z'.notMem_iff_subset y').mp (e _ (value v.1 t))
    ((y'.notMem_iff_subset x').mp (d _ t) k)

end
end VerificationMaster.Goldberg
