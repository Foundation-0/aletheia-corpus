import Literature.Prepared
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
namespace Labels


def Coded (D L B : Z) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ B, f x ∈ sequences D L) ∧
  ∀ x ∈ Cantor D, ∀ t ∈ sequences D L,
    (∀ n ∈ omegaZ, ∃ y ∈ B, ∀ i ∈ n,
       (i ∈ x ↔ i ∈ y) ∧ ev t i = ev (f y) i) → x ∈ B

def Family (D L U P : Z) :=
  ∀ A ∈ pos D U P, ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ f, Coded D L B f


def Good (R Z' B F : Z) :=
  ∀ x ∈ R, ∀ t ∈ Z', (∀ n ∈ omegaZ, ∃ y ∈ B,
    ∀ i ∈ n, (i ∈ x ↔ i ∈ y) ∧ ev t i = ev (ev F i) y) → x ∈ B

def table (D L C : Z) :=
  (prod C (maps D omegaZ (maps D (Cantor D) L))).sep
    (fun p => Good (Cantor D) (sequences D L) (left p) (right p))

theorem table_old (m : ModelsZF D) (l : L ∈ D) (c : C ∈ D) : table D L C ∈ D := by
  have empty := m.empty
  have o := m.omega_mem
  have a := cantor_mem m
  have b := sequences_in m l
  apply Rel.sep m (m.product c (maps_old m o (maps_old m a l)))
  unfold Good left right
  uniform

theorem stream : F ∈ sequences D L ↔ F ∈ D ∧ IsFunc omegaZ L F :=
  ⟨fun h => ⟨(mem_powers.mp (mem_sep.mp h).1).1,(mem_sep.mp h).2⟩,
    fun h => mem_sep.mpr ⟨mem_powers.mpr ⟨h.1,h.2.1⟩,h.2⟩⟩

theorem expand (m : ModelsZF D) {f : Z → Z} (a : B ∈ powers D (Cantor D))
    (h : Coded D L B f) (ne : B.Nonempty) (b : B ∈ C) :
    ∃ F, pair B F ∈ table D L C := by
  obtain ⟨y,z⟩ := ne
  have o := m.omega_mem
  have c := cantor_mem m
  have u := h.1
  have v := (mem_powers.mp a).1
  have d := m.trans _ v z
  let g := fun i x => ev (f (if x ∈ B then x else y)) i
  let F := fun i => graphOn (Cantor D) (g i)
  have t : Fn D F := by unfold F g; uniform
  have k : ∀ i ∈ omegaZ, F i ∈ maps D (Cantor D) L := by
    intro i e
    refine maps_iff.mpr ⟨t.val (m.trans _ o e),graph_fn (fun x _ => ?_)⟩
    exact value (stream.mp (h.2.1 _ (show (if x ∈ B then x else y) ∈ B from by split <;> assumption))).2 e
  refine ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨b,maps_iff.mpr
    ⟨graph_mem (q := F) m o t,graph_fn k⟩⟩,?_⟩⟩
  rw [left_pair,right_pair]
  intro x e r j w
  apply h.2.2 x e r j
  intro n q
  obtain ⟨y,v,s⟩ := w _ q
  refine ⟨_,v,fun i k => ?_⟩
  obtain ⟨n,rfl⟩ := omegaZ_cases q
  have i' : i ∈ omegaZ := by obtain ⟨_,_,rfl⟩ := natZ_cases k; exact natZ_in_omega _
  have p := s _ k
  simpa only [ev_graph i',F,ev_graph ((mem_powers.mp a).2 v),g,v,ite_true] using p

end Labels

end Fusion

end
end UniversalDet.Literature
