import Cutoffs.Arrays

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

def Two (X : Z) := ∃ x ∈ X, ∃ y ∈ X, x ≠ y

theorem Two.ne (h : Two X) : X.Nonempty := by
  obtain ⟨x,a,_⟩ := h
  exact ⟨x,a⟩

theorem ordinal_two (lo : 2 ≤ γ) : Two γ.toZFSet :=
  ⟨natZ 0,sub lo (show natZ 0 ∈ natZ 2 from natZ_lt.mpr (by decide)),
    natZ 1,sub lo (show natZ 1 ∈ natZ 2 from natZ_lt.mpr (by decide)),
    fun e => Nat.zero_ne_one (natZ_inj.mp e)⟩

theorem two_words (m : ModelsZF D) (hx : X ∈ D) (h : Two X) : Two (sequences D X) := by
  obtain ⟨x,a,y,b,ne⟩ := h
  refine ⟨_,constant_word m hx a,_,constant_word m hx b,fun e => ne ?_⟩
  have t := congrArg (fun f => ev f (natZ 0)) e
  simpa only [ev_graph (natZ_in_omega 0)] using t

theorem binary (m : ModelsZF D) (hx : X ∈ D) (h : Two X) :
    ImageOf D (sequences D X) (Cantor D) := by
  classical
  obtain ⟨x,a,y,b,ne⟩ := h
  have w := m.omega_mem
  have u := m.trans _ hx a
  have v := m.trans _ hx b
  let q (f : Z) := omegaZ.sep fun i => ev f i = x
  have r : Fn D q := by unfold q; model
  apply image_fn m (sequences_in m hx) r
    (fun _ t => mem_powers.mpr ⟨r.val (word.mp t).1,sep_subset⟩)
  intro s t
  obtain ⟨hs,sub⟩ := mem_powers.mp t
  let f (i : Z) := if i ∈ s then x else y
  refine ⟨_,word.mpr ⟨graph_mem m w (q := f) (by unfold f; model),
    graph_fn fun i _ => by unfold f; split <;> assumption⟩,?_⟩
  ext i
  unfold q
  rw [mem_sep]
  by_cases k : i ∈ s
  · exact iff_of_true ⟨sub k,by rw [ev_graph (sub k)]; exact ite_eq_left k⟩ k
  exact iff_of_false (fun e => ne.symm (by simpa only [ev_graph e.1,f,ite_eq_right k] using e.2)) k

theorem binary_inverse (m : ModelsZF D) : ImageOf D (Cantor D) (sequences D (2 : Ord).toZFSet) := by
  classical
  have w := m.omega_mem
  have lo : natZ 0 ∈ (2 : Ord).toZFSet := by
    change natZ 0 ∈ natZ 2
    exact natZ_lt.mpr (by decide)
  have hi : natZ 1 ∈ (2 : Ord).toZFSet := by
    change natZ 1 ∈ natZ 2
    exact natZ_lt.mpr (by decide)
  have a := natZ_mem m 0
  have b := natZ_mem m 1
  let q (s : Z) := graphOn omegaZ fun i => if i ∈ s then natZ 0 else natZ 1
  have hq : Fn D q := by unfold q; model
  have map (s : Z) (t : s ∈ Cantor D) : q s ∈ sequences D (2 : Ord).toZFSet :=
    word.mpr ⟨hq.val (mem_powers.mp t).1,graph_fn fun i _ => by split <;> assumption⟩
  apply image_fn m (cantor_mem m) hq map
  intro y t
  obtain ⟨hy,f⟩ := word.mp t
  let s := omegaZ.sep fun i => ev y i = natZ 0
  have hs : s ∈ Cantor D := mem_powers.mpr ⟨Rel.sep m w (by model),sep_subset⟩
  refine ⟨s,hs,graph_ext (word.mp (map _ hs)).2 f ?_⟩
  intro i k
  unfold q
  rw [ev_graph k]
  split
  · rename_i e; exact (mem_sep.mp e).2.symm
  rename_i e
  have n : ev y i ∈ natZ 2 := value f k
  obtain ⟨j,l,d⟩ := natZ_cases n
  have z : j ≠ 0 := by rintro rfl; exact e (mem_sep.mpr ⟨k,d.symm⟩)
  have r : j = 1 := by omega
  rwa [← r]

theorem two_mem (m : ModelsZF D) : (2 : Ord).toZFSet ∈ D := natZ_mem m 2

end
end UniversalDet.Cutoffs
