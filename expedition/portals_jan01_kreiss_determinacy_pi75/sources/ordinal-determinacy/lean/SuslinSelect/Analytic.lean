import SuslinSelect.Sequences

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
structure Bound (D K : Z) : Prop where
  zf : ModelsZF D
  label : K ∈ D
  ord : K.IsOrdinal
  omega : omegaZ ⊆ K

def Explicit (D : Z) (p : Z → Z → Z → Prop) :=
  Pred D fun z => p (left z) (left (right z)) (right (right z))

def Represented (D K : Z) (p : Z → Z → Prop) :=
  ∃ T, Closed D K T ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
    p x y ↔ ∃ t ∈ sequences D K, At T x y t

def tree (D K : Z) (p : Z → Z → Z → Prop) :=
  (Space D K).sep fun z => p (left z) (left (right z)) (right (right z))

variable {p₀ : Z → Z → Z → Prop}

theorem at_tree : At (tree D K p₀) x y t ↔
    (x ∈ Cantor D ∧ y ∈ Cantor D ∧ t ∈ sequences D K) ∧ p₀ x y t := by
  simp only [At,tree,Space,mem_sep,pair_mem_prod,left_pair,right_pair]

theorem make (b : Bound D K) (c : Explicit D p₀) (h : Stable D K p₀) :
    Closed D K (tree D K p₀) := by
  refine ⟨b.label,b.ord,Rel.sep b.zf (Space.old b.zf b.label) c,sep_subset,?_⟩
  intro x a y d t l g
  choose f hf r hr u hu e using fun n : ℕ => g _ (natZ_in_omega n)
  refine at_tree.mpr ⟨⟨a,d,l⟩,h (f := f) (g := r) (h := u) a d l ?_ ?_ ?_
    (Soon.all fun n => ⟨hf n,hr n,hu n,(at_tree.mp (e n).1).2⟩)⟩
  all_goals
    intro i w
    obtain ⟨k,rfl⟩ := omegaZ_cases w
    refine ⟨k+1,fun j z => ?_⟩
  · exact ((e j).2.1 _ (natZ_lt.mpr z)).symm
  · exact ((e j).2.2 _ (natZ_lt.mpr z)).1.symm
  exact ((e j).2.2 _ (natZ_lt.mpr z)).2.symm

theorem represented {Q : Z → Z → Prop} (b : Bound D K) (c : Explicit D p₀)
    (h : Stable D K p₀) (w : ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      Q x y ↔ ∃ t ∈ sequences D K, p₀ x y t) : Represented D K Q := by
  refine ⟨_,make b c h,?_⟩
  intro x a y d
  rw [w _ a _ d]
  exact exists_congr fun t => and_congr_right fun v =>
    ⟨fun e => at_tree.mpr ⟨⟨a,d,v⟩,e⟩,fun e => (at_tree.mp e).2⟩

theorem Bound.empty (b : Bound D K) : ∃ t, t ∈ sequences D K :=
  ⟨graphOn omegaZ (fun _ => natZ 0),stream.mpr
    ⟨graph_mem b.zf b.zf.omega_mem (Tm.const (natZ_mem b.zf 0)),
      graph_fn (fun _ _ => b.omega (natZ_in_omega 0))⟩⟩

end
end VerificationMaster.SuslinSelect
