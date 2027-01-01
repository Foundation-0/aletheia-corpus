import Goldberg.NamedIndex

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem Origin.cover (o : Origin φ M X z T I H) (m : ModelsZF D)
    (dc : DC D) (ad : AD D) (a : M ∈ D) (tr : X.IsTransitive) (sm : X ⊆ hereditary D) :
    ImageOf D (Cantor D) M := by
  obtain ⟨F,e,_⟩ := hereditary_truth m dc ad
  obtain ⟨G,g,l⟩ := list_tables m dc a
  obtain ⟨q,s⟩ := o.supply m dc a sm
  have k := decodeName_fn m a g s.1
  have v := e.covers.1
  have b := m.trans _ a o.seed
  apply image_fn m (m.power _ m.omega_mem)
    (f := fun y => if decodeName M G q (ev F y) ∈ M then decodeName M G q (ev F y) else X)
  · generalize decodeName M G q = h at k ⊢
    unfold Fn
    model
  · intro y _
    split
    · assumption
    exact o.seed
  intro x i
  obtain ⟨y,u,r⟩ := decodeNamed m dc a l s (o.all_named m a tr i)
  obtain ⟨w,j,c⟩ := im_iff.mp (e.covers.2.2 u)
  exact ⟨_,j,by simp only [c,r,ite_eq_left i]⟩

theorem Origin.small (o : Origin φ M X z T I H) (m : ModelsZF D)
    (dc : DC D) (ad : AD D) (a : M ∈ D) (tr : X.IsTransitive) (sm : X ⊆ hereditary D)
    (t : Theta D K) : ordinalRank M ∈ K ∧ T ∈ K := by
  have w : ordinalRank M ∈ K := by
    apply CutRanks.image_lt m t (isOrdinal_toZFSet _)
    intro _
    obtain ⟨G,g,f,s⟩ := o.cover m dc ad a tr sm
    have r : Fn D (fun x => ordinalRank (ev G x)) := (ordinalRank_fn m).use (by model)
    apply image_fn m (m.power _ m.omega_mem) r
    · intro x i
      obtain ⟨y,b,h⟩ := (isFunc_iff.mp f).2.2 x i
      rw [ev_eq (isFunc_iff.mp f).2.1 h]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem b)
    intro y i
    obtain ⟨x,j,rfl⟩ := levels_filled o.trans i
    obtain ⟨_,h,rfl⟩ := s _ j
    exact ⟨_,h,rfl⟩
  refine ⟨w,t.2.1.mem_trans ?_ w⟩
  rw [← (o.ord.mem o.top).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem (o.trans _ o.time o.top))

theorem cantor_transitive (m : ModelsZF D) : (Cantor D).IsTransitive := by
  intro x i y j
  obtain ⟨n,rfl⟩ := omegaZ_cases ((mem_powers.mp i).2 j)
  exact CodesAD.tag_real m n

theorem Origin.below (o : Origin φ M (Cantor D) z T I H) (m : ModelsZF D)
    (dc : DC D) (ad : AD D) (a : M ∈ D) (t : Theta D K) : T ∈ K :=
  (o.small m dc ad a (cantor_transitive m) (fun _ i => real_object m i) t).2
end
end VerificationMaster.Goldberg
