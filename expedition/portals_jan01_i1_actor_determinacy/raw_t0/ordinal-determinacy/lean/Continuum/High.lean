import Continuum.CHStage
import UniversalDet.SearchSmallness
namespace CanonicalContinuum.High
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {B M N V P R G D I X Y H L F W A S T K p q r x y z i : Z}
variable {δ α β κ η ζ : UniversalDet.Ord} {j : Z → Z}
local notation "K₀" => κ.toZFSet

def Cofinal (A K F : Z) :=
  IsFunc A K F ∧ ∀ z ∈ K, ∃ i ∈ A, ∃ y ∈ K, pair i y ∈ F ∧ z ∈ y

theorem no_cofinal_of_jumps (m : ModelsZF M) (k : κ.toZFSet ∈ M)
    (jump : ∀ η > κ, η.toZFSet ∈ M → Limit.LiftedWitness M κ η) (a : α < κ)
    (f : F ∈ M) : ¬ Cofinal α.toZFSet K₀ F := by
  intro h
  let η := ({κ.toZFSet,F} : Z).rank
  have u := m.pair _ k _ f
  have l : κ.toZFSet ∈ rankIn M η := rankIn_iff.mpr
    ⟨k,rank_lt_of_mem (show κ.toZFSet ∈ ({κ.toZFSet,F} : Z) by simp)⟩
  have r : F ∈ rankIn M η := rankIn_iff.mpr
    ⟨f,rank_lt_of_mem (show F ∈ ({κ.toZFSet,F} : Z) by simp)⟩
  have w := (Ordinal.rank_toZFSet κ).symm.trans_lt (rankIn_iff.mp l).2
  obtain ⟨ζ,j,_,_,e,b⟩ := jump η w (m.rankOrdinal u)
  have s := rankIn_trans m.trans η
  have t := rankIn_trans m.trans ζ
  have c := s _ l (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)
  have g : κ.toZFSet ∈ j κ.toZFSet :=
    (maps_ordinal e s t l (isOrdinal_toZFSet _)).mem_trans
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr w) b.2
  have code : Expressible (fun _ (v : Fin 3 → Z) => Cofinal (v 0) (v 1) (v 2)) := by
    unfold Cofinal
    firstOrder
  have v : InModel (rankIn M η) ![α.toZFSet,κ.toZFSet,F] := by
    intro i; fin_cases i; exact c; exact l; exact r
  have h' : Cofinal (j α.toZFSet) (j κ.toZFSet) (j F) := (code.transfer e s t _ v).mp h
  rw [b.1 _ a] at h'
  obtain ⟨i,hi,y,_,p,q⟩ := h'.2 _ g
  obtain ⟨x,hx,n⟩ := (isFunc_iff.mp h.1).2.2 _ hi
  have u' := e.entry s t r n
  obtain ⟨β,iβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨γ,iγ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  rw [b.1 _ (iβ.trans a),b.1 _ iγ] at u'
  exact mem_asymm hx ((isFunc_unique h'.1 p u') ▸ q)

theorem big (m : ModelsZF M) (d : ExtendibleIn M κ) : Omega.Big M κ := by
  refine ⟨d.2.1,d.1,?_⟩
  intro α a F f g
  by_contra! n
  apply no_cofinal_of_jumps m d.2.1.1 d.2.2 a f
  refine ⟨g,?_⟩
  intro z hz
  obtain ⟨β,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
  obtain ⟨i,hi,t,p,q⟩ := n _ h
  have k := (pair_mem_prod.mp (g.1 p)).2
  refine ⟨_,hi,_,k,p,?_⟩
  rcases ((isOrdinal_toZFSet κ).mem k).mem_trichotomous (isOrdinal_toZFSet β) with l|l|l
  · exact (q ((isOrdinal_toZFSet β).isTransitive _ l)).elim
  · exact (q (fun _ s => l ▸ s)).elim
  exact l

theorem strong (m : ModelsZFC M) (d : ExtendibleIn M κ) : PowerBound M κ := by
  intro α h
  have a := (big m.1 d).low m.1 h
  have s := ((big m.1 d).limit m.1).succ_lt h
  have v : Short M κ (rankIn M (Order.succ α)) := Bounds.small_rank m d s
  apply v.sub m.1 (m.1.rank_mem ((big m.1 d).low m.1 s)) (m.1.power _ a)
    ⟨_,empty_space m.1 _⟩
  intro x hx
  obtain ⟨p,q⟩ := in_space.mp hx
  exact rankIn_iff.mpr ⟨q,((rank_mono p).trans_eq (Ordinal.rank_toZFSet _)).trans_lt
    (Order.lt_succ _)⟩

end
end CanonicalContinuum.High
