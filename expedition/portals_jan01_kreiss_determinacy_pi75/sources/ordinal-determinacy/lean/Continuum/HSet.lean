import Continuum.SmallH

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet

theorem hit (t : T.IsTransitive) (h : β < T.rank) : ∃ x ∈ T, x.rank = β := by
  have g (x : Z) : x ∈ T → β ≤ x.rank → ∃ y ∈ T, y.rank = β := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro a b
      rcases b.eq_or_lt with rfl|w
      · exact ⟨x,a,rfl⟩
      by_contra f
      apply (not_le.mpr w) (rank_le_iff.mpr ?_)
      intro y k
      exact lt_of_not_ge (fun l => f (ih y k (t _ a k) l))
  by_contra f
  exact (not_le.mpr h) (rank_le_iff.mpr fun y k => lt_of_not_ge fun l => f (g y k l))

theorem height (m : ModelsZF M) (a : Κ ∈ M) (n : Next M ρ δ)
    (v : T ∈ M) (t : T.IsTransitive) (l : Lists M Κ T) : T.rank < δ := by
  by_contra! w
  let F := filterPairs (prod T δ.toZFSet) (RankIs M)
  have r : F ∈ M := Long.filter_in m (m.product v n.mem)
    (rank_is (some none) none) (i := Fin.elim0) (fun j => Fin.elim0 j) (fun _ _ _ => Iff.rfl)
  have b (x y) (e : pair x y ∈ F) : y = x.rank.toZFSet := by
    obtain ⟨p,q⟩ := pair_filterPairs.mp e
    obtain ⟨u,h⟩ := pair_mem_prod.mp p
    exact (rankIs_iff m (m.trans _ v u) (m.trans _ n.mem h)).mp q
  apply n.large
  apply Lists.chain l _ m a v n.mem
  refine ⟨F,r,fun _ _ _ i j => (b _ _ i).trans (b _ _ j).symm,?_⟩
  intro i k
  obtain ⟨β,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp k
  obtain ⟨x,u,e⟩ := hit t (h.trans_le w)
  exact ⟨x,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,k⟩,
    (rankIs_iff m (m.trans _ v u) (m.trans _ n.mem k)).mpr (by rw [e])⟩⟩

def Test (M I x : Z) :=
  ∃ T ∈ M, (∀ y ∈ T, ∀ z ∈ y, z ∈ T) ∧ x ∈ T ∧ ∃ F ∈ M, Approx.Surjects I T F

theorem test_iff (m : ModelsZF M) (a : I ∈ M) : Test M I x ↔ Small M I x := by
  constructor
  · rintro ⟨T,v,t,h,F,f,g,u⟩
    exact ⟨T,v,t,h,F,f,isFunc_unique g,u⟩
  rintro ⟨T,v,t,h,F,f,g,u⟩
  exact ⟨T,v,t,h,Columns.total m a v ⟨x,h⟩ f g u⟩

theorem test_code (i j : ι) : Expressible (fun M v => Test M (v i) (v j)) := by
  unfold Test Approx.Surjects
  firstOrder

theorem hereditary_mem (m : ModelsZF M) (a : Κ ∈ M) : hereditary M Κ ∈ M := by
  obtain ⟨δ,n⟩ := next_exists m a
  have e : hereditary M Κ = (rankIn M δ).sep (Test M Κ) := by
    ext x
    rw [member m,mem_sep,test_iff m a]
    apply (and_iff_right_of_imp _).symm
    rintro ⟨T,v,t,h,l⟩
    exact rankIn_iff.mpr ⟨m.trans _ v h,(rank_lt_of_mem h).trans (height m a n v t l)⟩
  rw [e]
  exact (test_code (some (0 : Fin 1)) none).sep m (m.rank_mem n.mem) (fun _ => Κ) (fun _ => a)

end
end CanonicalContinuum.Star
