import Foundations.FusionLocal

/-! Choose one later column large enough to count the small order.
Its height can exceed a given bound below the tower height. -/
namespace UniversalDet.Foundations.Fusion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}

theorem column_bound (m : ModelsZFC M) (sk : SupercompactIn M κ)
    (hx : X ∈ rankIn M κ) (l : β < κ) (b : η < κ) :
    ∃ γ < κ, β < γ ∧ η < γ ∧ ∀ V, ModelsZF V → M ⊆ V →
      ∀ K, RevGen V (band β γ) K → Lists (extension V K) omegaZ X := by
  obtain ⟨μ,u,f,hf,fn,c⟩ := Magidor.small_rank m sk (rankIn_iff.mp hx).2
  let γ := Order.succ (max (max β μ) η)
  have h : γ < κ := (sk.2.1.limit m.1 sk.1.le).succ_lt (max_lt (max_lt l u) b)
  have j : max β μ < γ := (le_max_left _ _).trans_lt (lt_succ _)
  have r := (le_max_left _ _).trans_lt j
  refine ⟨_,h,r,(le_max_right _ _).trans_lt (lt_succ _),?_⟩
  intro V v s K gen
  have hd := s (Limit.Packing.low m.1 sk.2.1.1 h)
  have a := revBase v (s (Preserve.low (small_band m.1 sk l h)))
  have w := a.zf gen
  have inside : M ⊆ extension V K := fun _ y => a.ground gen (s y)
  have e : Lists (extension V K) μ.toZFSet (rankIn M X.rank) :=
    ⟨f,inside hf,isFunc_unique fn,c⟩
  have t := column_lists v hd (le_max_left β μ) j gen
  have z := e.adjust (Limit.Packing.sub (le_max_right β μ))
    (show X ⊆ rankIn M X.rank from fun _ y =>
      rankIn_iff.mpr ⟨m.1.trans _ (Preserve.low hx) y,rank_lt_of_mem y⟩)
  exact t.chain z w w.omega_mem (a.ground gen (Limit.Packing.low v hd j))
    (inside (Preserve.low hx))

theorem small_levy (m : ModelsZF M) (sk : SupercompactIn M κ)
    (l : α < κ) : levy α ∈ rankIn M κ :=
  levy_in (Magidor.cut m sk) (Magidor.ranked (Limit.Packing.low m sk.2.1.1 l) l)

theorem residual (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (l : α < κ)
    (gen : LevyGeneric M α H) (hh : H ∈ extension M g)
    (hx : X ∈ M) (f : Play (Letter X)) (hf : playZ f ∈ extension M g) :
    ∃ S ∈ rankIn M κ, ∃ J ∈ extension M g, RevGen M S J ∧ playZ f ∈ extension M J ∧
      ∃ D ∈ extension M H, D ⊆ S ∧ Atomless D ∧ RevGen (extension M H) D J ∧
        extension (extension M H) J = extension M J := by
  have m := w.model.1
  have t := small_levy m w.card l
  obtain ⟨A,ha,ea,F,hF,r,u,c⟩ := local_pair w cnt unb t hh
    (fun _ a => gen.cond _ a) gen.nonempty hx f hf
  obtain ⟨S,hs,B,s,atom,J,hj,j,e,i⟩ := pad w ha ea r hF
  refine ⟨_,hs,_,hj,j,i c,?_⟩
  apply s.free_quotient m (Preserve.low hs) (Preserve.low ha)
    (reverse_order m (Preserve.low t)) j gen _ atom
  rwa [e]

end
end UniversalDet.Foundations.Fusion
