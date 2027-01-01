import Foundations.PovedaCone

/-! Local closed extensions for the actual tower. In particular every
individual set of the ambient forcing extension lies in one of these
extensions of the ultrapower (Berkeley, Corollary 2.19). -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Sealing

theorem cover (w : Founded M κ g) (unb : UnboundedSupercompacts M)
    (hx : x ∈ extension M g) :
    ∃ W, W ⊆ extension M g ∧ x ∈ W ∧ g ∈ W ∧ ClosedExtension w.target W := by
  have m := w.model.1
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hx
  have r := w.forcing.order.conditions
  obtain ⟨U,hu,t,k,s,_,_,_,b,cl,H,hH,gen,e⟩ :=
    generic w unb (m.pair _ r _ hτ)
  have p := t _ k (mem_pair.mpr (.inl rfl))
  have n := t _ k (mem_pair.mpr (.inr rfl))
  have d := b.zf gen
  have h : imageSupport w.map U ∈ extension w.target H := e ▸ d.union _ (b.generic_mem gen)
  obtain ⟨u,_,a⟩ := recover w hu t s p d h
  exact ⟨_,evaluations_subset (eval_extension _ _) (w.forcing.zf w.gen) w.internal hH,
    val_mem d a (d.trans _ u n),a,closed_extension b cl gen⟩

theorem correct (h : ClosedExtension D W) (d : ModelsZFC D) (ds : UnboundedSupercompacts D)
    (cnt : (D : Set Z).Countable) (hx : X ∈ D) (ha : A ∈ D) (sub : A ⊆ CountableIn D X)
    (c : OnClub W X A) : OnClub D X A := by
  obtain ⟨P,R,t,g,b,ht,cl,gen,rfl⟩ := h
  have y : (max X.rank P.rank).toZFSet ∈ D := by
    rcases le_total X.rank P.rank with r|r
    · rw [max_eq_right r]; exact d.1.rankOrdinal b.order.conditions
    · rw [max_eq_left r]; exact d.1.rankOrdinal hx
  obtain ⟨δ,l,sk⟩ := ds _ y
  obtain ⟨x,p⟩ := max_lt_iff.mp l
  exact total_correct d cnt (sk.2.1.limit d.1 sk.1.le) (build d cnt ds sk) b ht
    (Persist.Total.closed d b cl) p gen _ hx x _ ha sub c

theorem old (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) : OldPlays w.target (extension M g) := by
  intro X hx p hp
  exact w.sequence cnt unb (v := fun i => (p i).val) hp
    (fun i => w.trans _ hx (p i).property)

theorem stationary (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hx : X ∈ w.target) (ha : A ∈ w.target)
    (sub : A ⊆ CountableIn w.target X) (c : OnClub (extension M g) X A) :
    OnClub w.target X A := by
  obtain ⟨C,k,l⟩ := c
  obtain ⟨W,inc,hc,_,z⟩ := cover w unb k.member
  have d := w.model_target
  have ds := (CardinalCode.unbounded w.model.1 d.1 w.elem).mp unb
  have dc : (w.target : Set Z).Countable :=
    (extension_countable cnt g).mono (fun _ h => w.internal h)
  obtain ⟨r,a,_⟩ := z.facts d ds dc
  exact correct z d ds dc hx ha sub
    ⟨C,same_club d.1 w.internal r (old w cnt unb) a hx k hc,l⟩

end
end UniversalDet.Foundations.Poveda
