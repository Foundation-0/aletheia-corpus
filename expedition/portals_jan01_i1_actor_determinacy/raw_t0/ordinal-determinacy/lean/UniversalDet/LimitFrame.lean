import UniversalDet.LimitPullTag
import UniversalDet.FinalTransfer

/-!
# One countable ground carrying all the diagonal witnesses

For each bound choose an actual embedding and name its two endpoints,
its graph and its predicate set by four ordinal-indexed tables. Thus
one elementary collapse suffices for the whole family. A final forcing
extension of this single ground remains to be constructed separately.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

variable {M N T W : Z} {π : Z → Z} {θ Θ κ K : Ord}
    {E D : Ord → Z} {d g : Ord → Ord}

/-- Exactly the earlier data needed by DiagonalStage, before choosing W. -/
structure Frame (Θ : Ord) (E : Ord → Z) (g : Ord → Ord) (K : Ord) : Prop where
  tower : Tower Θ E g
  bound : K < Θ
  limit : IsSuccLimit K
  closed : ∀ i < K, g i < K
  embeddings : ∀ b < Θ, ∃ η > b, ∃ ζ < Θ, ∃ (P : Z → Prop) (q : Z → Z),
    Tagged (E 0) E P K η ζ q ∧ graphOn (rankIn (E 0) η) q ∈ E 0

theorem Frame.diagonal (f : Frame θ D d κ) (sub : D κ ⊆ W)
    (old : OldPlays (D κ) W) (m : ModelsZFC W) : DiagonalStage (D 0) D d θ κ W :=
  ⟨f.tower.segments,f.bound,
    fun _ hx => (f.tower.ords _ f.tower.lim.pos _).mpr ((f.tower.zf f.tower.lim.pos).rankOrdinal hx),
    f.tower.ords _ f.bound,f.limit,f.closed,f.embeddings,sub,old,m⟩

structure Witness (Θ : Ord) (E : Ord → Z) (K : Ord) where
  src : Ord
  tgt : Ord
  pred : Z → Prop
  fn : Z → Z
  elem : Tagged (E 0) E pred K src tgt fn
  code : graphOn (rankIn (E 0) src) fn ∈ E 0
  small : tgt < Θ

namespace Witness

def graph (w : Witness Θ E K) := graphOn (rankIn (E 0) w.src) w.fn
def tags (w : Witness Θ E K) := (E 0).sep (tagSet E w.pred)

theorem src_lt (w : Witness Θ E K) : w.src < Θ :=
  w.elem.moves.trans ((rankIn_iff.mp (w.elem.elem.maps (w.elem.ordinal w.elem.src))).2.trans w.small)

end Witness

def Family (Θ : Ord) (E : Ord → Z) (K : Ord) := Ord → Witness Θ E K

theorem Frame.family (f : Frame Θ E g K) :
    ∃ F : Family Θ E K, ∀ b < Θ, b < (F b).src := by
  have h (b : Ord) (hb : b < Θ) : ∃ w : Witness Θ E K, b < w.src := by
    obtain ⟨η,hi,ζ,hζ,P,q,e,hg⟩ := f.embeddings _ hb
    exact ⟨⟨η,ζ,P,q,e,hg,hζ⟩,hi⟩
  classical
  let F : Family Θ E K := fun b =>
    if hb : b < Θ then (h b hb).choose else (h 0 f.tower.lim.pos).choose
  refine ⟨F,?_⟩
  intro b hb
  unfold F
  rw [dite_eq_left hb]
  exact (h b hb).choose_spec

def parameters (F : Family Θ E K) : Set Z :=
  {K.toZFSet,table Θ (fun i => (F i).src.toZFSet),table Θ (fun i => (F i).tgt.toZFSet),
    table Θ (fun i => (F i).graph),table Θ (fun i => (F i).tags)}

theorem parameters_countable (F : Family Θ E K) : (parameters F).Countable :=
  ((((Set.countable_singleton _).insert _).insert _).insert _).insert _

namespace Collapse
variable (c : Collapse M N π θ Θ D E d g T)
include c

theorem pull_witness (hk : κ < θ) (hk' : up π κ = K) {a : Ord} (ha : a < θ)
    (w : Witness Θ E K) (high : up π a < w.src)
    (hs : Named M π w.src.toZFSet) (ht : Named M π w.tgt.toZFSet)
    (hg : Named M π w.graph) (hp : Named M π w.tags) :
    ∃ η > a, ∃ ζ < θ, ∃ (P : Z → Prop) (q : Z → Z),
      Tagged (D 0) D P κ η ζ q ∧ graphOn (rankIn (D 0) η) q ∈ D 0 := by
  obtain ⟨η,hη,se⟩ := c.pull_ord hs w.src_lt
  obtain ⟨ζ,hζ,te⟩ := c.pull_ord ht w.small
  have hi := (c.lt (c.mem ha) (c.mem hη)).mpr (high.trans_eq se.symm)
  have e : Tagged (E 0) E w.pred (up π κ) (up π η) (up π ζ) w.fn := by
    rw [hk',se,te]
    exact w.elem
  have h₁ : Named M π (graphOn (rankIn (E 0) (up π η)) w.fn) := by rw [se]; exact hg
  have h₂ : graphOn (rankIn (E 0) (up π η)) w.fn ∈ E 0 := by rw [se]; exact w.code
  obtain ⟨j,h⟩ := c.tagged hk hη hζ e h₁ h₂ hp
  exact ⟨η,hi,ζ,hζ,_,j,h⟩

theorem frame (f : Frame Θ E g K) (F : Family Θ E K)
    (high : ∀ b < Θ, b < (F b).src)
    (names : ∀ x ∈ parameters F, Named M π x) :
    ∃ κ < θ, up π κ = K ∧ Frame θ D d κ := by
  obtain ⟨k,hk,eq⟩ := c.pull_ord (names _ (Or.inl rfl)) f.bound
  have lim := (c.lim (c.mem hk)).mpr (eq.symm ▸ f.limit)
  refine ⟨k,hk,eq,c.collapsed,hk,lim,?_,?_⟩
  · intro i hi
    have hit := hi.trans hk
    apply (c.lt (c.mem (c.small i hit)) (c.mem hk)).mpr
    rw [c.bound _ hit,eq]
    exact f.closed _ (((c.lt (c.mem hit) (c.mem hk)).mp hi).trans_eq eq)
  · intro a ha
    refine c.pull_witness hk eq ha (F (up π a)) (high _ (c.below ha)) ?_ ?_ ?_ ?_
    · exact c.read_table (E := fun i => (F i).src.toZFSet) (names _ (Or.inr (Or.inl rfl))) ha
    · exact c.read_table (E := fun i => (F i).tgt.toZFSet)
        (names _ (Or.inr (Or.inr (Or.inl rfl)))) ha
    · exact c.read_table (E := fun i => (F i).graph)
        (names _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ha
    · exact c.read_table (E := fun i => (F i).tags)
        (names _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ha

end Collapse

/-- The full countable collapse, still allowing countably many additional
parameters and ambient one-predicate expansions. -/
theorem countable_frame (f : Frame Θ E g K) {a : Set Z} (ha : a.Countable)
    (P : ℕ → Z → Prop) :
    ∃ (M N : Z) (π : Z → Z) (θ : Ord) (D : Ord → Z) (d : Ord → Ord) (T : Z) (κ : Ord),
      Collapse M N π θ Θ D E d g T ∧ up π κ = K ∧ Frame θ D d κ ∧
      (D κ : Set Z).Countable ∧ (∀ x ∈ a, Named M π x) ∧ ∀ i, Expanded M N π (P i) := by
  obtain ⟨F,high⟩ := f.family
  obtain ⟨M,N,π,θ,D,d,T,c,names,exp⟩ :=
    countable_tower f.tower ((parameters_countable F).union ha) P
  obtain ⟨k,hk,eq,h⟩ := c.frame f F high (fun x hx => names x (Or.inl hx))
  exact ⟨M,N,π,θ,D,d,T,k,c,eq,h,c.stage_count hk,fun x hx => names x (Or.inr hx),exp⟩

end
end UniversalDet.Limit
