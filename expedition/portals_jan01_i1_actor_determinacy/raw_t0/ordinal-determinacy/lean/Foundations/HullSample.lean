import Foundations.HullUnique

/-! Construct a sample with a partial enumeration on J. Sequence
closure refers only to sequences present in the enclosing model. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Limit.Packing

theorem choose (m : ModelsZFC M) (j : J ∈ M) (w : W ∈ M) (g : G ∈ M)
    {x : ℕ → Z} (h : seqZ x ∈ M) (p : ∀ n, x n ∈ values J W G) :
    ∃ f ∈ M, Collect omegaZ J W G f (seqZ x) := by
  let T : Forcing.Binary (Fin 3) := fun _ v n t =>
    ∃ y ∈ v 0, pair n y ∈ v 1 ∧ pair t y ∈ v 2
  have c : Definable T := by intro β v n t; unfold T; firstOrder
  have e := relation_mem m.1 c (v := ![W,seqZ x,G])
    (by intro n; fin_cases n; exact w; exact h; exact g) m.1.omega_mem j
  obtain ⟨F,l,t,k⟩ := Omega.select m m.1.omega_mem j e (by
    intro n i
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    obtain ⟨b,_,a,r⟩ := mem_sep.mp (p n)
    exact ⟨_,a,relation_iff.mpr ⟨i,a,_,b,(seqZ_apply _ _ _).mpr rfl,r⟩⟩)
  refine ⟨_,l,t,play_isFunc (fun n => ⟨_,(mem_sep.mp (p n)).1⟩),?_⟩
  intro n i
  obtain ⟨u,a,_⟩ := t.2 _ i
  obtain ⟨_,q,y,v,r,s⟩ := relation_iff.mp (k a)
  exact ⟨u,q,y,v,a,r,s⟩

theorem sample (m : ModelsZFC M) (j : J ∈ M) (w : W ∈ M) (t : Level omegaZ J)
    (c : Lift.Closed M J) (s : J ⊆ W) (a : A ∈ W) (r : R ∈ CountableIn M (ops M W)) :
    ∃ H ∈ M, H ⊆ W ∧ J ⊆ H ∧ A ∈ H ∧ Tower.Closes R W H ∧ Lists M J H ∧
      ∀ f, seqZ f ∈ M → seqZ f ∈ W → (∀ n, f n ∈ H) → seqZ f ∈ H := by
  obtain ⟨N,n,u,h⟩ := lists_of_count m.1 r
  let G := graph M J W A R N
  have g : G ∈ M := graph_mem m.1 j w (m.1.trans _ w a) (countable_parts r).1 n
  have l (k : ℕ) := t.trans _ t.1 (natZ_in_omega k)
  have add {i x} (b : i ∈ J) (d : x ∈ W) (e : Eval J W A R N G i x) :
      x ∈ values J W G := mem_sep.mpr ⟨d,_,b,pack m.1 j w g b d e⟩
  refine ⟨_,values_mem m.1 j w g,sep_subset,?_,?_,?_,
    ⟨_,g,unique (countable_parts r).2 u,fun _ b => (mem_sep.mp b).2⟩,?_⟩
  · intro x b
    exact add (t.2.2 _ (l 0) _ b) (s b) (.inl ⟨rfl,b⟩)
  · exact add (t.2.2 _ (l 1) _ (l 0)) a (.inr (.inl ⟨rfl,rfl⟩))
  · intro F d x b y e z q p
    obtain ⟨i,k,y'⟩ := h _ d
    obtain ⟨v',_,v,f⟩ := mem_sep.mp b
    obtain ⟨w',_,o,f'⟩ := mem_sep.mp e
    have b' := t.2.2 _ v _ o
    have e' := t.2.2 _ (t.trans _ t.1 k) _ b'
    exact add (t.2.2 _ (l 2) _ e') q (.inr (.inr (.inl
      ⟨_,e',rfl,_,k,_,d,y',_,b',rfl,_,v,_,o,rfl,_,v',_,w',f,f',p⟩)))
  intro f b d p
  obtain ⟨_,e,y⟩ := choose m j w g b p
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp y.1
  have i := c _ e (fun n => (x n).property)
  exact add (t.2.2 _ (l 3) _ i) d (.inr (.inr (.inr ⟨_,i,rfl,y⟩)))

end
end UniversalDet.Foundations.Hull
