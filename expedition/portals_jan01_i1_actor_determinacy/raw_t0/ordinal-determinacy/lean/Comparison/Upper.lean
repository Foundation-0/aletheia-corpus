import Comparison.Height

/-! Choose the auxiliary domain of the tuple game only after fixing
the small structure. The code of the actual winning rule is named
in the higher rank. No witness sequence is required to lie in M. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Heights
variable {θ Λ : Ord}


open Language

theorem game_domain (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (o : I.IsOrdinal) (u : IsMeasure D I U) (hx : X ∈ D) (s : I ⊆ X)
    (hl : L ∈ CountableIn D (Tables D X)) (hk : K ∈ CountableIn D X) :
    ∃ Y ∈ D, X ⊆ Y ∧ Tuples.Arena D I Y U ∧
      ∀ w : Weak.Program D (Tuples.moves D I Y U), w.Wins .second (Tuples.game D I Y U) →
      Prepare D (fun _ H => ∃ B b, Realized D I X L K U H B b) := by
  obtain ⟨Y,hy,_,t,J,hj,g⟩ := Prepare.realize m hx
    (Prepare.both m dc (prepare_elementary m dc hx hl) (Prepare.seed hx hk))
  have sub : I ⊆ Y := fun _ e => t (s e)
  obtain ⟨x,xi⟩ := u.domain
  have c : Tuples.Arena D I Y U := ⟨m,dc,hi,hy,⟨_,sub xi⟩,u⟩
  refine ⟨Y,hy,t,c,?_⟩
  intro w win
  apply (Prepare.both m dc (Prepare.seed hy hj) (Control.extension_for c win o sub)).refine_of
  rintro _ _ _ H _ _ ⟨k,B,b,e⟩
  have inc : J ⊆ B := fun _ l => e.contains (mem_inter.mpr ⟨k l,(countable_parts hj).2 l⟩)
  obtain ⟨h,p⟩ := g B e.countable inc e.closed
  refine ⟨_,b,trace_small m hx e.countable,h,
    fun _ a => mem_inter.mpr ⟨p a,(countable_parts hk).2 a⟩,?_,
    mem_inter.mpr ⟨e.seed,s e.point⟩,e.point,e.hits,?_⟩
  · intro x k
    obtain ⟨a,v⟩ := mem_inter.mp k
    exact mem_inter.mpr ⟨e.contains (mem_inter.mpr ⟨a,t v⟩),v⟩
  · exact fun _ k => e.controlled _ (mem_inter.mp k).1

theorem second (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (hg : G ∈ D) (hd : d ∈ D) (idx : Index (measures D I) G d)
    (s : SmallStage D I X d K) (hl : L ∈ CountableIn D (Tables D X)) :
    ∃ Y ∈ D, X ⊆ Y ∧ ∃ w : Weak.Program D (Tuples.moves D I Y U),
      w.Wins .second (Tuples.game D I Y U) ∧
      ∃ θ : Ord, θ.toZFSet ∈ D ∧ ∀ Λ ≥ θ, Λ.toZFSet ∈ D →
        X ∈ rankIn D Λ ∧ ∃ J ∈ CountableIn D (rankIn D Λ),
        (∃ M ∈ CountableIn D (rankIn D Λ), J ⊆ M ∧ Hull M (rankIn D Λ)) ∧
        ∀ M ∈ CountableIn D (rankIn D Λ), J ⊆ M → Hull M (rankIn D Λ) →
          X ∈ M ∧ Y ∈ M ∧ K ∈ M ∧ L ∈ M ∧ w.code ∈ M ∧ U ∈ M ∧
          IndexedContext D I (rankIn D Λ) M G d ∧
          (∃ B b, Realized D I X L K U M B b ∧ Realizes I M U b ∧ Least I U (trace D I M) b) ∧
          ∀ B b, Realized D I X L K U M B b → Least I U (trace D I M) b := by
  obtain ⟨Y,hy,t,c,z⟩ := game_domain m dc hi o u s.internal s.domain hl s.constants
  obtain ⟨w,win⟩ := Tuples.nonempty_wins c ta
  have p := Prepare.both m dc (Prepare.named m s.internal)
    (Prepare.both m dc (Prepare.named m hy) (Prepare.both m dc (Prepare.named m (countable_parts s.constants).1)
    (Prepare.both m dc (Prepare.named m (countable_parts hl).1)
      (Prepare.both m dc (Prepare.named m (w.internal m)) (Prepare.named m u.internal)))))
  have l := Prepare.both m dc (indexed_stage m dc hi o hg hd idx) (z w win)
  obtain ⟨θ,hθ,stage⟩ := ranks m dc s.internal (Prepare.both m dc p l)
  refine ⟨Y,hy,t,w,win,θ,hθ,?_⟩
  intro Λ le e
  obtain ⟨rX,J,hJ,ne,z'⟩ := stage Λ le e
  refine ⟨rX,J,hJ,ne,?_⟩
  intro M hm j' a
  obtain ⟨⟨x,y,k,l,h,hu⟩,j,B,b,r⟩ := z' _ hm j' a
  have v := j a
  exact ⟨x,y,k,l,h,hu,v,⟨_,_,r,v.realizes u r.index r.hit,s.minimum v hu u r⟩,
    fun _ _ e => s.minimum v hu u e⟩
end Heights

end
end UniversalDet.TA
