import Foundations.OrderReflect

/-! The ordinal cut of the generic embedding is tested entirely
in the ground. A covered point suffices on the image side. -/
namespace UniversalDet.Foundations.OrderTest
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}
open Blend
variable {β' ξ : Ord}
open Foundation

variable (w : Founded M κ g)

theorem covers (unb : UnboundedSupercompacts M) (s : Site M κ U P)
    (h : p ∈ P) : w.map p ∈ covered (w.map P) (canonical w U P) := by
  have m := w.model.1
  have c := s.club.domain h
  obtain ⟨S,i,j⟩ := s.supply w unb (Requested.count m c s.levels.member) (countable_parts c).2
  have a := (w.elem.mem (countable_parts c).1 s.club.member).mp h
  refine covered_iff.mpr ⟨a,_,i.mem w,?_⟩
  have e : w.map p = imageSupport w.map p := countable_image m w.image c
  rw [e]
  exact subset_seed _ j

theorem criterion (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (s : Site M κ U P) (d : Amalgamates (rankIn M κ) P)
    (h : a ∈ M) (x : X ∈ M) (o : X.IsOrdinal) (l : X ⊆ U) :
    w.map a ∈ X ↔ Possible M (rankIn M κ) P a X := by
  have m := w.model.1
  have k := m.rank_mem w.card.2.1.1
  have i := s.club.member
  have n := w.model_target.1
  have t : (w.target : Set Z).Countable := (extension_countable cnt g).mono (fun _ h => w.internal h)
  have b := s.base w
  have r := s.generic w unb
  have j := w.elem.maps x
  have u := w.elem.maps h
  have z := event_image m w.image (b.zf r) s.levels.member x l o.isTransitive
    (b.ground r j) (b.generic_mem r) (s.union w unb) (b.ground r u)
  constructor
  · intro e
    obtain ⟨p,f,q⟩ := truth b r u j (z.mpr e)
    exact (possible_map m cnt w.image n t k i h x).mpr ⟨_,r.cond _ f,q⟩
  rintro ⟨p,f,q⟩
  have j' := (guard_map m cnt w.image n t k i h x f).mp q
  exact z.mp (from_covered n t (w.elem.maps k) (w.elem.maps i)
    (amalgamates_map m w.image k i d) r j (maps_ordinal w.elem m.trans w.trans x o) u
    (covers w unb s f) j')

theorem old (h : a ∈ M) (o : a.IsOrdinal) :
    w.map a ∈ M ∧ (w.map a).IsOrdinal := by
  have u := maps_ordinal w.elem w.model.1.trans w.trans h o
  have e := w.internal (w.elem.maps h)
  have l : (w.map a).rank.toZFSet ∈ extension M g := by rwa [u.toZFSet_rank_eq]
  exact ⟨u.toZFSet_rank_eq ▸ Successor.old_ordinal w.forcing l,u⟩

theorem agree (v : Founded M κ H) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (h : a ∈ M) (o : a.IsOrdinal) : w.map a = v.map a := by
  have compare (X) (x : X ∈ M) (e : X.IsOrdinal) : w.map a ∈ X ↔ v.map a ∈ X := by
    obtain ⟨_,t,l,_,s,d⟩ := Blend.lemma220 w.model w.card unb x
    exact (criterion w cnt unb s d h x e (t _ l)).trans (criterion v cnt unb s d h x e (t _ l)).symm
  obtain ⟨i,p⟩ := old w h o
  obtain ⟨j,q⟩ := old v h o
  rcases p.mem_trichotomous q with k|k|k
  · exact (mem_irrefl _ ((compare _ j q).mp k)).elim
  · exact k
  exact (mem_irrefl _ ((compare _ i p).mpr k)).elim

theorem fixed (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) (h : a ∈ M) (o : a.IsOrdinal) :
    Successor.Fixed (Tower.build m cnt unb sk) a := by
  let w : ∀ g : Generics M κ, Founded M κ g.val :=
    fun g => ⟨⟨m,sk,g.property⟩,precipitous m cnt unb sk _ g.property⟩
  exact fun i j => agree (w i) (w j) cnt unb h o

end
end UniversalDet.Foundations.OrderTest
