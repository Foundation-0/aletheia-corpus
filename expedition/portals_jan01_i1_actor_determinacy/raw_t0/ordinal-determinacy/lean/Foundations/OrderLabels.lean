import Foundations.OrderSubfilter

/-! Compare the labels of points in two subsets of an ordinal. The
label on the smaller subset is at most that on the larger. The two
labellings may be computed in different transitive models. -/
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

abbrev At (M S y a : Z) := Foundation.Label M S (children S) y a

theorem edge (i : x ∈ S) (j : y ∈ S) (h : y ∈ x) : pair x y ∈ children S :=
  pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,j⟩,h⟩

theorem label_exists (m : ModelsZF M) (hs : S ∈ M) (h : y ∈ S) : ∃ a ∈ M, At M S y a := by
  suffices y ∈ Foundation.Good M S (children S) from (good_iff.mp this).2
  induction y using ZFSet.mem_wf.induction with
  | h y ih =>
    apply good_of_children m hs (children_mem m hs) h
    exact fun _ k l => ih _ (pair_filterPairs.mp l).2 k

theorem label_trans (m : ModelsZF M) (h : y ∈ S) (o : y.IsOrdinal)
    (i : a ∈ M) (p : At M S y a) : a.IsTransitive := by
  intro b j c k
  obtain ⟨z,hz,l,q⟩ := p.prev h i j
  obtain ⟨x,hx,t,r⟩ := q.prev hz (m.trans _ i j) k
  have e := o.mem_trans (pair_filterPairs.mp t).2 (pair_filterPairs.mp l).2
  obtain ⟨_,v,w⟩ := p.next h i hx (edge h hx e)
  exact Label.unique m hx (m.trans _ i v) (m.trans _ (m.trans _ i j) k) w r ▸ v

theorem label_ord (m : ModelsZF M) (h : y ∈ S) (o : y.IsOrdinal)
    (i : a ∈ M) (p : At M S y a) : a.IsOrdinal := by
  refine isOrdinal_iff_forall_mem_isTransitive.mpr ⟨label_trans m h o i p,?_⟩
  intro b j
  obtain ⟨z,hz,l,q⟩ := p.prev h i j
  exact label_trans m hz (o.mem (pair_filterPairs.mp l).2) (m.trans _ i j) q

theorem label_sub (m : ModelsZF M) (v : ModelsZF V) (l : S ⊆ T)
    (h : y ∈ S) (o : y.IsOrdinal) (i : a ∈ M) (j : b ∈ V)
    (p : At M S y a) (q : At V T y b) : a ⊆ b := by
  induction y using ZFSet.mem_wf.induction generalizing a b with
  | h y ih =>
    intro c k
    obtain ⟨z,hz,t,r⟩ := p.prev h i k
    have e := (pair_filterPairs.mp t).2
    obtain ⟨d,u,w⟩ := q.next (l h) j (l hz) (edge (l h) (l hz) e)
    have f := ih _ e hz (o.mem e) (m.trans _ i k) (v.trans _ j u) r w
    exact ((label_ord m h o i p).mem k).mem_of_subset_of_mem (label_ord v (l h) o j q) f u

def Appears (M S a : Z) := ∃ y ∈ S, At M S y a

theorem appears_mono (m : ModelsZF M) (v : ModelsZF V) (ht : T ∈ V) (l : S ⊆ T)
    (o : ∀ y ∈ S, y.IsOrdinal) (i : a ∈ M) (p : Appears M S a) : Appears V T a := by
  obtain ⟨y,h,q⟩ := p
  obtain ⟨b,j,r⟩ := label_exists v ht (l h)
  have f := label_sub m v l h (o _ h) i j q r
  rcases (label_ord m h (o _ h) i q).eq_or_mem_of_subset (label_ord v (l h) (o _ h) j r) f with e|e
  · exact ⟨_,l h,e.symm ▸ r⟩
  obtain ⟨_,s,_,t⟩ := r.prev (l h) j e
  exact ⟨_,s,t⟩

theorem appears_image (m : ModelsZF M) (j : Image M) (hx : X ∈ M) (t : X.IsTransitive)
    (v : ModelsZF V) (h : imageSupport j.map X ∈ V) (i : a ∈ V) :
    Appears V (imageSupport j.map X) a ↔ a ∈ X := by
  constructor
  · rintro ⟨_,w,l⟩
    obtain ⟨u,rfl⟩ := mem_range.mp w
    obtain ⟨b,q⟩ := inverse_label j m hx t v h u.property
    exact Label.unique v w b i q l ▸ u.property
  intro w
  exact ⟨_,mem_range.mpr ⟨⟨_,w⟩,rfl⟩,(inverse_label j m hx t v h w).2⟩

end
end UniversalDet.Foundations.OrderTest
