import Foundations.TowerBoundList

/-! Each demand has a witness in the generic on the bounded support.
The witness remains captured on a generic restriction at that support. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def hits (M A X D : Z) := filterPairs (prod A X) fun a q => q ∈ D ∧ Captures M a q

theorem hits_mem (m : ModelsZF M) (ha : A ∈ M) (hx : X ∈ M) (hd : D ∈ M) :
    hits M A X D ∈ M := by
  apply table_mem m (m.product ha hx) ![D] (by intro i; fin_cases i; exact hd) _
    (fun W v => v none ∈ v (some (some (some 0))) ∧ Captures W (v (some none)) (v none))
  · unfold Captures Restricts
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Run.choose_hit (u : Run M κ g) (h : pair X A ∈ g) (t : X.IsTransitive)
    (hd : D ∈ M) (sub : D ⊆ space M κ)
    (k : ∀ a ∈ A, ∃ q ∈ D, Captures M a q) :
    ∃ q ∈ D, q ∈ g ∧ q ∈ X ∧ ∃ B, pair X B ∈ g ∧ B ⊆ A ∧ ∀ a ∈ B, Captures M a q := by
  obtain ⟨hx,p⟩ := u.parts h
  have m := u.model.1
  obtain ⟨q,hq,v⟩ := u.normal h (hits_mem m p.member (low hx) hd) (by
    intro a ha
    obtain ⟨q,r,e⟩ := k _ ha
    have i := (countable_parts (p.domain ha)).2 e.1
    exact ⟨_,e.1,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ha,i⟩,r,e⟩⟩)
  let B := fiber A (hits M A X D) q
  have z (a) (ha : a ∈ B) := (pair_filterPairs.mp (mem_sep.mp ha).2).2
  obtain ⟨a,ha⟩ := (u.parts v).2.exists u.model (low hx)
  have d := (z _ ha).1
  refine ⟨_,d,?_,hq,_,v,sep_subset,fun _ w => (z _ w).2⟩
  obtain ⟨Y,hy,C,rfl,e⟩ := unpack m (sub d)
  apply u.pushes v hy (t _ (fst_in t hq)) e.member e.domain
  exact fun _ r => ((captures_iff m (sub d)).mp (z _ r).2).2

theorem Run.presaturated (u : Run M κ g) (unb : UnboundedSupercompacts M)
    (hl : L ∈ CountableIn M I) (nl : L.Nonempty)
    (d : ∀ D ∈ L, D ⊆ space M κ ∧ DenseSet M κ D) :
    ∃ X ∈ rankIn M κ, X.IsTransitive ∧ ∀ D ∈ L, ∃ q ∈ D, q ∈ g ∧ q ∈ X := by
  obtain ⟨X,A,h,t,e⟩ := u.bounds unb hl nl d
  refine ⟨_,(u.parts h).1,t,?_⟩
  intro D hd
  obtain ⟨q,hq,r,b,_⟩ := u.choose_hit h t (u.model.1.trans _ (countable_parts hl).1 hd)
    (d _ hd).1 (fun _ w => e _ w _ hd)
  exact ⟨_,hq,r,b⟩

end
end UniversalDet.Foundations.Tower
