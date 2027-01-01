import Foundations.SeedOrderReindex
import Foundations.ConcreteOrdinals

/-! The canonical function theorem at the concrete stationary tower.
Normalize the support first and then allow arbitrary further pullbacks. -/
namespace UniversalDet.Foundations.SeedOrder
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
open OrderTest

theorem ConstantOn.rep (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (h : ConstantOn M κ X F A a) : Represents (Tower.build m cnt unb sk) A F a := by
  intro i
  let w : Founded M κ i.val := ⟨⟨m,sk,i.property⟩,precipitous m cnt unb sk _ i.property⟩
  exact (h w).2

theorem subdomain (w : Founded M κ g) (hi : I ∈ rankIn M κ) (h : A ∈ M) (k : A ⊆ I) :
    imageSupport w.map A ∈ w.map (CountableIn M I) := by
  have i := w.domain (Cross.subset_in hi h k)
  rw [space_map w h] at i
  rw [space_map w (low hi)]
  exact count_mono i (Persist.map_subset w.model.1 w.image h (low hi) k)

theorem normalize (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (x : X ∈ M) (o : X.IsOrdinal) (s : Support M κ U Γ S) (f : Graph M κ U Γ X S F)
    (c : ConstantOn M κ X F S X)
    (u : ∀ A ∈ M, A ⊆ S → ∃ η : Ord, ConstantOn M κ X F A η.toZFSet) :
    ∃ p : Supported M κ,
      (∃ η < κ, ∃ e ∈ M, Onto η.toZFSet p.f.support e) ∧
      Represents (Tower.build m cnt unb sk) p.f.support p.f.graph X ∧
      Cross.Hereditary (Tower.build m cnt unb sk) p := by
  obtain ⟨I,hi,E,he,d⟩ := s.small
  have i := low hi
  have h := s.member
  have n : I.Nonempty := by
    obtain ⟨_,t,_⟩ := d.2 _ s.stable.1
    exact ⟨_,t⟩
  have y := m.1.adjoin x x
  have j : X ∈ insert X X := mem_insert _ _
  have t : (insert X X : Z).IsOrdinal := by
    have e := isOrdinal_toZFSet (X.rank + 1)
    rwa [Ordinal.toZFSet_add_one,o.toZFSet_rank_eq] at e
  let D := recode M I S X E F X
  have hd : D ∈ M := reindex_in m.1 (countable_in m.1 i) h (countable_in m.1 h) y he f.member j
  let p : Supported M κ := ⟨_,y,t,⟨_,j⟩,⟨I,D,i,(rankIn_iff.mp hi).2,reindex_fn _ _ f.func j⟩,hd⟩
  have val (A) (ha : A ∈ M) (k : A ⊆ I) (z)
      (v : ConstantOn M κ X F (values A S E) z) : ConstantOn M κ X D A z := by
    have a := values_mem m.1 ha h he
    have b : values A S E ⊆ S := sep_subset
    intro g w
    exact recode_constant i h x he f.member j d.1 k
      (fun w => subdomain w hi ha k) (fun w => domain w s a b) v w
  refine ⟨p,Sealing.small_onto m sk hi n,?_,?_⟩
  · have e : values I S E = S := subset_antisymm sep_subset
      (fun _ r => mem_sep.mpr ⟨r,d.2 _ r⟩)
    have v : ConstantOn M κ X D I X := val I i (fun _ r => r) X (by rw [e]; exact c)
    exact ConstantOn.rep m cnt unb sk v
  intro B hb l G hg q a r
  let A := values B I G
  have ha := values_mem m.1 hb i hg
  have k : A ⊆ I := sep_subset
  obtain ⟨η,v⟩ := u _ (values_mem m.1 ha h he) (show values A S E ⊆ S from sep_subset)
  refine ⟨η,?_⟩
  have z : ConstantOn M κ X (recode M B I X G D a) B η.toZFSet := by
    intro g w
    exact recode_constant hb i x hg hd r q (fun _ t => t : B ⊆ B)
      (fun w => w.domain (rankIn_iff.mpr ⟨hb,l⟩)) (fun w => subdomain w hi ha k)
      (val _ ha k _ v) w
  exact ConstantOn.rep m cnt unb sk z

theorem all (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ) :
    Cross.AllHereditary (Tower.build m cnt unb sk) := by
  intro ξ x
  obtain ⟨U,t,h,Γ,J,L,ρ⟩ := Blend.above m sk unb x
  obtain ⟨g,i,_⟩ := (Tower.base m.1 sk.2.1.1).through cnt (Tower.top m.1 sk).1
  let w : Founded M κ g := ⟨⟨m,sk,i⟩,precipitous m cnt unb sk _ i⟩
  have o := isOrdinal_toZFSet ξ
  obtain ⟨S,F,s,f,c,u⟩ := canonical_graph cnt unb ρ x o (fun _ r => t _ h r) w
  exact normalize m cnt unb sk x o s f c u

end
end UniversalDet.Foundations.SeedOrder
