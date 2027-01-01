import V3Transfer.Restrict
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

theorem over (s : M ⊆ V) (t : Lists M X Y) : Lists V X Y := by
  obtain ⟨F,f,u,h⟩ := t
  exact ⟨_,s f,u,h⟩

theorem of_short (m : ModelsZF M) (a : X ∈ M) (b : Y ∈ M) (t : Short M κ X)
    (h : Lists M X Y) : Short M κ Y := by
  obtain ⟨F,f,u,c⟩ := h
  exact Gap.short_of_partial m t a b f (fun _ _ _ _ _ _ p q => u p q) c

theorem longer (t : Short M κ X) (k : κ ≤ δ) : Short M δ X := by
  obtain ⟨α,h,s⟩ := t
  exact ⟨_,h.trans_le k,s⟩

theorem no_short (h : CardinalIn M κ) (t : Short M κ Λ) : False := by
  obtain ⟨α,a,F,f,g,c⟩ := t
  exact h.2 α a ⟨F,f,g,c⟩

theorem short_back (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (k : Λ ∈ M) (h : Ω₀ < κ) (a : X ∈ M) (t : Short (extension M G) κ X) :
    Short M κ X := by
  obtain ⟨Y,_,p,q,y⟩ := Gap.cover o g k h l _ a _ (o.ground g a) (fun _ z => z) t
  have eq : X = Y := by ext x; exact ⟨fun i => p i,fun i => q i⟩
  exact eq.symm ▸ y

theorem big_down (s : M ⊆ V) (k : Λ ∈ M) (h : Omega.Big V κ) : Omega.Big M κ := by
  refine ⟨⟨k,?_⟩,h.uncountable,fun _ i _ x => h.reg _ i _ (s x)⟩
  rintro β j ⟨F,f,d⟩
  exact h.card.2 β j ⟨F,s f,d⟩

theorem power_down (m : ModelsZFC M) (v : ModelsZF V) (s : M ⊆ V) (k : Λ ∈ M)
    (h : Omega.Big V κ) (b : PowerBound V κ) : PowerBound M κ := by
  intro α i
  have a := (big_down s k h).low m.1 i
  have r := m.1.power _ a
  have n : (powers M α.toZFSet).Nonempty := ⟨_,empty_space m.1 _⟩
  obtain ⟨δ,d⟩ := size_exists m r n
  have y : Short V κ (powers M α.toZFSet) := (b _ i).sub v (v.power _ (s a)) (s r) n
    (fun _ q => upwards s q)
  obtain ⟨F,f,⟨j,c⟩,q⟩ := d.bijection m r n
  by_cases p : δ < κ
  · exact ⟨_,p,F,f,j,c⟩
  exact (no_short h.card (of_short v (s r) (s k) y
    (over s ((reverse_list m.1 d.mem r f j q).adjust (fun _ x => x) (sub (le_of_not_gt p)))))).elim

theorem big_up (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) : Omega.Big (extension M G) κ := by
  have m := o.model
  have v := o.zf g
  have s := o.ground g
  have h := b.card.1
  refine ⟨⟨s h,?_⟩,b.uncountable,?_⟩
  · rintro β j ⟨F,f,q,r⟩
    exact no_short b.card (short_back o g l h b.uncountable h ⟨_,j,F,f,q,r⟩)
  intro α i F f q
  let Y := (Λ).sep (fun z => ∃ j ∈ α.toZFSet, pair j z ∈ F)
  have a := s (b.low m i)
  have y : Y ∈ extension M G := Rel.sep v (s h) (by zf)
  have t : Short (extension M G) κ Y := of_short v a y (small_ordinal v (s h) i)
    ⟨_,f,isFunc_unique q,fun _ d => (mem_sep.mp d).2⟩
  obtain ⟨Z₁,d,w,u,e⟩ := Gap.cover o g h b.uncountable l _ h _ y (fun _ x => (mem_sep.mp x).1) t
  obtain ⟨β,j,x⟩ := Low.small_bound m b d u (Low.shorten e)
  exact ⟨β,j,fun _ p _ z => (isOrdinal_toZFSet β).1 _
    (x (w (mem_sep.mpr ⟨(pair_mem_prod.mp (q.1 z)).2,_,p,z⟩)))⟩

theorem same_size (m : ModelsZFC M) (v : ModelsZF V) (s : M ⊆ V)
    (x : X ∈ M) (n : X.Nonempty) (y : Y ∈ V) (d : Size M X δ)
    (keep : Short V δ X → Short M δ X)
    (p : Lists V X Y) (q : Lists V Y X) : Size V Y δ := by
  refine ⟨s d.mem,(over s d.cover).chain p v (s d.mem) (s x) y,?_⟩
  intro α i h
  have a := s (low m.1 d.mem i)
  have t := keep (of_short v a (s x) (small_ordinal v (s d.mem) i) (h.chain q v a y (s x)))
  obtain ⟨F,f,⟨j,_⟩,g⟩ := d.bijection m x n
  exact no_short (d.cardinal m.1 x) (of_short m.1 x d.mem t (reverse_list m.1 d.mem x f j g))

end
end V3Transfer
