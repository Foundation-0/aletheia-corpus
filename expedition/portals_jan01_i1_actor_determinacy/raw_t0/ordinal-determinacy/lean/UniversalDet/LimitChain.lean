import UniversalDet.LimitGood

/-!
# The chain condition by reflecting a compatible condition

A projection suffices: each p at the longer stage has a reduct r at the
shorter stage such that any condition compatible with r there remains
compatible with p at the longer stage. For prefix orders this is just
restriction and concatenation. The proof uses no Mahlo hypothesis.
-/
namespace UniversalDet.Limit.OrderTest
noncomputable section
open ZFSet
variable {P R Q S K F : Z} {D : Ord → Z} {U : Z → Prop}
    {q : Z → Z} {κ η ζ : Ord}

def Common (P R x y : Z) := ∃ u ∈ P, pair u x ∈ R ∧ pair u y ∈ R

def Projects (P R Q S : Z) : Prop :=
  ∀ p ∈ Q, ∃ r ∈ P, ∀ u ∈ P, Common P R u r → Common Q S u p

def Anti (P R I F : Z) : Prop :=
  (∀ i ∈ I, ∃ p ∈ P, pair i p ∈ F) ∧
  ∀ i ∈ I, ∀ p ∈ P, pair i p ∈ F →
    ∀ j ∈ I, ∀ u ∈ P, pair j u ∈ F → Common P R p u → i = j

def Chain (κ : Ord) (P R : Z) : Prop :=
  ∀ f : Ord → Z, (∀ i < κ, f i ∈ P) →
    ∃ i < κ, ∃ j < κ, i ≠ j ∧ Common P R (f i) (f j)

theorem code_anti (a b i f : Fin 4) :
    Expressible (fun _ v => Anti (v a) (v b) (v i) (v f)) := by
  unfold Anti Common
  firstOrder

theorem transfer_anti (e : Tagged K D U κ η ζ q)
    (hp : P ∈ rankIn K η) (hr : R ∈ rankIn K η) (hf : F ∈ rankIn K η)
    (h : Anti P R κ.toZFSet F) : Anti (q P) (q R) (q κ.toZFSet) (q F) := by
  let v := ![P,R,κ.toZFSet,F]
  have hv : InModel (rankIn K η) v := by
    intro i
    fin_cases i
    · exact hp
    · exact hr
    · exact e.ordinal e.src
    · exact hf
  exact ((code_anti 0 1 2 3).transfer e.elem e.source e.target v hv).mp h

def Hit (P R I F r : Z) : Prop :=
  ∃ i ∈ I, ∃ p ∈ P, pair i p ∈ F ∧ Common P R p r

theorem reflect_hit (e : Tagged K D U κ η ζ q)
    (hp : P ∈ rankIn K η) (hr : R ∈ rankIn K η) (hf : F ∈ rankIn K η)
    {r : Z} (h : r ∈ P) (fix : q r = r)
    (hit : Hit (q P) (q R) (q κ.toZFSet) (q F) r) : Hit P R κ.toZFSet F r := by
  have t : Expressible (fun _ (v : Fin 5 → Z) =>
      Hit (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    unfold Hit Common
    firstOrder
  let v := ![P,R,κ.toZFSet,F,r]
  have hv : InModel (rankIn K η) v := by
    intro i
    fin_cases i
    · exact hp
    · exact hr
    · exact e.ordinal e.src
    · exact hf
    · exact e.source _ hp h
  rw [← fix] at hit
  exact (t.transfer e.elem e.source e.target v hv).mpr hit

theorem impossible (e : Tagged K D U κ η ζ q)
    (hp : P ∈ rankIn K η) (hr : R ∈ rankIn K η) (hf : F ∈ rankIn K η)
    (fix : ∀ p ∈ P, q p = p) (refl : ∀ p ∈ P, pair p p ∈ R)
    (proj : Projects P R (q P) (q R)) : ¬ Anti P R κ.toZFSet F := by
  intro h
  have h' := transfer_anti e hp hr hf h
  have ord := Iteration.maps_ordinal e.elem e.source e.target (e.ordinal e.src) (isOrdinal_toZFSet _)
  have move := ord.isTransitive _ e.jump.2 (Ordinal.toZFSet_mem_toZFSet_iff.mpr e.src)
  obtain ⟨p,hp',hκ⟩ := h'.1 _ move
  obtain ⟨r,hr',common⟩ := proj p hp'
  have compat : Common (q P) (q R) p r := by
    obtain ⟨s,hs,a,b⟩ := common r hr' ⟨r,hr',refl _ hr',refl _ hr'⟩
    exact ⟨s,hs,b,a⟩
  obtain ⟨i,hi,u,hu,hentry,hur⟩ :=
    reflect_hit e hp hr hf hr' (fix r hr') ⟨_,move,p,hp',hκ,compat⟩
  obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  have hj' := (e.elem.mem (e.ordinal (hj.trans e.src)) (e.ordinal e.src)).mp
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
  have hu' := (e.elem.mem (e.source _ hp hu) hp).mp hu
  have ent := e.elem.entry e.source e.target hf hentry
  rw [e.jump.1 _ hj,fix _ hu] at ent
  rw [fix _ hu] at hu'
  rw [e.jump.1 _ hj] at hj'
  exact hj.ne (Ordinal.toZFSet_injective
    (h'.2 _ hj' _ hu' ent _ move _ hp' hκ (common _ hu hur)))

theorem chain {Ω : Cardinal.{0}} (e : Tagged (vonNeumann Ω.ord) D U κ η ζ q)
    (hη : η < Ω.ord) (hp : P ∈ rankIn (vonNeumann Ω.ord) η)
    (hr : R ∈ rankIn (vonNeumann Ω.ord) η)
    (low : ∀ p ∈ P, p.rank < κ) (refl : ∀ p ∈ P, pair p p ∈ R)
    (proj : Projects P R (q P) (q R)) : Chain κ P R := by
  intro f h
  by_contra no
  let F := table κ f
  have sub : F ⊆ prod κ.toZFSet P := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp hz
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,
      by rw [Ordinal.rank_toZFSet]; exact h i hi⟩
  have lt := (rank_mono sub).trans_lt (Iteration.rank_prod_lt e.lim
    ((Ordinal.rank_toZFSet _).trans_lt e.src) (rankIn_iff.mp hp).2)
  have hf : F ∈ rankIn (vonNeumann Ω.ord) η :=
    rankIn_iff.mpr ⟨mem_vonNeumann.mpr (lt.trans hη),lt⟩
  apply impossible e hp hr hf
    (fun p h' => e.fixed (e.model.trans _ (rankIn_iff.mp hp).1 h') (low p h')) refl proj
  constructor
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨_,h i hi,(table_iff hi).mpr rfl⟩
  · intro x hx p _ he y hy u _ he' comp
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨j,hj,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    obtain rfl := (table_iff hi).mp he
    obtain rfl := (table_iff hj).mp he'
    exact congrArg _ (Classical.byContradiction (fun ne => no ⟨i,hi,j,hj,ne,comp⟩))

end
end UniversalDet.Limit.OrderTest
