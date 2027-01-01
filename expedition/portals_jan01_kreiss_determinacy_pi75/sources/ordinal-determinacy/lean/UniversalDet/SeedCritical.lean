import UniversalDet.ColumnProject

/-! The critical point of a set-model elementary embedding is a
regular cardinal in its source, including after a lift. -/
namespace UniversalDet.Seed
open ZFSet Iteration Columns
noncomputable section
variable {M N A f p : Z} {δ θ α γ : Ord} {j : Z → Z}

structure Critical (M N : Z) (j : Z → Z) (δ : Ord) : Prop where
  source : ModelsZF M
  target : ModelsZF N
  elem : Elementary (fun _ => False) M N j
  high : δ.toZFSet ∈ M
  fixed : ∀ a < δ, j a.toZFSet = a.toZFSet
  moved : δ.toZFSet ∈ j δ.toZFSet

namespace Critical
variable (c : Critical M N j δ)
include c

theorem pointwise (ha : A ∈ M) (s : SmallDomain M δ (A : Set Z)) :
    ∀ y ∈ j A, ∃ x ∈ A, y = j x := by
  obtain ⟨a,lt,F,hF,u,k⟩ := s
  have hi := c.source.trans _ c.high (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have e : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ x ∈ v 0, ∃ i ∈ v 1, pair i x ∈ v 2) := by firstOrder
  have h : ∀ y ∈ j A, ∃ i ∈ j a.toZFSet, pair i y ∈ j F :=
    (e.transfer c.elem c.source.trans c.target.trans ![A,a.toZFSet,F] (by
      intro i; fin_cases i; exact ha; exact hi; exact hF)).mp k
  rw [c.fixed _ lt] at h
  intro y hy
  obtain ⟨i,hi',e⟩ := h y hy
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi'
  have fix := c.fixed _ (hb.trans lt)
  have phi : Expressible (fun _ (v : Fin 3 → Z) => ∃ x ∈ v 0, pair (v 1) x ∈ v 2) := by firstOrder
  have t : ∃ x ∈ A, pair b.toZFSet x ∈ F :=
    (phi.transfer c.elem c.source.trans c.target.trans ![A,b.toZFSet,F]
      (by intro i; fin_cases i; exact ha; exact c.source.trans _ hi hi'; exact hF)).mpr
        ⟨y,hy,by change pair (j b.toZFSet) y ∈ j F; rwa [fix]⟩
  obtain ⟨x,hx,p⟩ := t
  have q := c.elem.entry c.source.trans c.target.trans hF p
  rw [fix] at q
  exact ⟨x,hx,c.elem.unique c.source.trans c.target.trans hF u e q⟩

theorem cardinal : CardinalIn M δ := by
  refine ⟨c.high,?_⟩
  rintro α lt ⟨f,hf,func,k⟩
  obtain ⟨x,hx,eq⟩ := c.pointwise c.high ⟨α,lt,f,hf,isFunc_unique func,k⟩ _ c.moved
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact ha.ne (Ordinal.toZFSet_injective (eq.trans (c.fixed _ ha))).symm

theorem regular : RegularBound M δ := by
  intro α lt F hf func
  have hi := c.source.trans _ c.high (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have e : Expressible (fun _ (v : Fin 3 → Z) =>
      ∃ b ∈ v 1, ∀ i ∈ v 0, ∀ t ∈ v 1, pair i t ∈ v 2 → ∀ z ∈ t, z ∈ b) := by firstOrder
  have h : ∃ b ∈ δ.toZFSet, ∀ i ∈ α.toZFSet, ∀ t ∈ δ.toZFSet, pair i t ∈ F → ∀ z ∈ t, z ∈ b := by
    apply (e.transfer c.elem c.source.trans c.target.trans ![α.toZFSet,δ.toZFSet,F]
      (by intro i; fin_cases i; exact hi; exact c.high; exact hf)).mpr
    refine ⟨_,c.moved,?_⟩
    change ∀ i ∈ j α.toZFSet, ∀ t ∈ j δ.toZFSet, pair i t ∈ j F → ∀ z ∈ t, z ∈ δ.toZFSet
    rw [c.fixed _ lt]
    intro i hii t _ ht
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hii
    obtain ⟨y,hy,_⟩ := func.2 _ hii
    have yδ := (pair_mem_prod.mp (func.1 hy)).2
    obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp yδ
    have k := c.elem.entry c.source.trans c.target.trans hf hy
    rw [c.fixed _ (ha.trans lt),c.fixed _ hb] at k
    rw [c.elem.unique c.source.trans c.target.trans hf (isFunc_unique func) ht k]
    exact fun _ h => (isOrdinal_toZFSet δ).mem_trans h yδ
  obtain ⟨b,hb,k⟩ := h
  obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  exact ⟨β,hβ,fun i hi t e _ h => k i hi t (pair_mem_prod.mp (func.1 e)).2 e _ h⟩

theorem low (common : ∀ x ∈ N, x.rank < δ → x ∈ M) {x : Z} (hx : x ∈ M)
    (lt : x.rank < δ) : j x = x := by
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    have eq := Ordinal.toZFSet_injective
      ((map_rank c.elem c.source c.target hx).symm.trans (c.fixed _ lt))
    ext z
    constructor
    · intro hz
      have l := (rank_lt_of_mem hz).trans_eq eq
      have hm := common z (c.target.trans _ (c.elem.maps hx) hz) (l.trans lt)
      exact (c.elem.mem hm hx).mpr (by rwa [ih z l hm (l.trans lt)])
    · intro hz
      have l := rank_lt_of_mem hz
      have hm := c.source.trans _ hx hz
      have e := (c.elem.mem hm hx).mp hz
      rwa [ih z l hm (l.trans lt)] at e

theorem condition (common : ∀ x ∈ N, x.rank < δ → x ∈ M)
    (lim : Order.IsSuccLimit δ) (r : Ground M γ δ) (lt : γ < δ)
    (hp : p ∈ order M γ δ) : j p = p := by
  have h := r.mem.mp hp
  have fixed : ∀ x ∈ p, j x = x := by
    intro x hx
    apply c.low common (c.source.trans _ h.1 hx)
    obtain ⟨t,ht,z,hz,rfl⟩ := mem_prod.mp (h.sub hx)
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp ht
    exact pair_below lim (pair_below lim ((rank_lt_of_mem ha).trans_eq
      (Ordinal.rank_toZFSet γ) |>.trans lt) ((rank_lt_of_mem hb).trans_eq
      (Ordinal.rank_toZFSet δ))) (rankIn_iff.mp hz).2
  obtain ⟨a,ha,F,hF,k⟩ := h.small r
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := c.pointwise h.1 ⟨a,ha.trans lt,F,hF,k⟩ _ hy
    rwa [fixed x hx]
  · intro hy
    have t := (c.elem.mem (c.source.trans _ h.1 hy) h.1).mp hy
    rwa [fixed y hy] at t

end Critical
end
end UniversalDet.Seed
