import MLPlan

/-! Conditions can be matched at any chosen prefix. Comparisons transfer
    when the stronger condition carries the required prefix information. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D H A B p q r s t g : Z} {a i k j : Ord} {L : Z → Z}

structure Link (D A : Z) (a k : Ord) (L : Z → Z) : Prop where
  run : Run D
  high : k.toZFSet ∈ D
  lt : a < k
  known : L k.toZFSet ∈ D
  orig : Flip D (P D a) (R D a) A
  down : OpenRight (R D a) A
  lower : Earlier D a k L
  tables : ∀ i, a ≤ i → i ≤ k → AtLevel D A a L i
  suffice : ∀ p ∈ P D k, ∃ q ∈ P D k, Matches D a k L p q

namespace Link
variable (c : Link D A a k L)
include c

theorem built : Built D k := c.run.built c.high
theorem small : Built D a := c.run.older c.high _ c.lt
theorem base : Base D (P D k) (R D k) := c.built.success.ctx.base
theorem pre : Base D (P D a) (R D a) := c.small.success.ctx.base
theorem law : Identifies D (S D) k (P D k) (R D k) := c.built.law
theorem low : Identifies D (S D) a (P D a) (R D a) := c.small.law
theorem proj : Projection (P D k) (R D k) (P D a) (R D a) :=
  (c.run.legal.nested c.lt c.high).proj
theorem toPre (hp : p ∈ P D k) : part a p ∈ P D a :=
  (c.run.legal.nested c.lt c.high).take _ hp

theorem restricted (h : Here D k g) : Here D a (g ∩ P D a) := c.proj.restrict_generic c.base h

theorem pr (h : Here D k g) (hp : p ∈ g) : part a p ∈ g ∩ P D a := by
  have t := h.cond _ hp
  have a' := c.toPre t
  have b := c.proj.sub a'
  exact mem_inter.mpr ⟨h.upward _ hp _ b
    ((c.law.rel _ _).mpr ⟨t,b,(through_cut c.lt.le).mpr Stages.reflexive⟩),a'⟩

theorem restrict_le (h : relates (R D k) p q) : relates (R D a) (part a p) (part a q) := by
  obtain ⟨l,r,s⟩ := (c.law.rel _ _).mp h
  exact (c.low.rel _ _).mpr ⟨c.toPre l,c.toPre r,prior_take s c.lt.le⟩

theorem reverse (m : Matches D a k L p q) : Matches D a k L q p := by
  intro i ai ik g h
  have f := c.lower i ai ik
  have z := m i ai ik _ (f.generic _ h)
  unfold moveAt at z
  rw [f.twice g h] at z
  exact z.symm

theorem has (p : Z) (hp : p ∈ P D k) (r : Z) (hr : r ∈ P D a) :
    ∃ q ∈ P D k, Matches D a k L p q ∧ part a q = r := by
  obtain ⟨t,ht,m⟩ := c.suffice p hp
  have b := (c.low.carrier _).mp hr
  have d := (c.law.carrier _).mp ht
  refine ⟨_,(c.law.carrier _).mpr (d.join (c.run.prior c.high).toBackground c.lt.le b),
    ?_,join_take b.tidy⟩
  intro i ai ik g h
  rw [rowAt,join_high b.tidy ai]
  exact m i ai ik g h

theorem first (hp : p ∈ P D a) (hq : q ∈ P D a) : Matches D a k L p q := by
  intro i ai _ g _
  rw [rowAt,rowAt,((c.low.carrier _).mp hp).tidy.missing ai,
    ((c.low.carrier _).mp hq).tidy.missing ai,active_empty,active_empty]

theorem cut_match (hp : p ∈ P D k) (hq : q ∈ P D k)
    (m : Matches D a k L p q) (r : pair (part a p) (part a q) ∈ A)
    (ai : a ≤ i) (ik : i < k) : pair (part i p) (part i q) ∈ L i.toZFSet := by
  have x := c.run.prior c.high
  refine (c.tables i ai ik.le _ _).mpr
    ⟨x.projects ((c.law.carrier _).mp hp) ik,x.projects ((c.law.carrier _).mp hq) ik,?_,?_⟩
  · unfold part
    rwa [twice ai,twice ai]
  intro b ab bi g e
  unfold rowAt part
  rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr bi),
    line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr bi)]
  exact m _ ab (bi.trans ik) g e

theorem compare (hq : q ∈ P D k) (ht : t ∈ P D k) (m : Matches D a k L p q)
    (n : Matches D a k L s t) (r : pair (part a p) (part a q) ∈ A)
    (le : relates (R D k) p s) (low : relates (R D a) (part a q) (part a t)) :
    relates (R D k) q t := by
  obtain ⟨hp,_,k'⟩ := (c.law.rel _ _).mp le
  refine (c.law.rel _ _).mpr ⟨hq,ht,?_⟩
  intro i ik g hg v
  rcases lt_or_ge i a with ia|ai
  · have h := ((c.low.rel _ _).mp low).2.2 i ia g hg
    unfold part at h
    rwa [twice ia.le,line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr ia),
      line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr ia),imp_iff_right v] at h
  have l := c.cut_match hp hq m r ai ik
  have f := c.lower i ai ik
  have z := k' i ik _ (f.generic _ hg)
    (mem_sep.mpr ⟨(pair_mem_prod.mp (f.bound l)).1,_,v,l⟩)
  change Row.active (rowAt i t) g ⊆ Row.active (rowAt i q) g
  rw [n i ai ik _ hg,m i ai ik _ hg]
  exact z

#print axioms compare
end Link
end
end UniversalDet.MitchellChoice.Relabel
