import UniversalDet.ComparisonHull
import UniversalDet.MeasureTrace
import UniversalDet.SearchCofinal
import UniversalDet.WeakProgram

/-! Tarski–Vaught with all evaluations in the large structure.
The substructure is generally not transitive. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

structure Hull (H Y : Z) : Prop where
  trans : Y.IsTransitive
  sub : H ⊆ Y
  tv : Comparison.Hull.Witnesses H Y (fun _ => False)

namespace Hull
variable {n : ℕ}

theorem elementary (h : Hull H Y) : Elementary (fun _ => False) H Y id :=
  Comparison.Hull.tv_elementary h.sub h.tv

theorem reflect (h : Hull H Y)
    {P : Z → (Option (Fin n) → Z) → Prop} (p : Expressible P)
    (v : Fin n → Z) (hv : InModel H v)
    (e : ∃ x ∈ Y, P Y (bindVar x v)) : ∃ x ∈ H, P Y (bindVar x v) := by
  obtain ⟨φ,ok⟩ := p
  have vv : InModel Y v := fun j => h.sub (hv j)
  have spec (x : Z) (hx : x ∈ Y) := ok Y h.trans (fun _ => False) _ (vv.cons hx)
  obtain ⟨x,hx,k⟩ := e
  obtain ⟨y,hy,q⟩ := h.tv n φ v hv ⟨x,hx,(spec x hx).mpr k⟩
  exact ⟨y,hy,(spec y (h.sub hy)).mp q⟩

theorem unique (h : Hull H Y)
    {P : Z → (Option (Fin n) → Z) → Prop} (p : Expressible P)
    (v : Fin n → Z) (hv : InModel H v) (ha : a ∈ Y)
    (ok : ∀ x ∈ Y, P Y (bindVar x v) ↔ x = a) : a ∈ H := by
  obtain ⟨x,hx,k⟩ := h.reflect p v hv ⟨_,ha,(ok _ ha).mpr rfl⟩
  exact (ok _ (h.sub hx)).mp k ▸ hx

theorem entry (h : Hull H Y) (hg : F ∈ H) (ha : a ∈ H)
    (un : UniqueValues F) (hb : pair a b ∈ F) : b ∈ H := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact h.unique p ![a,F] (by intro j; fin_cases j; exact ha; exact hg)
    (snd_in h.trans (h.trans _ (h.sub hg) hb)) (fun _ _ =>
      ⟨fun k => un k hb,fun e => e.symm ▸ hb⟩)

theorem inter (h : Hull H Y) (ha : A ∈ H) (hb : B ∈ H) (hm : A ∩ B ∈ Y) :
    A ∩ B ∈ H := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      (∀ x ∈ v none, x ∈ v (some 0) ∧ x ∈ v (some 1)) ∧
      ∀ x ∈ v (some 0), x ∈ v (some 1) → x ∈ v none) := by firstOrder
  apply h.unique p ![A,B] (by intro j; fin_cases j; exact ha; exact hb) hm
  change ∀ x ∈ Y, ((∀ y ∈ x, y ∈ A ∧ y ∈ B) ∧
    ∀ y ∈ A, y ∈ B → y ∈ x) ↔ x = A ∩ B
  intro x _
  constructor
  · rintro ⟨l,r⟩
    ext y
    rw [mem_inter]
    exact ⟨l y,fun q => r y q.1 q.2⟩
  · rintro rfl
    exact ⟨fun _ e => mem_inter.mp e,fun _ u v => mem_inter.mpr ⟨u,v⟩⟩

theorem diff (h : Hull H Y) (ha : A ∈ H) (hb : B ∈ H) (hm : A \ B ∈ Y) :
    A \ B ∈ H := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      (∀ x ∈ v none, x ∈ v (some 0) ∧ x ∉ v (some 1)) ∧
      ∀ x ∈ v (some 0), x ∉ v (some 1) → x ∈ v none) := by firstOrder
  apply h.unique p ![A,B] (by intro j; fin_cases j; exact ha; exact hb) hm
  change ∀ x ∈ Y, ((∀ y ∈ x, y ∈ A ∧ y ∉ B) ∧
    ∀ y ∈ A, y ∉ B → y ∈ x) ↔ x = A \ B
  intro x _
  constructor
  · rintro ⟨l,r⟩
    ext y
    rw [mem_sdiff]
    exact ⟨l y,fun q => r y q.1 q.2⟩
  · rintro rfl
    exact ⟨fun _ e => mem_sdiff.mp e,fun _ u v => mem_sdiff.mpr ⟨u,v⟩⟩

theorem distinguish (h : Hull H Y) (hu : U ∈ H) (hv : V ∈ H) (ne : U ≠ V) :
    ∃ A ∈ H, ¬ (A ∈ U ↔ A ∈ V) := by
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ¬ (v none ∈ v (some 0) ↔ v none ∈ v (some 1))) := by firstOrder
  refine h.reflect p ![U,V] (by intro j; fin_cases j; exact hu; exact hv) ?_
  change ∃ A ∈ Y, ¬ (A ∈ U ↔ A ∈ V)
  by_contra! bad
  apply ne
  ext A
  exact ⟨fun e => (bad A (h.trans _ (h.sub hu) e)).mp e,
    fun e => (bad A (h.trans _ (h.sub hv) e)).mpr e⟩

end Hull

def powers (D A : Z) := A.powerset ∩ D

theorem mem_powers : B ∈ powers D A ↔ B ∈ D ∧ B ⊆ A := by
  rw [powers,mem_inter,mem_powerset,and_comm]

structure IsMeasure (D I U : Z) : Prop extends Ultra D I (powers D I) U where
  internal : U ∈ D

def MeasuresOn (D I L : Z) := ∀ U : Z, U ∈ L ↔ IsMeasure D I U

def Realizes (I H U a : Z) :=
  a ∈ I ∧ ∀ A ∈ H, A ⊆ I → (a ∈ A ↔ A ∈ U)

theorem IsMeasure.nonempty (u : IsMeasure D I U) (ha : A ∈ U) : A.Nonempty := by
  by_contra k
  have eq : A = ∅ := by
    ext z
    exact ⟨fun e => (k ⟨_,e⟩).elim,fun e => (notMem_empty _ e).elim⟩
  exact u.proper (eq ▸ ha)

theorem IsMeasure.parts (u : IsMeasure D I U) (ha : A ∈ U) : A ∈ D ∧ A ⊆ I :=
  mem_powers.mp (u.onAlgebra ha)

theorem IsMeasure.excludes (u : IsMeasure D I U) (ha : A ∈ U) : I \ A ∉ U := by
  intro h
  obtain ⟨x,hx⟩ := u.nonempty (u.inter _ ha _ h)
  exact (mem_sdiff.mp (mem_inter.mp hx).2).2 (mem_inter.mp hx).1

theorem IsMeasure.domain (u : IsMeasure D I U) : I.Nonempty := u.nonempty u.unit

theorem zero (u : IsMeasure D ∅ U) : False := u.proper u.unit

theorem distinct_realizers (h : Hull H Y) (hu : U ∈ H) (hv : V ∈ H)
    (u : IsMeasure D I U) (v : IsMeasure D I V)
    (r : Realizes I H U a) (q : Realizes I H V a) : U = V := by
  by_contra ne
  obtain ⟨A,ha,n⟩ := h.distinguish hu hv ne
  have sub : A ⊆ I := by
    by_cases t : A ∈ U
    · exact (u.parts t).2
    · have k : A ∈ V := by
        by_contra x
        exact n (iff_of_false t x)
      exact (v.parts k).2
  exact n ((r.2 _ ha sub).symm.trans (q.2 _ ha sub))

end
end UniversalDet.TA
