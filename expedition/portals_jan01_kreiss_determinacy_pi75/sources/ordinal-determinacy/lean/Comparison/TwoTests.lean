import Comparison.UA

/-! A direct comparison argument. Each small hull will name a
measure capturing the other index. These lemmas concern row and
column tests. They are independent of which index is smaller. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


theorem sets_in {n : ℕ} {P : Binary (Fin n)} {v : Fin n → Z}
    (h : Hull H Y) (hi : I ∈ H) (box : powers D I ∈ H)
    (p : Definable P) (hv : InModel H v) (ha : a ∈ H)
    (old : I.sep (P D v a) ∈ powers D I)
    (eq : P D v a = P Y v a) : I.sep (P D v a) ∈ H := by
  let w : Fin (n+3) → Z := Fin.cases (powers D I) (Fin.cases I (Fin.cases a v))
  have hw : InModel H w := Fin.cases box (Fin.cases hi (Fin.cases ha hv))
  have c : Expressible (fun W (u : Option (Fin (n+3)) → Z) =>
      u none ∈ u (some 0) ∧ ∀ x ∈ u (some 1), x ∈ u none ↔
        P W (fun i => u (some i.succ.succ.succ)) (u (some 2)) x) := by
    firstOrder
    exact p (fun j => some (some j.succ.succ.succ)) (some (some 2)) none
  apply h.unique c _ hw (h.trans _ (h.sub box) old)
  intro x _
  change x ∈ powers D I ∧ (∀ t ∈ I, t ∈ x ↔ P Y v a t) ↔ x = _
  rw [← eq]
  exact ⟨fun k => (test_eq (P := P) (v := v) (D := D) (a := a) (mem_powers.mp k.1).2).mp k.2,
    by rintro rfl; exact ⟨old,fun _ t => mem_sep.trans (and_iff_right t)⟩⟩

def ColTest (I L G R y : Z) := ∃ T ∈ L, pair y T ∈ G ∧
  ∃ A ∈ T, ∀ x ∈ I, x ∈ A ↔ pair x y ∈ R

theorem major_in (c : Context D I Y M) (hf : F ∈ M) (fn : Family D I F) (hr : R ∈ M) :
    major D I F R ∈ M :=
  sets_in c.large c.domain c.algebra (@section_code) (v := ![I,measures D I,F])
    (by intro j; fin_cases j; exact c.domain; exact c.family; exact hf)
    hr (major_mem c.zf (c.old c.domain) fn (c.old hr)) rfl

theorem minor_in (c : Context D I Y M) (hf : F ∈ M) (fn : Family D I F) (hr : R ∈ M) :
    minor D I F R ∈ M := by
  have p : Definable (α := Fin 3) (fun _ v => ColTest (v 0) (v 1) (v 2)) := by
    intro β g r x; unfold ColTest; firstOrder
  exact sets_in c.large c.domain c.algebra (@p) (v := ![I,measures D I,F])
    (by intro j; fin_cases j; exact c.domain; exact c.family; exact hf)
    hr (level_mem c.zf (c.old c.domain) fn (c.old hr) .snd) rfl

theorem row_in (c : CaptureSpace D I Y H) (hx : x ∈ H) (e : x ∈ I) (hr : R ∈ H) :
    row I R x ∈ H :=
  sets_in c.hull c.dom c.alg (@rows_code) (v := ![x]) (by intro j; fin_cases j; exact hx)
    hr (row_mem c.zf (c.old c.dom) (c.old hr) e) rfl

theorem column_in (c : CaptureSpace D I Y H) (hy : y ∈ H) (hr : R ∈ H) : column I R y ∈ H := by
  have p : Definable (α := Fin 1) (fun _ v R x => pair x (v 0) ∈ R) := by
    intro β g R x; firstOrder
  exact sets_in c.hull c.dom c.alg (@p) (v := ![y]) (by intro j; fin_cases j; exact hy)
    hr (mem_powers.mpr ⟨fiber_in c.zf (c.old c.dom) (c.old hr) (c.old hy),sep_subset⟩) rfl

theorem by_slices (u : IsMeasure D I U) {p : Z → Prop} :
    (∃ A ∈ U, ∀ x ∈ I, x ∈ A ↔ p x) ↔ I.sep p ∈ U := by
  constructor
  · rintro ⟨A,h,e⟩
    have s := (u.parts h).2
    have eq : A = I.sep p := by
      ext x
      rw [mem_sep]
      exact ⟨fun t => ⟨s t,(e _ (s t)).mp t⟩,fun t => (e _ t.1).mpr t.2⟩
    exact eq ▸ h
  exact fun k => ⟨_,k,fun _ t => mem_sep.trans (and_iff_right t)⟩

def Equation (I L F G U V R : Z) :=
  (∃ A ∈ U, ∀ i ∈ I, i ∈ A ↔ RowTest I L F R i) ↔
    ∃ B ∈ V, ∀ i ∈ I, i ∈ B ↔ ColTest I L G R i

theorem equation_iff (u : IsMeasure D I U) (v : IsMeasure D I V) :
    Equation I (measures D I) F G U V R ↔ (major D I F R ∈ U ↔ minor D I G R ∈ V) :=
  iff_congr (by_slices u) (by_slices v)

/-- The reflected formula has only large-hull parameters. -/
theorem every_relation (c : Context D I Y M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (hu : U ∈ M) (hv : V ∈ M) (hf : F ∈ M) (hg : G ∈ M) (box : powers D (prod I I) ∈ M)
    (ok : ∀ R ∈ M, R ∈ powers D (prod I I) → (major D I F R ∈ U ↔ minor D I G R ∈ V)) :
    ∀ R ∈ powers D (prod I I), major D I F R ∈ U ↔ minor D I G R ∈ V := by
  have p : Expressible (fun _ (w : Option (Fin 7) → Z) =>
    w none ∈ w (some 6) ∧ ¬ Equation (w (some 0)) (w (some 1)) (w (some 2))
      (w (some 3)) (w (some 4)) (w (some 5)) (w none)) := by
    unfold Equation RowTest ColTest
    firstOrder
  have e : InModel M ![I,measures D I,F,G,U,V,powers D (prod I I)] := by
    intro j; fin_cases j
    exact c.domain
    exact c.family
    exact hf
    exact hg
    exact hu
    exact hv
    exact box
  intro R h
  apply (equation_iff u v).mp
  by_contra bad
  obtain ⟨T,t,k,z⟩ := c.large.reflect p _ e ⟨R,c.large.trans _ (c.large.sub box) h,h,bad⟩
  exact z ((equation_iff u v).mpr (ok _ t k))
end Square

end
end UniversalDet.TA
