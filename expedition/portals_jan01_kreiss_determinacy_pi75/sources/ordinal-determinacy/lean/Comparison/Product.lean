import Comparison.Collapse

/-! Goldberg 3.2 and the iterated ultrafilter presentation in §2.2.
All functions and all relations in the comparison are internal. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


def row (I R x : Z) := I.sep fun y => pair x y ∈ R
def column (I R y : Z) := I.sep fun x => pair x y ∈ R

def RowTest (I L F R x : Z) := ∃ T ∈ L, pair x T ∈ F ∧
  ∃ A ∈ T, ∀ y ∈ I, y ∈ A ↔ pair x y ∈ R

def major (D I F R : Z) := I.sep (RowTest I (measures D I) F R)
def minor (D I G R : Z) := I.sep fun y => ∃ T ∈ measures D I, pair y T ∈ G ∧
  ∃ A ∈ T, ∀ x ∈ I, x ∈ A ↔ pair x y ∈ R

def Family (D I F : Z) := F ∈ D ∧ IsFunc I (measures D I) F

def Comparisons (D I : Z) :=
  ∀ U V, IsMeasure D I U → IsMeasure D I V →
    ∃ F G, Family D I F ∧ Family D I G ∧
      ∀ R ∈ powers D (prod I I), major D I F R ∈ U ↔ minor D I G R ∈ V

/-- Literature statement, using Proposition 3.3(1) ↔ (4) to state
Theorem 3.8 with the set-sized test of Definition 3.2. -/
def Goldberg38 (D : Z) := ModelsZF D → DC D → ∀ I ∈ D, I.IsOrdinal →
  (Comparisons D I ↔ LinearOn (IsMeasure D I) (Ketonen D I))

theorem comparisons (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (gold : Goldberg38 D) (hi : I ∈ D) (o : I.IsOrdinal) : Comparisons D I :=
  (gold m dc I hi o).mpr (linearity m dc ta _ hi o)

theorem row_iff (h : Family D I F) (t : pair x T ∈ F) :
    x ∈ major D I F R ↔ row I R x ∈ T := by
  obtain ⟨hx,ht⟩ := pair_mem_prod.mp (h.2.1 t)
  constructor
  · rintro a
    obtain ⟨_,_,_,e,B,b,c⟩ := mem_sep.mp a
    obtain rfl := (h.2.2 x hx).unique e t
    have eq : B = row I R x := by
      have sub := ((measures_iff.mp ht).parts b).2
      ext y
      rw [row,mem_sep]
      exact ⟨fun f => ⟨sub f,(c _ (sub f)).mp f⟩,fun f => (c _ f.1).mpr f.2⟩
    exact eq ▸ b
  · exact fun b => mem_sep.mpr ⟨hx,_,ht,t,_,b,fun _ a => mem_sep.trans (and_iff_right a)⟩

theorem column_iff (h : Family D I G) (t : pair y T ∈ G) :
    y ∈ minor D I G R ↔ column I R y ∈ T := by
  obtain ⟨hy,ht⟩ := pair_mem_prod.mp (h.2.1 t)
  constructor
  · intro a
    obtain ⟨_,_,_,e,B,b,c⟩ := mem_sep.mp a
    obtain rfl := (h.2.2 y hy).unique e t
    have eq : B = column I R y := by
      have sub := ((measures_iff.mp ht).parts b).2
      ext x
      rw [column,mem_sep]
      exact ⟨fun f => ⟨sub f,(c _ (sub f)).mp f⟩,fun f => (c _ f.1).mpr f.2⟩
    exact eq ▸ b
  · exact fun b => mem_sep.mpr ⟨hy,_,ht,t,_,b,fun _ a => mem_sep.trans (and_iff_right a)⟩

def sections : Binary (Fin 3) := fun _ v => RowTest (v 0) (v 1) (v 2)

theorem section_code : Definable sections := by
  intro β g R x
  unfold sections RowTest
  firstOrder

theorem names (m : ModelsZF D) (hi : I ∈ D) (h : Family D I F) :
    InModel D ![I,measures D I,F] := by
  intro i; fin_cases i; exact hi; exact measures_internal m hi; exact h.1

theorem major_mem (m : ModelsZF D) (hi : I ∈ D) (h : Family D I F) (hr : R ∈ D) :
    major D I F R ∈ powers D I :=
  mem_powers.mpr ⟨section_mem m hi (@section_code) (names m hi h) hr,sep_subset⟩

def limit (D I U F : Z) := (powers D (prod I I)).sep fun R => major D I F R ∈ U

theorem limit_mem (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U)
    (h : Family D I F) : limit D I U F ∈ D := by
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ A ∈ v (some 3), ∀ x ∈ v (some 0), x ∈ A ↔
        RowTest (v (some 0)) (v (some 1)) (v (some 2)) (v none) x) := by
    unfold RowTest; firstOrder
  have eq : limit D I U F = (powers D (prod I I)).sep fun R =>
      ∃ A ∈ U, ∀ x ∈ I, x ∈ A ↔ RowTest I (measures D I) F R x := by
    ext R
    rw [limit,mem_sep,mem_sep]
    apply and_congr_right
    intro _
    constructor
    · exact fun a => ⟨_,a,fun _ k => mem_sep.trans (and_iff_right k)⟩
    · rintro ⟨A,a,b⟩
      have eq : A = major D I F R := by
        ext x
        rw [major,mem_sep]
        have s := (u.parts a).2
        exact ⟨fun t => ⟨s t,(b _ (s t)).mp t⟩,fun t => (b x t.1).mpr t.2⟩
      exact eq ▸ a
  rw [eq]
  exact p.sep m (m.power _ (m.product hi hi)) ![I,measures D I,F,U]
    (by intro i; fin_cases i; exact hi; exact measures_internal m hi; exact h.1; exact u.internal)
end Square

end
end UniversalDet.TA
