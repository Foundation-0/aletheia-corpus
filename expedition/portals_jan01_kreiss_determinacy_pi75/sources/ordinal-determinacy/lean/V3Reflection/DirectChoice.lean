import V3Reflection.DirectArrows
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)}

local notation "I₀" => programs M
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M


def Bad (M w K R S I P H Y a : Z) :=
  ∃ B ∈ M, ∃ C ∈ M, a = pair B C ∧ Eligible M Y B ∧ Eligible M Y C ∧
    ¬ Comparable w K R S I P H Y B C

theorem bad_code (w k r t i p h y a : ι) :
    Expressible (fun M v => Bad M (v w) (v k) (v r) (v t) (v i) (v p) (v h) (v y) (v a)) := by
  unfold Bad
  iterate 2 apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.conj (eligible_code _ _)
  apply Expressible.neg
  apply comparable_code

def bad (M K Y : Z) :=
  (prod (family M Y) (family M Y)).sep (Bad M W₀ K E₂ O₂ (programs M) (Positions M W₀) (Book M) Y)

theorem bad_mem (m : ModelsZF M) (k : K ∈ M) (y : Y ∈ M) : bad M K Y ∈ M := by
  have f := (family_def m (own y)).1
  let v := ![W₀,K,E₂,O₂,I₀,P₀,B₀,Y]
  exact (bad_code (some 0) (some 1) (some 2) (some 3) (some 4) (some 5) (some 6)
    (some 7) none).sep m (m.product f f) v (by
      intro j;fin_cases j;exact m.omega_mem;exact k;exact rounds_mem m _
      exact rounds_mem m _;exact programs_in m;exact positions_in m m.omega_mem
      exact book_mem m;exact y)

theorem bad_iff (m : ModelsZF M) (y : Y ∈ M) :
    a ∈ bad M K Y ↔ Bad M W₀ K E₂ O₂ I₀ P₀ B₀ Y a := by
  rw [bad,mem_sep]
  apply and_iff_right_of_imp
  rintro ⟨_,i,_,j,rfl,t,w,_⟩
  exact pair_mem_prod.mpr ⟨(eligible_iff m y i).mp t,(eligible_iff m y j).mp w⟩

theorem bad_at (m : ModelsZF M) (y : Y ∈ M) :
    pair B C ∈ bad M K Y ↔ B ∈ family M Y ∧ C ∈ family M Y ∧ ¬ Comp M K Y B C := by
  rw [bad_iff m y]
  constructor
  · rintro ⟨_,i,_,j,e,b,c,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨(eligible_iff m y i).mp b,(eligible_iff m y j).mp c,h⟩
  rintro ⟨b,c,l⟩
  have i := (family_iff.mp b).2.1
  have j := (family_iff.mp c).2.1
  exact ⟨_,i,_,j,rfl,(eligible_iff m y i).mpr b,(eligible_iff m y j).mpr c,l⟩

def marked (M K Y B C : Z) := First M Y (bad M K Y) (pair B C)

def result (M K Y : Z) : Z × Z :=
  if e : ∃ D : Z × Z, marked M K Y D.1 D.2 then e.choose else (∅,∅)

theorem mark_eq (m : ModelsZF M) (k : K ∈ M) (y : Y ∈ M)
    (h : marked M K Y B C) : result M K Y = (B,C) := by
  unfold result
  rw [dite_eq_left (show ∃ D : Z × Z, marked M K Y D.1 D.2 from ⟨(B,C),h⟩)]
  have q : ∃ D : Z × Z, marked M K Y D.1 D.2 := ⟨(B,C),h⟩
  exact Prod.ext_iff.mpr (pair_inj.mp (first_unique m (bad_mem m k y) q.choose_spec h))

theorem mark_if (m : ModelsZF M) (k : K ∈ M) (y : Y ∈ M)
    (b : B ∈ family M Y) (c : C ∈ family M Y) (h : ¬ Comp M K Y B C) :
    marked M K Y (result M K Y).1 (result M K Y).2 := by
  have q := (bad_at m y).mpr ⟨b,c,h⟩
  have e := Referee.pair_def m (family_iff.mp b).2 (family_iff.mp c).2
  obtain ⟨t,j⟩ := first_exists m y (bad_mem m k y) q e
  obtain ⟨A,_,D,_,rfl⟩ := mem_prod.mp (mem_sep.mp j.1).1
  rw [mark_eq m k y (B := A) (C := D) j]
  exact j

theorem comparisons (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M)
    (h : Comp M K (words s x) (result M K (words s x)).1 (result M K (words s x)).2) :
    ∀ B ∈ family M (words s x), ∀ C ∈ family M (words s x), Comp M K (words s x) B C := by
  intro B b C c
  by_contra u
  have y := words_in s m k a
  exact ((bad_at m y).mp (mark_if m k y b c u).1).2.2 h

def Score (M w K R S I P H Y u v : Z) :=
  ∃ J ∈ M, (∀ t ∈ M, t ∈ J ↔ Bad M w K R S I P H Y t) ∧
    ∃ B ∈ M, ∃ C ∈ M, ∃ t ∈ J, t = pair B C ∧ First M Y J t ∧
      (u ∈ B ↔ v ∉ C)

theorem score_code (w k r t i p h y u v : ι) :
    Expressible (fun M a => Score M (a w) (a k) (a r) (a t) (a i) (a p) (a h) (a y)
      (a u) (a v)) := by
  unfold Score
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.univ
    apply Expressible.iff (by firstOrder)
    apply bad_code
  iterate 2 apply Expressible.bound
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  exact (first_code _ _ _).conj (by firstOrder)

theorem score_iff (m : ModelsZF M) (k : K ∈ M) (y : Y ∈ M) :
    Score M W₀ K E₂ O₂ I₀ P₀ B₀ Y u v ↔
      (u ∈ (result M K Y).1 ↔ v ∉ (result M K Y).2) := by
  have d := bad_mem m k y
  constructor
  · rintro ⟨J,j,a,B,_,C,_,_,_,rfl,p,w⟩
    have e : J = bad M K Y := by
      ext t
      rw [bad_iff m y]
      exact ⟨fun h => (a _ (m.trans _ j h)).mp h,
        fun h => (a _ (m.trans _ d ((bad_iff m y).mpr h))).mpr h⟩
    subst J
    rw [mark_eq m k y (B := B) (C := C) p]
    exact w
  unfold result
  split
  · rename_i h
    have q := h.choose_spec
    have r := (bad_at m y).mp q.1
    exact fun w => ⟨_,d,fun _ _ => bad_iff m y,_,(family_iff.mp r.1).2.1,
      _,(family_iff.mp r.2.1).2.1,_,q.1,rfl,q,w⟩
  simp

theorem programs_od (m : ModelsZF M) : OD M (programs M) := by
  apply HOD.od
  rw [abstracted m (Parameters.hod_zf m)]
  exact programs_in (Parameters.hod_zf m)
end Direct

end
end V3Reflection
