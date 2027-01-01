import Erdos1183.WorldPartition

/-! Assemble physical records. All signs outside the assigned range
are silent, so their future key identifications impose no condition. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}

def Record.Quiet (r : Record) (P : World) (D : ℕ) :=
  ∀ i, i ≤ P.B ∨ D ≤ i → ∀ x, r.signBit i x = false

namespace Partition
variable (a : P.Partition S b K) {k' : K}

def stitch (q : K → Record) : Record where
  base x := (q (a.atSite x)).base x
  signBit i x := (q (a.atSite x)).signBit i x
  super t x := (q (a.atSite x)).super t x
  trial t l x := (q (a.atSite x)).trial t l x

def join {α : K → Type} (R : ∀ k, α k → Record) (z : ∀ k, α k) :=
  a.stitch (fun k => R k (z k))

variable {q : K → Record}
theorem site (hx : x ∈ a.part k') : (a.stitch q).site x = (q k').site x := by
  simp only [Record.site,stitch,a.target hx]

theorem restrict_at {α' : K → Type} (R : ∀ k, α' k → Record) (z : ∀ k, α' k)
    (hx : x ∈ a.part k') : (a.join R z).site x = (R k' (z k')).site x := a.site hx

theorem earlier (A B : ℕ) :
    (a.stitch q).before A B = a.stitch (fun k => (q k).before A B) := rfl

theorem frozen {q' : K → Record} (he : ∀ k, (q k).before A B = q' k) :
    (a.stitch q).before A B = a.stitch q' :=
  (a.earlier _ _).trans (congrArg a.stitch (funext he))

theorem quiet (h : ∀ k, (q k).Quiet P D) : (a.stitch q).Quiet P D :=
  fun i hi x => h _ i hi x

theorem both (hx : x ∈ S) (hy : y ∈ S) (he : a.atSite x = a.atSite y) :
    y ∈ a.part (a.atSite x) := mem_filter.mpr ⟨hy,he.symm⟩

theorem legal (hc : P.CoversSigns b D) (hq : ∀ k, (q k).Quiet P D)
    (h : ∀ k, (q k).Legal P (a.part k)) : (a.stitch q).Legal P S := by
  constructor
  · intro x hx y hy he
    have hm := a.base hx hy he
    simp only [stitch,← hm]
    exact (h _).initial _ (a.intro_site hx) _ (a.both hx hy hm) he
  · intro i x hx y hy he
    by_cases hi : i ≤ P.B ∨ D ≤ i
    · rw [a.quiet hq _ hi,a.quiet hq _ hi]
    have hh : P.B < i := by omega
    have hm := a.sign hx hy hh (hc _ hh (by omega)) he
    simp only [stitch,← hm]
    exact (h _).signs _ _ (a.intro_site hx) _ (a.both hx hy hm) he
  · intro u x hx y hy he
    have hm := a.mark hx hy he
    simp only [stitch,← hm]
    exact (h _).super _ _ (a.intro_site hx) _ (a.both hx hy hm) he
  intro u l x hx y hy he
  have hm := a.mark hx hy he
  simp only [stitch,← hm]
  exact (h _).trials _ _ _ (a.intro_site hx) _ (a.both hx hy hm) he

end Partition
end World
end
end Erdos1183
