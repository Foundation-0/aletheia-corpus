import V3Main.Simultaneous
import V3Main.ClubFind
import V3Transfer.Result
import Continuum.NewList
import Continuum.TwoStep
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

theorem real_of_plays (m : ModelsZF M) (n : ModelsZF B) (v : X ∈ reals B)
    (o : ∀ y : Play (Letter w₀), playZ y ∈ B → playZ y ∈ M) : X ∈ M := by
  obtain ⟨h,t⟩ := in_space.mp v
  rcases (mem_sep.mp (Fixed.count_sub n (omega_countable n) t h)).2 with e|⟨f,b,u,c⟩
  · have g : X = ∅ := ZFSet.ext fun _ => iff_of_false (fun z => e ⟨_,z,rfl⟩) (notMem_empty _)
    exact g.symm ▸ m.empty
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp (changeTarget h u)
  have eq : X = (w₀).sep (fun z => ∃ i ∈ w₀, pair i z ∈ playZ p) := by
    ext z
    rw [mem_sep]
    exact ⟨fun j => ⟨h j,c _ j⟩,fun ⟨_,_,_,d⟩ => (pair_mem_prod.mp (u.1 d)).2⟩
  have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
          ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  rw [eq]
  exact code.sep m m.omega_mem ![w₀,playZ p] (by intro i; fin_cases i; exact m.omega_mem; exact o p b)

theorem reals_in (n : ModelsZF B) (u : Small.Canonical B N language) :
    ∀ X ∈ reals B, X ∈ V3Invariant.J B := by
  intro X b
  apply real_of_plays u.zf n b
  intro x k
  exact u.closed (fun i => (x i).val) k (fun i => u.zf.trans _ u.zf.omega_mem (x i).property)

namespace Bits.Cohen
variable (w : Cohen M δ ε G)
include w

/-- A dense requirement at one fixed Cohen coordinate, for an arbitrary old real. -/
theorem fresh (l : x ∈ E₀) (a : A ∈ M) :
    ∃ i ∈ w₀, (i ∈ A ∧ pair (pair i x) (natZ 0) ∈ ⋃₀ G) ∨
      (i ∉ A ∧ pair (pair i x) (natZ 1) ∈ ⋃₀ G) := by
  let d := fun M I A x b c p : Z => ∃ i ∈ I,
     (i ∈ A ∧ Cell M p i x b) ∨ (i ∉ A ∧ Cell M p i x c)
  have m := w.model.1
  have k := m.trans _ w.second.mem l
  have f : Expressible (fun M (v : Option (Fin 5) → Z) =>
      d M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) := by
    unfold d CanonicalContinuum.Binary.Cell; firstOrder
  have h : (P₀).sep (d M w₀ A x (natZ 0) (natZ 1)) ∈ M :=
    f.sep m w.ctl.base.order.conditions ![w₀,A,x,natZ 0,natZ 1] (by
      intro i; fin_cases i; exact m.omega_mem; exact a; exact k
      exact natZ_mem m _; exact natZ_mem m _)
  have z := context w.model w.second.mem ((w.first.above m m.omega_mem).trans (w.second.above m w.first.mem))
  have r : ∀ p ∈ G, ∃ q ∈ (P₀).sep (d M w₀ A x (natZ 0) (natZ 1)), relates R₀ q p := by
    intro p b
    have u := w.generic.cond _ b
    obtain ⟨i,t,v⟩ := unused z u
    have e := m.trans _ m.omega_mem t
    by_cases j : i ∈ A
    · have g := add z u t l (natZ_lt.mpr (show 0 < 2 by decide)) (v _ l)
      exact ⟨_,mem_sep.mpr ⟨g,i,t,.inl ⟨j,(cell_iff m e k).mpr (mem_insert _ _)⟩⟩,
        reverse_mem.mpr ⟨g,u,fun _ y => mem_insert_of_mem _ y⟩⟩
    have g := add z u t l (natZ_lt.mpr (show 1 < 2 by decide)) (v _ l)
    exact ⟨_,mem_sep.mpr ⟨g,i,t,.inr ⟨j,(cell_iff m e k).mpr (mem_insert _ _)⟩⟩,
      reverse_mem.mpr ⟨g,u,fun _ y => mem_insert_of_mem _ y⟩⟩
  obtain ⟨p,b,v⟩ := w.ctl.base.meet w.generic h r
  obtain ⟨i,t,y⟩ := (mem_sep.mp v).2
  have e := m.trans _ m.omega_mem t
  refine ⟨i,t,?_⟩
  rcases y with ⟨j,g⟩|⟨j,g⟩
  · exact .inl ⟨j,mem_sUnion_of_mem ((cell_iff m e k).mp g) b⟩
  exact .inr ⟨j,mem_sUnion_of_mem ((cell_iff m e k).mp g) b⟩

theorem columns (l : x ∈ E₀) :
    ∃ A ∈ reals V₁, A ∉ M ∧ Column V₁ w₀ (⋃₀ G) (natZ 1) x A := by
  have m := w.ground.zfc.1
  have y := w.ctl.base.ground w.generic w.second.mem
  have f := graph_func m m.omega_mem y (m.union _ (w.ctl.base.generic_mem w.generic)) (natZ_mem m 1)
  obtain ⟨A,b,_⟩ := f.2 _ l
  have s := (pair_filterPairs.mp b).2
  refine ⟨A,(pair_mem_prod.mp (f.1 b)).2,?_,s⟩
  intro a
  obtain ⟨i,r,d⟩ := w.fresh l a
  have e := m.trans _ m.omega_mem r
  have h := cell_iff (U := ⋃₀ G) (z := natZ 1) m e (m.trans _ y l)
  rcases d with ⟨k,v⟩|⟨k,v⟩
  · have t := union_unique w.generic v (h.mp ((s _ e).mp k).2)
    exact Nat.zero_ne_one (natZ_inj.mp t)
  exact k ((s _ e).mpr ⟨r,h.mpr v⟩)

theorem new_real : ∃ A ∈ reals V₁, A ∉ M := by
  have l := (w.first.above w.model.1 w.model.1.omega_mem).trans (w.second.above w.model.1 w.first.mem)
  obtain ⟨A,b,c,_⟩ := w.columns (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  exact ⟨A,b,c⟩

theorem new_play : ∃ y : Play (Letter w₀), playZ y ∈ V₁ ∧ playZ y ∉ M := by
  by_contra! g
  obtain ⟨A,b,t⟩ := w.new_real
  exact t (real_of_plays w.model.1 w.ground.zfc.1 b g)

end Bits.Cohen

end
end V3Main
