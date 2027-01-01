import V3Main.Second
import Continuum.Names
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy
namespace Bits
local notation "Δ" => δ.toZFSet
local notation "Ε" => ε.toZFSet

open CanonicalContinuum.Binary CanonicalContinuum.ChainCondition
open UniversalDet.Search.Code.Collapse
variable {Q T Y₁ : Z}
local notation "P₀" => Binary.conditions M w₀ Ε
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

/-- Finite-domain conditions are ranges of finite strings, including the empty string. -/
theorem small_pos (m : ModelsZF M) (a : A ∈ M) (b : p ∈ M) (s : p ⊆ A)
    (h : SmallDomain M Ω₀ (p : Set Z)) :
    ∃ f ∈ Positions M A, ∀ x ∈ A, x ∈ p ↔ ∃ i ∈ w₀, pair i x ∈ f := by
  by_cases v : p.Nonempty
  · obtain ⟨α,l,F,f,u,c⟩ := h
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp l
    obtain ⟨H,k,g,e⟩ := Columns.total m (natZ_mem m n) b v f u c
    refine ⟨H,(mem_sep.mp (Referee.fixed_of (F := H) (n := n) m a ⟨?_,g.2⟩)).1,?_⟩
    · intro z j
      obtain ⟨_,i,_,r,rfl⟩ := mem_prod.mp (g.1 j)
      exact pair_mem_prod.mpr ⟨i,s r⟩
    · intro x _
      constructor
      · intro t
        obtain ⟨i,r,d⟩ := e _ t
        exact ⟨_,sub l.le r,d⟩
      exact fun ⟨_,_,h⟩ => (pair_mem_prod.mp (g.1 h)).2
  have g : IsFunc (natZ 0) A ∅ := by
    refine ⟨empty_subset _,?_⟩
    intro x t
    obtain ⟨_,r,_⟩ := natZ_cases t
    omega
  exact ⟨_,(mem_sep.mp (Referee.fixed_of m a g)).1,fun _ _ =>
    ⟨fun i => (v ⟨_,i⟩).elim,fun ⟨_,_,h⟩ => (notMem_empty _ h).elim⟩⟩

theorem pos_cover (m : ModelsZF M) (a : A ∈ M) (b : B ∈ M)
    (s : ∀ p ∈ B, p ⊆ A ∧ SmallDomain M Ω₀ (p : Set Z)) :
    Lists M (Positions M A) B := by
  let D := fun w A f p : Z => ∀ x ∈ A, x ∈ p ↔ ∃ i ∈ w, pair i x ∈ f
  let F := filterPairs (prod (Positions M A) B) (D w₀ A)
  have f : F ∈ M := by
    let k := fun j : Fin 2 => some (some (some j))
    have e : Expressible (fun _ (r : Forcing.Three (Fin 2) → Z) =>
      D (r (k 0)) (r (k 1)) (r (some none)) (r none)) := by unfold D; firstOrder
    exact Long.filter_in m (m.product (positions_in m a) b) e
      (i := ![w₀,A]) (by intro j; fin_cases j; exact m.omega_mem; exact a) (fun _ _ _ => Iff.rfl)
  refine ⟨F,f,?_,?_⟩
  · intro g p q l r
    obtain ⟨d,h⟩ := pair_filterPairs.mp l
    obtain ⟨u,k⟩ := pair_filterPairs.mp r
    ext x
    by_cases v : x ∈ A
    · exact (h x v).trans (k x v).symm
    exact ⟨fun t => (v ((s p (pair_mem_prod.mp d).2).1 t)).elim,
      fun t => (v ((s q (pair_mem_prod.mp u).2).1 t)).elim⟩
  intro p l
  obtain ⟨u,h⟩ := s p l
  obtain ⟨g,k,r⟩ := small_pos m a (m.trans _ b l) u h
  exact ⟨_,k,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,l⟩,r⟩⟩

theorem force_bound (m : ModelsZFC M) (e : Ε ∈ M) (l : Ω₀ ≤ ε) : Lists M Ε P₀ := by
  have w := m.1.omega_mem
  have b := natZ_mem m.1 2
  have k : Lists M Ε w₀ := (Lists.idle m.1 e).adjust (fun _ t => t) (sub l)
  have c := Referee.list_product m.1 e l w e k (Lists.idle m.1 e)
  have d := m.1.product w e
  have a := m.1.product d b
  have r := k.adjust (fun _ t => t) (sub (Ordinal.natCast_lt_omega0 2).le)
  have h := Referee.list_product m.1 e l d b c r
  have p : P₀ ∈ M := Binary.conditions_mem m.1 w e
  have v := pos_cover m.1 a p (fun _ j =>
    ⟨(Binary.member.mp j).2.1,(Binary.member.mp j).2.2.2⟩)
  have n : (Binary.Graph w₀ Ε).Nonempty :=
    ⟨_,pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega 0,sub l (natZ_in_omega 0)⟩,
      natZ_lt.mpr (show 0 < 2 by decide)⟩⟩
  exact (Referee.positions_list m e l a h n).chain v m.1 e (positions_in m.1 a) p

def wordNames (M P : Z) := sequences M (sequences M (insert P P))

theorem name_bound (m : ModelsZFC M) (n : Next M Ω₀ δ) (t : Next M δ ε) (h : CH M)
    (p : P ∈ M) (s : Lists M Ε P) : Lists M Ε (wordNames M P) := by
  have l := ((n.above m.1 m.1.omega_mem).trans (t.above m.1 n.mem)).le
  have b := m.1.adjoin p p
  have f := Recovery.append_list m t.mem l b (mem_insert _ _) p (fun _ r => mem_insert_of_mem _ r) s
  have w := second_words m n t h
  have e := sequences_in m.1 t.mem
  have a := sequences_in m.1 b
  have u := w.chain (words m t.mem b f) m.1 t.mem e a
  exact w.chain (words m t.mem a u) m.1 t.mem e (sequences_in m.1 a)

end Bits
end
end V3Main
