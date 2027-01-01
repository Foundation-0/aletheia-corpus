import V3Main.Words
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

def flat (x : Z) := prod w₀ ({x} : Z)

theorem flat_func (b : x ∈ X) : IsFunc w₀ X (flat x) := by
  constructor
  · intro z h
    obtain ⟨i,hi,a,t,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨hi,mem_singleton.mp t ▸ b⟩
  intro i hi
  exact ⟨x,pair_mem_prod.mpr ⟨hi,mem_singleton.mpr rfl⟩,fun _ h => mem_singleton.mp (pair_mem_prod.mp h).2⟩

theorem flat_mem (m : ModelsZF M) (a : A ∈ M) (h : x ∈ A) : flat x ∈ sequences M A :=
  word.mpr ⟨m.product m.omega_mem (m.sing (m.trans _ a h)),flat_func h⟩

theorem word_sub (s : X ⊆ Y) : sequences M X ⊆ sequences M Y :=
  fun _ h => word.mpr ⟨(word.mp h).1,widen s (word.mp h).2⟩

theorem second_words (m : ModelsZFC M) (n : Next M Ω₀ δ) (t : Next M δ ε) (h : CH M) :
    Lists M Ε (sequences M Ε) := by
  have hi := n.above m.1 m.1.omega_mem
  have le := t.above m.1 n.mem
  have l := level m n.mem hi.le t
  have lim := l.cardinal.limit m.1 l.infinite.le
  let Y := filterPairs (prod Ε (sequences M Ε)) (fun i f => IsFunc w₀ i f)
  have s := sequences_in m.1 t.mem
  have y : Y ∈ M := by
    have p : Expressible (fun _ (r : Forcing.Three (Fin 1) → Z) =>
        IsFunc (r (some (some (some 0)))) (r (some none)) (r none)) := by firstOrder
    exact Long.filter_in m.1 (m.1.product t.mem s) p (i := fun _ => w₀) (fun _ => m.1.omega_mem)
      (fun _ _ _ => Iff.rfl)
  have r : Y ⊆ prod Ε (sequences M Ε) := by unfold Y filterPairs; exact sep_subset
  have c : Lists M Y (sequences M Ε) := by
    apply Gap.seconds m.1 s t.mem y r
    intro F u
    obtain ⟨f,g⟩ := word.mp u
    obtain ⟨β,b,j⟩ := l.regular _ l.infinite F f g
    have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr (lim.succ_lt b)
    refine ⟨_,z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨z,u⟩,?_,g.2⟩⟩
    intro p a
    obtain ⟨i,k,x,d,rfl⟩ := mem_prod.mp (g.1 a)
    obtain ⟨α,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp d
    exact pair_mem_prod.mpr ⟨k,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_of_le
      (Ordinal.toZFSet_subset_toZFSet_iff.mp (j i k _ a)))⟩
  refine (enumerate_rows m t.mem s y l.infinite.le r ?_).chain c m.1 t.mem y s
  intro i b
  obtain ⟨α,r',rfl⟩ := Ordinal.mem_toZFSet_iff.mp b
  have u := lim.succ_lt r'
  have k := low m.1 t.mem u
  have p := sequences_in m.1 k
  have pos := (Order.lt_succ_of_le (show 0 ≤ α from bot_le))
  have v : (sequences M (Order.succ α).toZFSet).Nonempty :=
    ⟨_,flat_mem m.1 k (Ordinal.toZFSet_mem_toZFSet_iff.mpr pos)⟩
  have a := (first_words m n h).chain (words m n.mem k (t.small _ u)) m.1 n.mem
    (sequences_in m.1 n.mem) p
  obtain ⟨G,g,q,d⟩ := a.adjust (sub le.le) (fun _ z => z)
  obtain ⟨H,z,w,o⟩ := Columns.total m.1 t.mem p v g q d
  refine ⟨H,z,?_,?_⟩
  · constructor
    · intro f e
      obtain ⟨j,d,Y,y,rfl⟩ := mem_prod.mp (w.1 e)
      exact pair_mem_prod.mpr ⟨d,word_sub (sub u.le) y⟩
    exact w.2
  intro f e d
  exact o f (word.mpr ⟨(word.mp e).1,widen (sub (Order.le_succ α)) (pair_filterPairs.mp d).2⟩)

theorem word_size (m : ModelsZFC M) (k : Ε ∈ M) (v : CardinalIn M ε)
    (big : 0 < ε) (l : Lists M Ε (sequences M Ε)) :
    EqualSize M Ε (sequences M Ε) := by
  have a := sequences_in m.1 k
  have n := Ordinal.toZFSet_mem_toZFSet_iff.mpr big
  refine Arithmetic.equal_size m.1 (Coding.history m k) ⟨k,l,?_⟩ a ⟨_,flat_mem m.1 k n⟩
  intro α d z
  have j : Lists M (sequences M Ε) Ε := by
    let F := filterPairs (prod (sequences M Ε) Ε) (fun x t => pair (natZ 0) t ∈ x)
    have r : Expressible (fun _ (v : Forcing.Three (Fin 1) → Z) =>
        pair (v (some (some (some 0)))) (v none) ∈ v (some none)) := by firstOrder
    have f : F ∈ M := Long.filter_in m.1 (m.1.product a k) r
      (i := fun _ => natZ 0) (fun _ => natZ_mem m.1 0) (fun _ _ _ => Iff.rfl)
    refine ⟨F,f,?_,?_⟩
    · intro x u y l h
      obtain ⟨e,p⟩ := pair_filterPairs.mp l
      exact isFunc_unique (word.mp (pair_mem_prod.mp e).1).2 p (pair_filterPairs.mp h).2
    intro y h
    have p := flat_mem m.1 k h
    exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,h⟩,
      pair_mem_prod.mpr ⟨natZ_in_omega 0,mem_singleton.mpr rfl⟩⟩⟩
  exact (z.chain j m.1 (low m.1 k d) a k).contra m.1 v d

end Bits
end
end V3Main
