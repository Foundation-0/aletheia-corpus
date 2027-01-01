import V3Invariant.Club
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
namespace Ramsey
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

def sectionAt (K F X : Z) := K.sep fun i=>insert i X ∈ F

/-- Reduce the arity by one, taking the measure in the last coordinate. -/
def reduce (M K U F : Z) := (TA.powers M K).sep fun X=>sectionAt K F X ∈ U

def good (K U F X : Z) := K.sep fun i=>insert i X ∈ F ↔ sectionAt K F X ∈ U

def row (M K U F b : Z) := K.sep fun i =>
  ∀ X ∈ TA.powers M (insert b b), i ∈ good K U F X

def diagonal (M K U F : Z) := K.sep fun i=>∀ b ∈ i, i ∈ row M K U F b

theorem reduce_fn (m : ModelsZF M) (k : K ∈ M) (u : U ∈ M) :
    Fn M (reduce M K U) := by
  unfold reduce sectionAt
  uniform

theorem good_mem (m : ModelsZF M) (k : K ∈ M) (u : OrdNormal M K U)
    (f : F ∈ M) (x : X ∈ M) : good K U F X ∈ U := by
  have e : sectionAt K F X ∈ TA.powers M K := by
    unfold sectionAt
    exact mem_powers.mpr ⟨Rel.sep m k (by uniform),sep_subset⟩
  by_cases h : sectionAt K F X ∈ U
  · have eq : good K U F X = sectionAt K F X := by
      ext i
      simp only [good,mem_sep,iff_true_intro h,iff_true]
      rw [sectionAt,mem_sep]
    rwa [eq]
  have eq : good K U F X = K \ sectionAt K F X := by
    ext i
    rw [good,mem_sep,mem_sdiff]
    apply and_congr_right
    intro a
    rw [iff_false_intro h,iff_false,sectionAt,mem_sep,and_iff_right a]
  rw [eq]
  exact (u.decides _ e).resolve_left h

theorem row_fn (m : ModelsZF M) (k : K ∈ M) (u : U ∈ M) (f : F ∈ M) :
    Fn M (row M K U F) := by
  unfold row good sectionAt
  uniform

theorem diagonal_fn (m : ModelsZF M) (k : K ∈ M) (u : U ∈ M) :
    Fn M (diagonal M K U) := by
  unfold diagonal row good sectionAt
  uniform

theorem row_mem (m : ModelsZF M) (k : Application.Inaccessible M κ)
    (u : OrdNormal M Λ U) (f : F ∈ M) (b : x ∈ Λ) : row M Λ U F x ∈ U := by
  have z := k.cardinal.1
  have r := u.internal
  have e := m.trans _ z b
  have p := (row_fn m z r f).val e
  obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp b
  have lim := k.cardinal.limit m k.uncountable.le
  obtain ⟨α,a,G,g,s,t⟩ := k.ranks _ (lim.succ_lt (lim.succ_lt l))
  let y := fun i => good Λ U F (ev G i)
  have gy : Fn M y := by unfold y good sectionAt; uniform
  have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr a
  obtain ⟨D,d,q⟩ := u.complete_below m (isOrdinal_toZFSet _) _ v _
    (graph_mem m (m.trans _ z v) gy) (graph_fn (fun i j=>
      good_mem m z u f (rankIn_iff.mp (value s j)).1))
  apply u.upward _ d _ (mem_powers.mpr ⟨p,sep_subset⟩)
  intro i j
  refine mem_sep.mpr ⟨(u.parts d).2 j,?_⟩
  intro X h
  obtain ⟨c,w⟩ := mem_powers.mp h
  rw [← Ordinal.toZFSet_add_one] at w
  have z' := (rank_mono w).trans_eq (Ordinal.rank_toZFSet _)
  obtain ⟨l,t',b'⟩ := t _ (rankIn_iff.mpr ⟨c,z'.trans_lt (Order.lt_succ _)⟩)
  rw [← ev_eq (isFunc_unique s) b']
  exact q _ t' _ (pair_graphOn.mpr ⟨t',rfl⟩) j

theorem diagonal_mem (m : ModelsZF M) (k : Application.Inaccessible M κ)
    (u : OrdNormal M Λ U) (f : F ∈ M) : diagonal M Λ U F ∈ U := by
  have e := graph_mem m k.cardinal.1 (row_fn m k.cardinal.1 u.internal f)
  have d := u.diagonal _ e (graph_fn (fun _ b=>row_mem m k u f b))
  apply u.upward _ d _ (mem_powers.mpr ⟨(diagonal_fn m k.cardinal.1 u.internal).val f,sep_subset⟩)
  intro x h
  obtain ⟨a,b⟩ := mem_sep.mp h
  refine mem_sep.mpr ⟨a,?_⟩
  intro i j
  obtain ⟨A,_,t,g⟩ := b i j
  rwa [← (pair_graphOn.mp t).2]

end Ramsey
end
end V3Invariant
