import Erdos1183.WorldGround
import Erdos1183.WorldFrozen
import Erdos1183.CleanLidReport

/-! An upper comparison on deterministic site observations gives
all prior reports of the opening grid, with a common source. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B : ℕ} {α β : Type*} [Fintype α] {R : α → Record} {μ ν ρ : Law α} {c : ℝ}
variable {Ξ : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {a : Source α Ξ Y ι}

namespace Batch
variable (batch : P.Batch J S L)
include batch

theorem price_sites (h : List (P.Item S L)) (hh : h.length = moment J)
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1) :
    c * (Station.ground h).card ≤ Levy.seed J := by
  have hr : (Station.ground h).card ≤ h.length * (4*2^nextEpoch J) := by
    apply prior_size (S := Station.area)
    intro z _
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fin]
    exact z.sizes.2.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (batch.opened _ z.member).le))
  rw [hh] at hr
  have h₁ : ((Station.ground h).card:ℝ) ≤ (moment J:ℝ)*(4*2^nextEpoch J) := by exact_mod_cast hr
  have h₂ : (1:ℝ) ≤ Levy.depth J := by
    unfold Levy.depth
    exact_mod_cast (Nat.one_le_pow _ (2:ℕ) (by decide))
  refine (mul_le_mul_of_nonneg_left h₁ hn).trans ?_
  rw [mul_left_comm,Levy.seed]
  exact mul_le_mul_of_nonneg_left (hp.trans h₂) (Nat.cast_nonneg _)

theorem entrance (ha : P.Against S A B R μ a.law c)
    (hn : 0 ≤ c) (hp : c * (4*2^nextEpoch J) ≤ 1)
    (hs : ∀ ξ y, ∃ d : Strip P S (Lid.newBands L J) ι,
      d.Realizes (R ∘ a.decode ξ y) (a.bank ξ y))
    (h : List (Lid.Sample P S L J)) (hh : h.length = moment J) :
    Nonempty (Lid.Prior P S L J R μ h Record.View Ξ Y ι) := by
  let rows := h.map (fun q => q.row)
  have h₁ : rows.length = moment J := (List.length_map ..).trans hh
  refine ⟨⟨a,fun x => Record.view (Station.ground rows) (R x),
    (ha.sites (Station.ground_subset rows)).bound
      (Real.exp_le_exp.mpr (batch.price_sites rows h₁ hn hp)),?_,hs⟩⟩
  intro z hz x y he j
  have hm : z.row ∈ rows := List.mem_map.mpr ⟨z,hz,rfl⟩
  exact Record.Same.input (Record.view_iff.mp he _ (Station.needs hm j)) _ _
end Batch
end World
end
end Erdos1183
