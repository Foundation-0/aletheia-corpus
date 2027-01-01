import Erdos1183.WorldPrior

/-! Count all sites of all rows of the moment list, including
inactive ones. This is independent of any reached history. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
variable {Ξ Y ι : Type*} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K) (a : P.Prior J S L R ν Ξ Y ι)
variable {h l₀ : List (P.Item S L)}

def area (z : P.Item S L) := univ.image z.good.path.token
def ground (h : List (P.Item S L)) := priorScope (fun _ => area) h

theorem ground_subset (h : List (P.Item S L)) : ground h ⊆ S := by
  intro x hx
  obtain ⟨_,z,_,hz⟩ := prior_occurs hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  exact z.good.covers j

theorem needs (hz : z ∈ h) (j : Fin z.val.1.n) :
    z.val.1.point j ∈ ground h :=
  named (S := area) ⟨z,hz,mem_image_of_mem _ (mem_univ j)⟩

include v in
theorem ground_count (h : List (P.Item S L)) :
    (ground h).card ≤ h.length * (4*2^nextEpoch J) := by
  apply prior_size (S := area)
  intro z _
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fin]
  exact z.sizes.2.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (v.batch.opened _ z.member).le))

include v in
theorem rented (hh : h.length = moment g.1) :
    a.rate * (ground h).card ≤ Levy.seed g.1 := by
  have hb : ((ground h).card:ℝ) ≤ (moment g.1:ℝ) * (4*2^nextEpoch J) := by
    exact_mod_cast (hh ▸ v.ground_count h : (ground h).card ≤ moment g.1 * (4*2^nextEpoch J))
  have hd : (1:ℝ) ≤ Levy.depth g.1 := by unfold Levy.depth; exact_mod_cast (Nat.one_le_pow _ (2:ℕ) (by decide))
  refine (mul_le_mul_of_nonneg_left hb a.nn).trans ?_
  rw [mul_left_comm,Levy.seed]
  exact mul_le_mul_of_nonneg_left (a.light.trans hd) (Nat.cast_nonneg _)

end Station
end World
end
end Erdos1183
