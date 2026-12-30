module

public import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.StairFunctions
public import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.FiniteChainBlocks

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R}
open HCone

private theorem bddBelow_ray (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem comparable_of_cases {L : Type*} [RkLat L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace FChain
variable (C : M.FChain) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem product_grFil_self (x : M.F) : ip (C.grFil x) (C.grFil V) = ip x V :=
  C.product_grFil_of_comparable x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem iInf_ray_le_of_within {x : M.F} {A : ℝ≥0} (hx : Fil.Within x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.grFil x) (C.grFil y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (Fil.iInf_ray_le_stair (Finset.univ.image g) (2 * A) V x y).trans ?_
  have hZ := fun j a => comparable_of_cases (hg j)
    (Fil.comp_step_comparable (Fil.lev_stair (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => comparable_of_cases (hg j)
    (Fil.box_stair_comparable _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize Fil.comp _ (Fil.lev_stair (Finset.univ.image g) (2 * A)) V = Z at hZ hX ⊢
  have iso : dist (C.grFil (y ⊞₂ Z)) (C.grFil (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    Fil.dist_mapVal_of_inner _ _ _ (C.product_grFil_of_comparable _ hX)
  have box : ∀ z, C.grFil (z ⊞₂ Z) = C.grFil z ⊞₂ C.grFil Z := fun z =>
    C.degen.fil_box (C.product_grFil_of_comparable z hZ)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using dist_box _ (C.grFil Z) _ (C.grFil Z)

theorem iInf_ray_le (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.grFil x) (C.grFil y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.grFil x) (C.grFil y) + 2 * dist x (x.clip n)) atTop
      (𝓝 (dist (C.grFil x) (C.grFil y))) := by
    simpa using ((Fil.tendsto_dist_clip x).const_mul 2).const_add (dist (C.grFil x) (C.grFil y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := iInf_ray_le_of_within C hC (Fil.within_clip_self x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.clip n) ≤
      ⨅ t : ℝ≥0, dist (x.clip n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := dist_box x (t • V) (x.clip n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (bddBelow_ray V x y) t, dist_triangle (x ⊞₂ t • V) (x.clip n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.grFil x) (C.grFil (x.clip n)) ≤ dist x (x.clip n) := by
    simpa [FChain.degen_fil] using C.degen.fil_lip.dist_le_mul x (x.clip n)
  linarith [dist_triangle_left (C.grFil (x.clip n)) (C.grFil y) (C.grFil x)]
end FChain

theorem exists_chain_levels {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.FChain) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.grFil W = C.levelF v := by
  obtain ⟨n, β, mono, top, eq⟩ := Fil.exists_chain_of_finite hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    FChain.grFil_eq_levelF _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem exists_chain_levelF_near (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.FChain) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.grFil V) (C.levelF v) < ε := by
  obtain ⟨W, fin, steps, near⟩ := V.exists_finite_steps hε
  obtain ⟨C, v, hC, e⟩ := exists_chain_levels fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [FChain.degen_fil] using C.degen.fil_lip.dist_le_mul V W) near
end FiniteLengthSystem

end AbcFoundations
