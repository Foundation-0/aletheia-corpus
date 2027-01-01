import Erdos1183.WorldPatch
import Erdos1183.WorldProduct

/-! A transversal of epoch and site keys restricts to one transversal in each
child. Their old-hit bounds multiply with no extra overlap factor. -/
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
namespace Partition
variable (a : P.Partition S b K) {k' : K}
variable {ι Y : K → Type} (p : ∀ k, Pins (ι k) (Y k))
theorem contained (I : Finset ℕ) (k : K) : a.portion I k ⊆ I := filter_subset _ _

variable [Fintype K] [DecidableEq K] [∀ k, Fintype (Y k)] {μ : ∀ k, Law (Y k)}

theorem reserved_rich (h : ∀ k, (p k).Reserved P (a.part k) B V (μ k))
    (u : ℕ) (hu : B ≤ u) (hv : u < V) (I : Finset ℕ) (hi : I ⊆ S)
    (hin : Set.InjOn (P.phase.name u 0) ↑I)
    (q : ℝ) (hq : 0 ≤ q) (hm : q ≤ Zrate (epoch P.B u)) :
    (product μ).E (fun y => ∏ x ∈ I, (1 - q / (a.patch p).cost x u * ind ((a.patch p).hit x u) y)) ≤
      Real.exp (-(q / 2) * I.card) := by
  let f := fun k (y : Y k) => ∏ x ∈ a.portion I k,
    (1 - q / (p k).cost x u * ind ((p k).hit x u) y)
  have he (y : ∀ k, Y k) :
      (∏ x ∈ I, (1 - q / (a.patch p).cost x u * ind ((a.patch p).hit x u) y)) =
        ∏ k, f k (y k) := by
    rw [← prod_fiberwise_of_maps_to (s := I) (g := a.atSite)
      (t := univ) (fun _ _ => mem_univ _)
      (fun x => 1 - q / (a.patch p).cost x u * ind ((a.patch p).hit x u) y)]
    apply prod_congr rfl
    intro k _
    apply prod_congr
    · ext x
      simp [portion]
    intro x hx
    have hy := a.project hi k (show x ∈ a.portion I k from by simpa [portion] using hx)
    simp only [a.patch_cost p hy,ind,cut,a.patch_hit p hy y]
  rw [show (fun y => ∏ x ∈ I, (1 - q / (a.patch p).cost x u * ind ((a.patch p).hit x u) y)) =
        (fun y => ∏ k, f k (y k)) from funext he,
    E_prod μ univ f,← a.prices I (-(q / 2))]
  apply prod_le_prod₀
  · intro k _
    apply E_nn
    intro y
    apply prod_nonneg
    intro x hx
    have hp := (h k).pos x u
    have hc := hm.trans ((h k).floor _ hu hv _ (a.project hi k hx))
    exact sub_nonneg.mpr ((mul_le_of_le_one_right (div_nonneg hq hp.le)
      (ind_le _ _)).trans ((div_le_one hp).mpr hc))
  intro k _
  exact (h k).rich _ hu hv _ (a.project hi k)
    (hin.mono (coe_subset.mpr (a.contained I k))) _ hq hm

theorem reserved (h : ∀ k, (p k).Reserved P (a.part k) B V (μ k)) :
    (a.patch p).Reserved P S B V (product μ) := by
  refine ⟨fun x u => (h (a.atSite x)).pos x u,?_,a.reserved_rich p h,
    fun _ hu hv _ hx => (h _).floor _ hu hv _ (a.intro_site hx)⟩
  intro I hi f hf hin
  let E := fun k => {y | ∀ x ∈ a.portion I k, y ∈ (p k).hit x (f x)}
  have hs : {y | ∀ x ∈ I, y ∈ (a.patch p).hit x (f x)} ⊆
      {y | ∀ k ∈ univ, y k ∈ E k} := by
    intro y hy k _ x hx
    exact (a.patch_hit p (a.project hi k hx) y).mp (hy _ (a.contained I k hx))
  refine ((product μ).P_mono hs).trans ?_
  have he : ind {y | ∀ k ∈ univ, y k ∈ E k} =
      fun y : ∀ k, Y k => ∏ k, ind (E k) (y k) := by
    funext y
    have hv := ind_all univ (fun k => {y : ∀ k, Y k | y k ∈ E k}) y
    simpa only [ind,cut,Set.mem_ofPred_eq] using hv.symm
  rw [Law.P,he,E_prod μ univ (fun k => ind (E k))]
  rw [← prod_fiberwise_of_maps_to (s := I) (g := a.atSite)
    (t := univ) (fun _ _ => mem_univ _) (fun x => 2*(a.patch p).cost x (f x))]
  apply prod_le_prod₀ (fun k _ => (μ k).P_nn _)
  intro k _
  have hc : a.portion I k ⊆ I := a.contained I k
  refine ((h k).precise _ (a.project hi k) f
    (fun x hx => hf _ (hc hx)) (hin.mono (coe_subset.mpr hc))).trans_eq (prod_congr ?_ ?_)
  · ext x
    simp [portion]
  intro x hx
  rw [a.patch_cost p (a.project hi k (by simpa [portion] using hx))]

end Partition
end World
end
end Erdos1183
