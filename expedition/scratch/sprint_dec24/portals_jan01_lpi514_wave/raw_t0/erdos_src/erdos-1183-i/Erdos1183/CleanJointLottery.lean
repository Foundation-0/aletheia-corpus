import Erdos1183.WorldRetoss

/-!
Each resampled site has its own eligibility condition. If success
determines the bit at every eligible site, a rectangle prices the
conditional event even when the required values have no explicit
formula.
-/
namespace Erdos1183.World.Scan
open Finset Law Near
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b : Bank ι}
    {H : Finset ℕ} {key : ℕ → ι} {E : Set (ι → Bool)}

theorem active_lottery (hk : Set.InjOn key ↑H)
    (hb : ∀ x ∈ H, (b (key x)).1 ≤ 1/2) (M : ℕ → Set (ι → Bool))
    (h : ∀ f, ∀ g ∈ sectionAt E (H.image key) f, ∀ g' ∈ sectionAt E (H.image key) f,
      ∀ x ∈ H, f ∈ M x → g (key x) = g' (key x)) :
    b.law.P E ≤ b.law.E (fun f => ∏ x ∈ H, (1 - (b (key x)).1 * ind (M x) f)) := by
  rw [Law.P,Bank.law,resample _ (H.image key)]
  apply E_mono
  intro f
  let X := sectionAt E (H.image key) f
  have hw : ∃ w : ι → Bool, ∀ g ∈ X, ∀ x ∈ H, f ∈ M x → g (key x) = w (key x) := by
    by_cases he : X.Nonempty
    · obtain ⟨w,hw⟩ := he
      exact ⟨w,fun g hg => h f g hg w hw⟩
    exact ⟨f,fun g hg => False.elim (he ⟨g,hg⟩)⟩
  obtain ⟨w,hw⟩ := hw
  let C := fun x => {g : ι → Bool | f ∈ M x → g (key x) = w (key x)}
  have hd : Separate H (fun x => {key x}) :=
    fun _ hx _ hy hn => disjoint_singleton.mpr (fun e => hn (hk hx hy e))
  have hr : ∀ x ∈ H, Reads (κ := fun _ : ι => Bool) {key x} (ind (C x)) := by
    intro x _
    apply readInd
    intro g g' he
    change (f ∈ M x → g (key x) = _) = (f ∈ M x → g' (key x) = _)
    rw [he _ (mem_singleton_self _)]
  refine (b.law.P_mono (A := X) (B := {g | ∀ x ∈ H, g ∈ C x}) hw).trans ?_
  rw [Law.P,← funext (ind_all H C),Bank.law,factors _ hr hd]
  change (∏ x ∈ H, b.law.P (C x)) ≤ _
  apply prod_le_prod₀ (fun _ _ => b.law.P_nn _)
  intro x hx
  by_cases hm : f ∈ M x
  · rw [ind_of_mem hm,mul_one]
    have hs : C x ⊆ ask (key x) (w (key x)) := fun _ he => he hm
    refine (b.law.P_mono hs).trans ?_
    rw [b.asks]
    split <;> linarith only [hb x hx]
  rw [ind_of_notMem hm,mul_zero,sub_zero]
  exact b.law.P_le _

end
end Erdos1183.World.Scan
