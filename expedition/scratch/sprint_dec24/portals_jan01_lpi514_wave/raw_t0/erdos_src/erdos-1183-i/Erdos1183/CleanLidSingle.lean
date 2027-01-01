import Erdos1183.WorldLedger

/-!
One supermask at a specified site costs at most twice its nominal
rate in any physical reference account. This estimate is uniform
in the old labels, the number of groups and the terminal day.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {A B D U V x u : ℕ}
    {Ω : Type} [Fintype Ω] {R : Ω → Record} {μ : Law Ω}
    {Ξ Y ι : Type} [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

def maskEvent (R : Ω → Record) (x u : ℕ) := {a | (R a).super u x = true}

theorem one_ref (w : Presentation P S A B D U V R Ξ Y ι)
    (hx : x ∈ S) (hu : B ≤ u) (hv : u < V) :
    w.source.law.P (maskEvent R x (epoch P.B u)) ≤ 2*Zrate (epoch P.B u) := by
  let q := w.pins.cost x u
  let A₀ := w.pins.hit x u
  let r := Zrate (epoch P.B u)
  rw [Law.P,source_E]
  refine le_trans ?_ (w.source.outside.E_const (2*r)).le
  apply E_mono
  intro ξ
  have hp : 0 < q := (w.reserved ξ).pos x u
  have hh : (w.source.old ξ).P A₀ ≤ 2*q := by
    have he := (w.reserved ξ).selected {x} (singleton_subset_iff.mpr hx)
      (by simp) (fun _ => u) (fun _ _ => ⟨hu,hv⟩)
    simpa [A₀,q] using he
  have he : 0 ≤ r/q := div_nonneg (Zrate_pos _).le hp.le
  refine (E_mono _ (g := fun y => r/q * ind A₀ y) ?_).trans ?_
  · intro y
    let b := w.source.bank ξ y
    have ht (f : ι → Bool) :
        w.source.decode ξ y f ∈ maskEvent R x (epoch P.B u) ↔
        y ∈ A₀ ∧ f ∈ passes (w.pins.bits u x) := by
      change ((R ∘ w.source.decode ξ y) f).super _ _ = true ↔ _
      rw [(w.decoded ξ y).cover f u hu hv x hx,Pins.admits,decide_eq_true_eq]
    by_cases hy : y ∈ A₀
    · rw [ind_of_mem hy,mul_one]
      have hp' : (∏ k ∈ w.pins.bits u x, (b k).1) ≤ r/q :=
        (le_div_iff₀ hp).mpr ((w.decoded ξ y).price _ hu hv _ hx).le
      refine le_trans ?_ hp'
      rw [← b.passes_price]
      exact (E_congr _ (fun f => by simp only [ind,cut,ht f,hy,true_and])).le
    rw [ind_of_notMem hy,mul_zero]
    exact le_trans (E_congr _ (g := fun _ => 0)
      (fun f => ind_of_notMem (fun hf => hy ((ht f).mp hf).1))).le (E_const ..).le
  rw [E_mul]
  refine (mul_le_mul_of_nonneg_left hh he).trans_eq ?_
  rw [mul_left_comm,div_mul_cancel₀ _ hp.ne']

theorem one_model {c : ℝ} (m : P.Model S A B D U V R μ c)
    (hx : x ∈ S) (hu : B ≤ u) (hv : u < V) :
    μ.P (maskEvent R x (epoch P.B u)) ≤ Real.exp c * (2*Zrate (epoch P.B u)) := by
  let E := maskEvent R x (epoch P.B u)
  have hs : Sees (fun a => Record.view {x} (R a)) (ind E) := by
    intro a b he
    have hw := Record.Same.cover (Record.view_iff.mp he x (mem_singleton_self _)) (epoch P.B u)
    simp only [ind,cut,E,maskEvent,Set.mem_ofPred_eq,hw]
  have hh := m.against.sites (singleton_subset_iff.mpr hx) _ hs (ind_nn _)
  rw [cut_univ,card_singleton,Nat.cast_one,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (one_ref m.display hx hu hv) (Real.exp_pos _).le)

end
end Erdos1183.World.Lid
