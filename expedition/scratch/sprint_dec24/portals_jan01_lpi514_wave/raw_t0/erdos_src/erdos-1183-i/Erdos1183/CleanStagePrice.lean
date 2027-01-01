import Erdos1183.CleanSlabAnchor

/-!
Upper comparison after the supermask stage. The first-conditioned
column product only needs comparison on the surviving old histories.
A read map may select its queried columns using old data.
-/
namespace Erdos1183.Near.Stage
open Finset Law
open scoped Classical
noncomputable section

variable {ι τ Ω β γ : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)] [Fintype Ω]
    {μ ν : Law Ω} {S : Ω → Stage τ ι κ} {G : Set Ω}
    {δ a c d : ℝ} {v : ℕ} {ρ : Law (Ω × (∀ i, κ i))}
    {π : Ω → β} {σ : Ω × (∀ i, κ i) → γ}
    {T : Ω → Law (∀ i, κ i)}

theorem Result.cut_old (h : Result μ S G δ a ρ) (f : Ω × (∀ i, κ i) → ℝ) :
    ρ.E (fun z => if z.1 ∈ G then f z else 0) = ρ.E f := by
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rcases (ρ.nonneg (x,y)).eq_or_lt with hz|hp
  · simp [← hz]
  simp [(h.1 x y hp).2.1]

theorem Result.upper (h : Result μ S G δ a ρ)
    (ha : 0 < a) (hd : 0 ≤ d) (hold : Dominates μ ν G π c)
    (hr : ∀ x ∈ G, ∃ I : Finset ι, I.card ≤ v ∧ Reads I (fun y => σ (x,y)))
    (hc : ∀ x ∈ G, Dominates (product (S x).law) (T x) Set.univ (fun y => σ (x,y)) d)
    (hs : ∀ f, Sees σ f → Sees π (fun x => (T x).E (fun y => f (x,y)))) :
    Dominates ρ (ν.step T) Set.univ σ (Real.exp (δ*v)/a * (d*c)) := by
  intro f hsee hn
  let b := fun x => (T x).E (fun y => f (x,y))
  let f' := fun z : Ω × (∀ i, κ i) => if z.1 ∈ G then f z else 0
  have ht : a * ρ.E f' ≤ Real.exp (δ*v) *
      μ.E (fun x => (product (S x).law).E (fun y => f' (x,y))) := by
    refine h.2 v f' (fun z => by unfold f'; split; exact hn _; exact le_rfl) ?_
    intro x hx
    obtain ⟨I,hi,he⟩ := hr x hx
    refine ⟨I,hi,?_⟩
    intro y y' heq
    simpa only [f',hx,ite_true] using hsee _ _ (he y y' heq)
  have hc' : μ.E (fun x => (product (S x).law).E (fun y => f' (x,y))) ≤
      d * μ.E (cut G b) := by
    rw [← Law.E_mul]
    apply μ.E_mono
    intro x
    by_cases hx : x ∈ G
    · have hh := hc x hx (fun y => f (x,y)) (fun _ _ he => hsee _ _ he) (fun _ => hn _)
      simpa only [f',hx,ite_true,cut_univ,cut,b] using hh
    simp [f',hx,cut]
  have hp := hold b (hs f hsee) (fun _ => (T _).E_nn (fun _ => hn _))
  have hf : ρ.E f' = ρ.E f := h.cut_old f
  rw [hf] at ht
  rw [cut_univ,E_step,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ ha,mul_comm (ρ.E f),mul_assoc,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left
    (hc'.trans (mul_le_mul_of_nonneg_left hp hd)) (Real.exp_pos _).le)

end
end Erdos1183.Near.Stage
