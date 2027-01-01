import Erdos1183.TerminalPruneSites

/-! A single finite support estimate on prescribed sites gives the
joint pruned bound even when the offset choices are adaptive. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {β γ Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {G : ℤ → β} {W : ℤ → γ} {P : Finset ℤ} {V A : Finset ℕ}
variable {R : Finset ι} {Y : ℕ → ι → Finset ℕ} {X Z : Ω → Finset ℕ}
variable {q g w s r : ℕ} {d b : ℝ}

def Quote (μ : Law Ω) (B : Set Ω) (X : Ω → Finset ℕ) (G : ℤ → β) (W : ℤ → γ)
    (A : Finset ℕ) (s g w : ℕ) (b : ℝ) :=
  ∀ T, ReadSize G W A s g w T → μ.P {ω | ω ∈ B ∧ T ⊆ X ω} ≤ b

def Realizes (G : ℤ → β) (W : ℤ → γ) (A : Finset ℕ) (s g w : ℕ)
    (P : Finset ℤ) (Y : ℕ → ι → Finset ℕ) (X : Ω → Finset ℕ) (ω : Ω) (j : ℕ) (u : ι) :=
  Covered P j (Y j u) ∧ ReadSize G W A s g w (Y j u) ∧ Y j u ⊆ X ω

theorem Quote.menu (h : Quote μ B X G W A (q*s) (q*g) (q*w) (b^q))
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hb : 0 ≤ b)
    (he : ∀ ω ∈ B, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g w P Y X ω j u)
    {t : Fin q → ℕ} (ht : t ∈ records (offsetKeys G P) V q) :
    μ.P {ω | ω ∈ B ∧ ∀ i, t i ∈ Z ω} ≤ ((R.card:ℝ)*b)^q := by
  refine menu_probability R (fun ω i => Realizes G W A s g w P Y X ω (t i))
    (fun ω hω i => he ω hω.1 _ (hω.2 i)) ?_
  intro u _
  let T (i : Fin q) := Y (t i) (u i)
  let E := {ω | (ω ∈ B ∧ ∀ i, t i ∈ Z ω) ∧
    ∀ i, Realizes G W A s g w P Y X ω (t i) (u i)}
  by_cases hh : E.Nonempty
  · obtain ⟨ω,hω⟩ := hh
    have hT := ReadSize.join (Y := T) hr (mem_records.mp ht).2
      (fun i => (hω.2 i).1) (fun i => (hω.2 i).2.1)
    refine (μ.P_mono ?_).trans (h _ hT)
    exact fun x hx => ⟨hx.1.1,biUnion_subset.mpr fun i _ => (hx.2 i).2.2⟩
  have hz : μ.P E ≤ 0 := by
    unfold Law.P
    refine (μ.E_mono (g := fun _ => 0) ?_).trans_eq (μ.E_const 0)
    exact fun ω => (ind_of_notMem (show ω ∉ E from fun h => hh ⟨ω,h⟩)).le
  exact hz.trans (pow_nonneg hb _)

theorem Quote.pruned (h : Quote μ B X G W A (q*s) (q*g) (q*w) (b^q))
    (hr : ∀ x y : ℕ, W x = W y → G x = G y) (hb : 0 ≤ b)
    (he : ∀ ω ∈ B, ∀ j ∈ Z ω, ∃ u ∈ R, Realizes G W A s g w P Y X ω j u)
    (hc : ∀ x ∈ V, (V.filter fun y =>
      ¬ Disjoint (offsetKeys G P y) (offsetKeys G P x)).card ≤ r)
    (hd : 0 < d) (hv : 2*((V.card:ℝ)*((R.card:ℝ)*b)) ≤ d)
    (hx : ∀ ω ∈ B, Z ω ⊆ V ∧ d+↑(q*r) ≤ ((Z ω).card:ℝ)) :
    μ.P B * 2^q ≤ 1 :=
  pruned_half hc hd (by positivity) hv hx (fun _ ht => h.menu hr hb he ht)

end
end Erdos1183.Terminal.Run
