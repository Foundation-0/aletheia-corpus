import Erdos1183.Travel

/-! The threshold for counting all starts producing a prescribed
main collision, including both rounded displacements. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {D A A' N H F W : ℤ} {T : Finset ℤ} {P : ℕ}

def WideDrift (P : ℕ) (F W g : ℤ) := ∃ d : ℤ,
  (d : ZMod P) = (F : ZMod P)*g ∧ |d| ≤ W ∧ 2*(P : ℤ) ≤ |g| * |d|

theorem drift_all (hp : 0 < P) (hn : 0 ≤ N) (hh : 0 ≤ H)
    (hD : 0 < D) (hw' : 0 ≤ W) (hw : W ≤ (P : ℤ))
    (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (hoff : |A'-A| ≤ H*N)
    (hd : ∀ x ∈ T, WideDrift P F W (travel D A A' x))
    (hr : ∀ x ∈ T, |delta P (F*((x+A')/D)^2) (F*((x+A)/D)^2)| ≤ W) :
    (T.card : ℤ)*(P:ℤ) ≤ (16+56*H)*N*W := by
  have h1 : (T.card : ℤ)*(P:ℤ) ≤ ((T.image (travel D A A')).card : ℤ)*((8+28*H)*N*W) := by
      apply fiber_count (travel D A A')
      intro g hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      obtain ⟨d,he,hd',hwid⟩ := hd x hx
      have hl := travel_length hD hoff hwid (hd'.trans hw)
      apply drift_count (A := A) hp hn he hd' hD hw _ _ hh hl
      · exact fun a ha b hb => hspan a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
      · intro a ha
        obtain ⟨ha,ha'⟩ := mem_filter.mp ha
        rw [← ha',travel_eq]
        exact hr a ha
  have h2 : ((T.image (travel D A A')).card : ℤ) ≤ 2 := by
      exact_mod_cast travel_count hD A A' T
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
end
end Erdos1183.Row
