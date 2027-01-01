import Erdos1183.WorldMenu

/-! Simultaneous auxiliary assignment at a complete physical
band. No growth, reach, slope, incidence or menu hypotheses remain. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket

def request (P : World) (S : Finset ℕ) (i : ℕ) (w : ℕ → Bool) :=
  P.book.post P.top (back i) i (pad i) (X P) Y times (P.keys S i) (aim i w)

def protects (P : World) (S : Finset ℕ) (i : ℕ) (w : ℕ → Bool)
    (y : P.Signs S i → Bool) :=
  ∀ z ∈ P.heavy S i, y ∉ (P.request S i w z).bad (Kit.defect i) (Kit.damage i)

theorem sign_draw {w : ℕ → Bool} (hw : P.BeforeSign S i w) (hi : P.B < i)
    (ht : border i ≤ P.top) :
    ∃ μ : Law (P.Signs S i → Bool), (∀ y, 0 < μ.mass y → P.protects S i w y) ∧
      Law.Priced μ (fair _).law (1/2^stretch i) := by
  have v := P.ready i hi
  rcases (P.heavy S i).eq_empty_or_nonempty with he|hn
  · refine ⟨(fair _).law,fun y _ z hz => False.elim (by simp [he] at hz),?_⟩
    intro q f _ hf
    exact le_mul_of_one_le_left ((fair _).law.E_nn hf)
      (Real.one_le_exp_iff.mpr (by positivity))
  exact v.billing.assign (heavy_mark hn) (v.exact i (horizon_ge _))
    (v.heights i (by omega) (horizon_ge _)) (P.posting hi ht)
    (fair _) (fun _ _ _ _ => rfl) v.earlier (hw.menu hi)

theorem protects.errors {w : ℕ → Bool} {y : P.Signs S i → Bool} (h : P.protects S i w y)
    {r : Ray} (hi : r.i = i) (hr : r.Fits P S) (hd : r.Deficient P)
    {c : Cut} (hc : c ∈ cuts r.n) (f : P.book.Alphabet P.top (back i) → Bool) :
    Kit.damage i < ((r.witness P).filter fun j =>
      y (Ray.letter P S i r j) ≠ (aim i w (r,c) j ^^ f (Ray.main P i r j))).card := by
  subst i
  have hz : (r,c) ∈ P.heavy S r.i := mem_heavy.mpr ⟨⟨rfl,hr,hc⟩,hd⟩
  exact lt_of_not_ge fun hl => h _ hz ⟨f,hl⟩
end World
end
end Erdos1183
