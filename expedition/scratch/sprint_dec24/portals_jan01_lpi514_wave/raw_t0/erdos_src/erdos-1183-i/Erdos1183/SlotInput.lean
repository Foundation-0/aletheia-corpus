import Erdos1183.VectorPreserve

/-! The metric data of one isolated high digit, in the format required by
the terminal-width and equal-rank arguments. -/
namespace Erdos1183.Terminal.Correction
open Finset
open scoped Classical
noncomputable section

variable {S : Finset ℕ} {k N : ℕ} {f g : ℕ → ℤ} {x y : ℕ} {c : ℕ → Fin k → ℤ}
    {M W : ℤ} {Q : Quad} {P : Correction S k N}

open Erdos1183.Row Erdos1183.Slot Erdos1183.Metric
variable {m D : ℕ} {p : Fin m → ℕ} {b : Choice p} {L B E : ℤ}


namespace View
variable (V : View S c D g b L E) (P : Correction S k N)


def list := dotList S (P.apply c) (P.apply V.v)

theorem slot_input (I : Isolated S c N D (radix p) g)
    (hc : Preserves S (P.apply c)) (hi : Function.Injective p)
    (hs : ∀ i, 4*(N:ℤ)*L < (p i:ℤ)) :
    SlotInput P (P.apply c) (radix p) g (P.apply V.v) (V.list P) where
  vectors := V.vector_preserves P (I.preserves P hc) hs
  difference x hx y hy _ := V.difference P hi I.digit x hx y hy
  dots Q hq h1 h2 h3 := mem_image.mpr ⟨Q,mem_corners.mpr ⟨hq,h1,h2,h3⟩,rfl⟩

def bound (N : ℕ) (E : ℤ) (K : ℕ) :=
  (K*(2*((N:ℤ)*(E+1)).toNat+1))^4

theorem card {K : ℕ} {q H : ℤ} (hn : S.Nonempty)
    (I : Isolated S c N D (radix p) g) (hc : Preserves S (P.apply c))
    (h : Rounding p q H (2*(N:ℤ)*L) N (N*(E+1)) B)
    (ht : Few S (fun x => joint b L B (level D x)) K) :
    (V.list P).card ≤ bound N E K := by
  obtain ⟨x,hx⟩ := hn
  have hd : |(P.d:ℤ)| ≤ N := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast P.d_le hx
  have he := V.epos
  exact h.card hd (by positivity) (V.residual_bound P) (V.increments P) ht
    (fun _ hq hs => V.charted P (I.preserves P hc) hq hs)

theorem height (hl : 0 ≤ L) {n : ℤ} (hn : n ∈ V.list P) :
    n.natAbs ≤ m*(2*N*L.toNat)^2 := by
  have h := Metric.height (V.increments P) hn
  have ht : (n.natAbs:ℤ) ≤ (↑(m*(2*N*L.toNat)^2:ℕ):ℤ) := by
    push_cast
    rwa [Int.toNat_of_nonneg hl]
  exact_mod_cast ht

end View
end
end Erdos1183.Terminal.Correction
