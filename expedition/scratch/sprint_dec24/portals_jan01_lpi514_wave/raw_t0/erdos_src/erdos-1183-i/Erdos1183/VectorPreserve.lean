import Erdos1183.DigitView

/-! The projected residue vector is a valuation on rank supports. -/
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


theorem component (x : ℕ) (hx : x ∈ S) (i : Fin m) :
    |P.apply V.v x i| ≤ (N:ℤ)*L := by
  rw [← at_coord]
  exact P.bounded (f := fun y => V.v y i) (fun y hy => V.small y hy i) x hx

theorem increments (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (i : Fin m) :
    |P.apply V.v x i - P.apply V.v y i| ≤ 2*(N:ℤ)*L := by
  exact (abs_sub _ _).trans (by linarith only [V.component P x hx i,V.component P y hy i])

theorem vector_preserves (hg : Preserves S (P.apply g))
    (hs : ∀ i, 4*(N:ℤ)*L < (p i:ℤ)) : Preserves S (P.apply V.v) := by
  intro Q hq
  funext i
  let f := fun x => P.apply V.v x i
  have hu := eval_bound (f := f) hq (fun x hx => V.component P x hx i)
  have hh : |Q.eval f| < (p i:ℤ) := hu.trans_lt (by rw [← mul_assoc]; exact hs i)
  change Q.eval f = 0
  apply cast_zero_small (P := p i) _ hh
  have : NeZero (p i) := ⟨(V.prime i).ne_zero⟩
  have hr (x : ℕ) (hx : x ∈ S) :
      (f x : ZMod (p i)) = (amp b i : ZMod (p i))*↑(P.apply g x : ℤ) := by
    unfold f
    rw [V.corrected_repr P x hx i,coord,amp]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [eval_scaled (g := P.apply g) hq hr,hg Q hq,Int.cast_zero,mul_zero]

theorem difference (hi : Function.Injective p)
    (hb : ∀ x ∈ S, |g x| ≤ (radix p : ℤ))
    (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S)
    (hh : P.apply V.v x = P.apply V.v y) :
    ∃ u : ℤ, u.natAbs ≤ 2*N ∧ P.apply g x-P.apply g y = u*(radix p : ℤ) := by
  have h : Represents b (P.apply V.v x-P.apply V.v y) (P.apply g x-P.apply g y) :=
    rep_sub (V.corrected_repr P x hx) (V.corrected_repr P y hy)
  have hd : (radix p : ℤ) ∣ P.apply g x-P.apply g y := by
    by_contra hn
    obtain ⟨i,hi⟩ := h.nonzero V.prime hi hn
    rw [hh,sub_self] at hi
    exact hi rfl
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,?_,hu.trans (mul_comm _ _)⟩
  have hp : (0:ℤ) < radix p := by exact_mod_cast radix_pos V.prime
  have he := (abs_sub _ _).trans (add_le_add (P.bounded hb x hx) (P.bounded hb y hy))
  rw [hu,abs_mul,abs_of_pos hp] at he
  have ht : |u| ≤ (↑(2*N:ℕ):ℤ) := by
    apply le_of_mul_le_mul_left _ hp
    push_cast
    linarith only [he]
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

theorem charted (hg : Preserves S (P.apply g)) (hq : Q.In S)
    (hc : Same (P.apply c) Q) :
    Charted Q b (P.apply V.v) P.d (level D) (V.residual P) := by
  apply mix_mod (a := -(V.ref ⬝ᵥ P.apply c Q.x)) V.prime hq hg (V.corrected_repr P)
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact V.corrected P _ hq.1
  · rw [hc.1]; exact V.corrected P _ hq.2.1
  · rw [hc.2.1]; exact V.corrected P _ hq.2.2.1
  · rw [hc.2.2]; exact V.corrected P _ hq.2.2.2.1

end View
end
end Erdos1183.Terminal.Correction
