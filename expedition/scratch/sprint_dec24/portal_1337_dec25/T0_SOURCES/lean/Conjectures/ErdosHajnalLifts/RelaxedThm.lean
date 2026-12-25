import Conjectures.ErdosHajnalLifts.RelaxedInf
import Conjectures.ErdosHajnalLifts.Compact
import Conjectures.ErdosHajnalLifts.Restrict

/-!
# The relaxed lift theorem (free-lifts.md)
-/

namespace EHLifts

open Classical

/-- **Relaxed lift theorem.** Let `H` be a graph of order `h ≥ 3`, `v` a vertex and `F = H - v`.
There are a lexicographic power `Q = F^[m]` and an `N` such that every sequence of `N` relaxed
lifts starting at a graph containing `Q` as an induced subgraph ends in a graph containing an
induced copy of `H`. -/
theorem relaxed_lift_theorem {W : Type} [Fintype W] (H : SimpleGraph W) (v : W)
    (hW : 3 ≤ Fintype.card W) :
    ∃ m N : ℕ, ∀ (V0 : Type) (G : ∀ n, SimpleGraph (Vt V0 n)),
      Nonempty (lexPow (delV H v) m ↪g G 0) →
      (∀ n, n < N → IsRelaxedLift (G n) (G (n + 1))) → ContainsInduced (G N) H := by
  have hf : 2 ≤ Fintype.card {w // w ≠ v} := by
    have : Fintype.card {w // w ≠ v} = Fintype.card W - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  obtain ⟨m, hm⟩ := power_claim (delV H v) hf (Fintype.card W)
  obtain ⟨N, hN⟩ := uniform_bound (V0 := PwV {w // w ≠ v} m) IsRelaxedLift
    (fun G G' h => ⟨zEmb h⟩) H (lexPow (delV H v) m)
    (fun G hG0 hL => by
      refine relaxed_inf H v m hm G hL ?_
      rw [hG0])
  refine ⟨m, N, fun V0 G ⟨e0⟩ hG => ?_⟩
  exact transfer IsRelaxedLift (fun G G' f hf h => h.comap f hf) (lexPow (delV H v) m) H N hN G e0 hG

end EHLifts
