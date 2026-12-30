import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Calc.GridSub
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace Eval

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem map_eval₂_C {d n : ℕ} (z : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : O K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (uni p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : O K (fun _ : Fin d => n) →+* K)
        (uni p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval {d n : ℕ} {x y : Fin d → WittVector p K} (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end Eval

open Eval in
theorem substEval : SubstEval := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [map_ev]
  refine DFunLike.congr_fun (ev_congr fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (uni p (fun _ : Fin d => n) K) (Ξ l))) = WittVector.truncate n (eval z (Ξ l)) := by
    rw [map_eval₂_C]
    exact truncate_eval (fun i => truncate_map_uni (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.frob, WittVector.iterate_frobenius_coeff, Pt.map,
    WittVector.map_coeff, substPoint, Pt.frob, WittVector.iterate_frobenius_coeff, map_pow, hj]

end AbcNumberFields.DegreeFree.Calc.GridSub
