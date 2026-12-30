import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

private theorem hS_twoLabels {p : ℕ} [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    hS p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have h01 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold hS
  refine (JetTheory.hInf_subset p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (JetTheory.hInf_pair p _ s h01).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem hS_dist_le {p : ℕ} [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (hS p N z s) (hS p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold hS
  refine (JetTheory.hInf_lip p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem strongPairBound : StrongPairBound := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => ptK (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have hpair := hS_twoLabels W hK (u 0) (u 1) (residuePoint s)
  calc dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s)) (u 0 ⊞₂ u 1)
      = dist (hS p (fun v => ptK (N v : ZMod p)) u (residuePoint s))
          (hS p (fun v => ptK (N v : ZMod p)) u' (residuePoint s)) := by rw [hpair]
    _ ≤ ∑ v, dist (u v) (u' v) := hS_dist_le W hK u u' _
    _ = ∑ v : Fin k, HCone.nrm (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', HCone.nrm]

end AbcNumberFields.DegreeFree.Continued.Curve
