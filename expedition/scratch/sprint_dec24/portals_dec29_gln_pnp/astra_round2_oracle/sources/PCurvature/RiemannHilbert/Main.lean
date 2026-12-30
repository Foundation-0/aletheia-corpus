import PCurvature.RiemannHilbert.SystemFromCocycle
import PCurvature.TameSystems.Main
import PCurvature.TameSystems.Irreducibility

namespace PCurvatureTheory.Sys
open Filter Topology Matrix Riemann
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Sys ℂ ι}

theorem Tame.exists_conjugate (hS : S.Tame) (hI : S.Irred) (σ : ℂ ≃+* ℂ) : ∃ S' : Sys ℂ ι, S'.Tame ∧ S'.Irred ∧
    ∃ P : ℂ → Matrix ι ι ℂ, ∀ᶠ a in cofinite ⊔ pure 0, IsUnit (P a) ∧ ∀ᶠ z in 𝓝 a, P z * (S.transport a z).map σ = S'.transport a z * P a := by
  obtain ⟨P, hP⟩ := (Polynomial.finite_setOfPred_isRoot S.q_ne_zero).exists_finset
  have P₀ : 0 ∉ P := (hP 0).not.2 (S.q.coeff_zero_eq_eval_zero ▸ S.unit).ne_zero
  obtain ⟨M, Y, h, -⟩ := S.exists_frames P₀ fun z m => Ne.isUnit ((hP z).not.1 m)
  obtain ⟨e, he, rep⟩ := HasMonodromy.exists_isRep ⟨Y, h⟩ hS
  obtain ⟨S', Q, sub, Y', k, Q₀, h', le⟩ := exists_system P₀ (rep.map σ.mapMatrix) he
  obtain ⟨M, Y, h, h'⟩ : ∃ (M : Cochain Q _) (Y : _), S.Frames M Y ∧ S'.Frames (fun i j => (M i j).map σ) Y' := ⟨_, _, frames_forget h sub, h'⟩
  obtain ⟨e, he, rep⟩ := HasMonodromy.exists_isRep ⟨Y, h⟩ hS
  refine ⟨S', h'.tame (rep.map σ.mapMatrix) he le, HasMonodromy.irred ⟨Y', h'⟩ Q₀ ((HasMonodromy.spans ⟨Y, h⟩ Q₀ hS hI).map σ), ?_⟩
  have unit {i : Chart Q} {z} (m : z ∈ i.set) : IsUnit ((Y i z).map σ) := (h.unit i z m).map σ.mapMatrix
  obtain ⟨G, hG⟩ : ∃ G : ℂ → Matrix ι ι ℂ, ∀ i : Chart Q, ∀ z ∈ i.set, G z * (Y i z).map σ = Y' i z := by
    refine ⟨fun z => Y' (.at Q z) z * ((Y (.at Q z) z).map σ)⁻¹, fun i z m => ?_⟩
    have m' := Chart.mem_at (Chart.notMem m)
    have glue {S : Sys ℂ ι} {M : Cochain Q _} {Y} (h : S.Frames M Y) : Y i z = Y (.at Q z) z * (M i (.at Q z))ᵀ :=
      funext fun a => (h.glued a m m').trans (vecMul_transpose _ _).symm
    rw [glue h, glue h', Matrix.map_mul, ← Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 (unit m'))]
    rfl
  refine ⟨G, (eventually_sup.2 ⟨Q.eventually_cofinite_notMem, eventually_pure.2 Q₀⟩).mono fun a ha => ?_⟩
  have m := Chart.mem_at ha
  have near {S : Sys ℂ ι} {M : Cochain Q _} {Y} (h : S.Frames M Y) :=
    S.eq_transport_mul (solvesAt h m).1 (eventually_of_mem (Chart.mem_nhds m) fun z m => (solvesAt h m).2.2)
  refine ⟨isUnit_of_mul_isUnit_left (hG _ a m ▸ h'.unit _ a m), ?_⟩
  filter_upwards [near h, near h', Chart.mem_nhds m] with z T T' m'
  rw [← (unit m).mul_left_inj, Matrix.mul_assoc, ← Matrix.map_mul, ← T, hG _ z m', Matrix.mul_assoc, hG _ a m, T']

end PCurvatureTheory.Sys
