import PCurvature.Monodromy.Slice.Main
import PCurvature.Monodromy.Slice.DeformationLifting
import PCurvature.DifferentialEquations.Main
namespace PCurvatureTheory.Monodromy.Versal
open Matrix Slice
variable {T r : Type} [Fintype r] [DecidableEq r] [NormedCommRing T] {P : Finset ℂ} {M : Cochain P (Matrix r r T)}

def Clean (M : Cochain P (Matrix r r T)) : Prop := ∀ i j : Chart P, ¬(i.set ∩ j.set).Nonempty → M i j = if i = j then 1 else 0

theorem Clean.twist (h : Clean M) (g) : Clean (twist g M) := fun i j n => by
  rw [Slice.twist, h i j n]; split_ifs with e <;> simp [e, -coe_units_inv]

variable [NormedAlgebra ℂ T] {S : Sys T r}

theorem exists_clean [CompleteSpace T] (h₀ : 0 ∉ P) (hP : ∀ z ∉ P, IsUnit (S.q.eval (algebraMap ℂ T z))) :
    ∃ (M : Cochain P _) (Y : _), S.Frames M Y ∧ Clean M := by
  classical
  obtain ⟨M, Y, h, -⟩ := S.exists_frames h₀ hP
  exact ⟨fun i j => if (i.set ∩ j.set).Nonempty then M i j else if i = j then 1 else 0, Y,
    h.congr (by simp [h.refl]) fun i j h => by simp [h], fun i j h => by simp [h]⟩

theorem exists_gauge [FiniteDimensional ℂ T] {ρ : T →ₐ[ℂ] ℂ} {k : ℕ} (nil : RingHom.ker ρ ^ k = ⊥) (h₀ : 0 ∉ P)
    (hP : ∀ z ∉ P, IsUnit (S.q.eval (algebraMap ℂ T z))) {M₀ : Cochain P _} {Y₀ s} (frames : (S.map (ρ : T →+* ℂ)).Frames M₀ Y₀) (clean : Clean M₀)
    (slice : IsSlice M₀ s) : ∃ (M : Cochain P _) (Y : _), S.Frames M Y ∧ Clean M ∧ (fun i j => (M i j).map ρ) = M₀ ∧
      (∀ i : Chart P, ∀ z ∈ i.set, Y₀ i z = (Y i z).map ρ) ∧ ∀ q ∈ s, entry M q = algebraMap ℂ T (entry M₀ q) := by
  classical
  have := FiniteDimensional.complete ℂ T
  obtain ⟨M, Y, h, cl⟩ := exists_clean h₀ hP
  obtain ⟨g, hY, hM⟩ := (h.map ρ ρ.toLinearMap.continuous_of_finiteDimensional).unique frames
  let u i := Units.map (algebraMap ℂ T).mapMatrix.toMonoidHom (g i)
  have red {u : Chart P → (Matrix r r T)ˣ} {g : Chart P → (Matrix r r ℂ)ˣ} (h : ∀ i, (u i).val.map ρ = g i) M i j :
      (twist u M i j).map ρ = twist g (fun i j => (M i j).map ρ) i j := by
    rw [twist, twist, Units.eq_mul_inv_iff_mul_eq, ← h, ← h, ← Matrix.map_mul, ← Matrix.map_mul, Units.inv_mul_cancel_right]
  have hu i : (u i).val.map ρ = g i := by ext; simp [u]
  replace hM i j : (twist u M i j).map ρ = M₀ i j := by
    by_cases n : (i.set ∩ j.set).Nonempty
    · exact (red hu ..).trans (hM i j n).symm
    · rw [cl.twist u i j n, clean i j n]; split <;> simp
  obtain ⟨v, eq, hv⟩ := exists_twist nil _ slice.onto (B := twist u M) (fun i j a b => by simp [← hM]) k
  replace hv i : (v i).val.map ρ = 1 := Eq.trans (ext fun a b => (RingHom.sub_mem_ker_iff ρ).1 (hv i a b)) (map_one ρ.mapMatrix)
  refine ⟨twist v (twist u M), _, (h.conj u).conj v, (cl.twist u).twist v, funext₂ fun i j => ?_, fun i z hz => ?_, fun q h => ?_⟩
  · rw [red (g := 1) hv, twist, hM]; simp
  · simp only [Matrix.map_mul, transpose_map, hu, hv, hY i z hz, transpose_one, mul_one]
  · simpa [pow_succ, nil, sub_eq_zero] using eq ⟨q, h⟩

end PCurvatureTheory.Monodromy.Versal
