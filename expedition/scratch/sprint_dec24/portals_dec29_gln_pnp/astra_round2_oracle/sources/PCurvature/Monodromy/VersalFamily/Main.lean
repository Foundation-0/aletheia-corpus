import PCurvature.Monodromy.Periods.Main
import PCurvature.Monodromy.VersalFamily.Family
import PCurvature.Monodromy.VersalFamily.Gauge
import PCurvature.Monodromy.VersalFamily.JetAlgebras
import Mathlib.NumberTheory.NumberField.Basic

namespace PCurvatureTheory.Monodromy
open MvPolynomial
variable {F r : Type} [Field F] [NumberField F] [Fintype r] [DecidableEq r] {P : Finset ℂ}

abbrev Entry (P : Finset ℂ) (r : Type) := Chart P × Chart P × r × r

def cochain {R : Type} (z : Entry P r → R) : Cochain P (Matrix r r R) := fun i j => .of fun a b => z (i, j, a, b)

open Slice Versal in
theorem exists_versal (ι : F →+* ℂ) (hι : DenseRange ι) (S : Sys F r) (tame : (S.map ι).Tame) (hP : ∀ z, (S.map ι).q.eval z = 0 ↔ z ∈ P) :
    ∃ (m : ℕ) (τ : Type) (_ : Fintype τ) (B : τ → Matrix r r (Polynomial F)) (z : Entry P r → ℂ),
      Zero.Effective (raise S m) B ∧ (S.map ι).HasMonodromy (cochain z) ∧
      ∀ k, ∃ (R : Type) (_ : NormedCommRing R) (_ : NormedAlgebra ℂ R) (_ : FiniteDimensional ℂ R)
        (θ : MvPolynomial (Entry P r) ℂ →ₐ[ℂ] R) (π : MvPolynomial τ ℂ →ₐ[ℂ] R), Function.Surjective θ ∧ Function.Surjective π ∧
        RingHom.ker θ = point z ^ k ⊔ closure ι z ∧ (point z).map θ = (idealOfVars τ ℂ).map π ∧
        ((Zero.family (raise S m) B).map (π.toRingHom.comp (map ι))).HasMonodromy (cochain fun x => θ (X x)) := by
  classical
  have h₀ : 0 ∉ P := by rw [← hP, ← Polynomial.coeff_zero_eq_eval_zero]; exact (S.map ι).unit.ne_zero
  obtain ⟨M₀, Y₀, s, frames₀, clean, slice, rat⟩ : ∃ (M : Cochain P _) (Y s : _), (S.map ι).Frames M Y ∧ Clean M ∧ IsSlice M s ∧
      ∀ q ∈ s, entry M q ∈ Set.range ι := by
    obtain ⟨M, Y, h, cl⟩ := exists_clean (S := S.map ι) h₀ (by simp [hP])
    obtain ⟨u, s, hs⟩ := exists_slice hι M
    exact ⟨twist u M, _, s, h.conj u, cl.twist u, hs⟩
  obtain ⟨m, τ, _, B, eff, basis⟩ := exists_periods ι S tame hP frames₀
  have frames := frames_raise ι S frames₀ m
  refine ⟨m, τ, _, B, entry M₀, eff, ⟨Y₀, frames₀⟩, fun k => ?_⟩
  obtain ⟨R, _, _, fin, θ', onto', ker⟩ := exists_normed_quotient (le_sup_left : _ ≤ point (entry M₀) ^ k ⊔ closure ι (entry M₀))
  obtain ⟨T, _, _, _, ⟨J⟩⟩ := exists_free τ k
  obtain ⟨M, Y, h, cl, hM, hY, fixed⟩ := exists_gauge (S := J.sys ι (raise S m) B) J.nil h₀
    (fun z hz => by rw [J.sys_q, Polynomial.eval_map_apply]; exact (frames.regular z hz).map _) (by rwa [J.sys_map]) clean slice (Y₀ := Y₀)
  specialize basis _ fun t => hM ▸ J.hasPeriods ι _ B h hY t
  let θ : MvPolynomial (Entry P r) ℂ →ₐ[ℂ] T := aeval (entry M)
  have hX q : θ (X q) = entry M q := aeval_X ..
  clear_value θ
  have res : J.ρ.comp θ = aeval (entry M₀) := algHom_ext fun q => by simp [hX, ← hM, entry]
  have pt : (RingHom.ker J.ρ).comap θ = point (entry M₀) := congrArg RingHom.ker res
  have onto : Function.Surjective θ := J.surjective θ fun a ha => (basis 0 (by simp [IsTangent])).unique
    ⟨0, fun i j _ => by ext x y; simpa [Matrix.sum_apply, hX, entry] using (ha (i, j, x, y)).symm⟩ ⟨0, by simp⟩
  have le : RingHom.ker θ ≤ RingHom.ker θ' := by
    refine J.ker_le θ onto (pt ▸ ker ▸ le_sup_of_le_left (Ideal.pow_le_pow_right (by simp))) fun φ der kill => ?_
    replace kill f (hf : θ (map ι f) = 0) : φ (map ι f) = 0 :=
      kill _ ⟨ker.ge (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (by simpa [hf] using congr($res (map ι f)).symm))), hf⟩
    have const q (hq : ∃ c, entry M q = algebraMap ℂ T (ι c)) (a : τ → ℂ) : φ (X q) = ∑ t, a t * J.d t (θ (X q)) := by
      obtain ⟨c, hc⟩ := hq
      have := kill (X q - C c)
      rw [map_sub, map_sub, map_sub] at this
      simpa [hX, hc, (J.der _).const, show φ (C (ι c)) = 0 from der.const _] using this
    have apart (q : Entry P r) (n : ¬(q.1.set ∩ q.2.1.set).Nonempty) : ∃ c, entry M q = algebraMap ℂ T (ι c) :=
      ⟨entry (fun i j => if i = j then 1 else 0) q, by rw [entry, entry, cl _ _ n]; split <;> simp [Matrix.one_apply]⟩
    obtain ⟨a, x, ha⟩ := (basis (cochain fun q => φ (X q)) fun i j l z hi hj hl => by
      ext a b
      have := kill (∑ c, X (i, j, a, c) * X (j, l, c, b) - X (i, l, a, b)) (by simp [hX, entry, ← h.trans hi hj hl, Matrix.mul_apply])
      simpa [der _ _, res, cochain, entry, Matrix.mul_apply, Finset.sum_add_distrib, sub_eq_zero] using this).exists
    replace ha (q : Entry P r) : φ (X q) = ∑ t, a t * J.d t (θ (X q)) + entry (cob M₀ x) q := by
      by_cases n : (q.1.set ∩ q.2.1.set).Nonempty
      · simpa [Matrix.sum_apply, hX, entry, cob, cochain] using congr($(ha _ _ n) q.2.2.1 q.2.2.2)
      · rw [const q (apart q n) a, entry, cob, clean _ _ n]; split_ifs with e <;> simp [e]
    have := slice.inj x fun q hq => by simpa [ha q] using const q ((rat q hq).imp fun c (h : ι c = _) => h ▸ fixed q hq) a
    exact ⟨a, by simp [ha, entry, this]⟩
  obtain ⟨ψ, rfl⟩ : ∃ ψ : T →ₐ[ℂ] R, ψ.comp θ = θ' := ⟨_, θ.liftOfSurjective_comp onto θ' le⟩
  refine ⟨R, _, _, fin, _, ψ.comp J.μ, onto', (Function.Surjective.of_comp (f := ψ) onto').comp J.onto, ker, ?_, ?_⟩
  · rw [← Ideal.map_mapₐ, ← Ideal.map_mapₐ, ← pt, Ideal.map_comap_of_surjective _ onto, J.map_vars]
  refine ⟨fun i z => (Y i z).map ψ, ?_⟩
  convert h.map ψ ψ.toLinearMap.continuous_of_finiteDimensional using 1
  · refine (Sys.mk.injEq ..).mpr ⟨?_, ?_⟩ <;> ext <;> simp [Free.sys, Sys.map]
  · ext; simp [cochain, hX, entry]

end PCurvatureTheory.Monodromy
