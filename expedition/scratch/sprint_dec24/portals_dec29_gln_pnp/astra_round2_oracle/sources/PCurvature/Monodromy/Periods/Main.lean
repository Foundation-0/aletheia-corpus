import PCurvature.Monodromy.Periods.PeriodMap
import PCurvature.Monodromy.Periods.Surjectivity

namespace PCurvatureTheory.Monodromy
open Matrix Polynomial
variable {F r : Type} [Field F] [CharZero F] [Fintype r] [DecidableEq r] {P : Finset ℂ}

theorem exists_periods (ι : F →+* ℂ) (S : Sys F r) (tame : (S.map ι).Tame) (hP : ∀ z, (S.map ι).q.eval z = 0 ↔ z ∈ P)
    {M : Cochain P (Matrix r r ℂ)} {Y} (h : (S.map ι).Frames M Y) :
    ∃ (m : ℕ) (τ : Type) (_ : Fintype τ) (B : τ → Matrix r r F[X]), Zero.Effective (raise S m) B ∧
      ∀ c : τ → Cochain P _, (∀ t, HasPeriods ((raise S m).map ι) M Y ((B t).map (Polynomial.map ι)) (c t)) → ∀ v, IsTangent M v →
        ∃! a : τ → ℂ, ∃ x : Chart P → Matrix r r ℂ, ∀ i j : Chart P, (i.set ∩ j.set).Nonempty →
          v i j = ∑ t, a t • c t i j + (x i * M i j - M i j * x j) := by
  obtain ⟨m, per, eq, onto⟩ := Periods.exists_map h
  obtain ⟨τ, B, -, span, indep⟩ := exists_linearIndependent' ℂ (per ∘ fun B : Matrix r r F[X] => B.map (Polynomial.map ι))
  have := @Fintype.ofFinite τ indep.finite_of_isNoetherian
  refine ⟨m, τ, this, B, fun c f g hg e => ?_, fun c hc v hv => ?_⟩
  · obtain ⟨v, hv⟩ := Periods.exists_mem_periods h (m + 1) ((∑ t, c t • B t).map (Polynomial.map ι))
    have z := (eq _ _ hv).trans ((Submodule.Quotient.mk_eq_zero _).2 (Periods.mem_of_exact ι h hg hv e))
    have s : (∑ t, c t • B t).map (Polynomial.map ι) = ∑ t, ι (c t) • (B t).map (Polynomial.map ι) :=
      Matrix.ext fun _ _ => by simp [Matrix.sum_apply, Polynomial.map_sum]
    simp only [s, map_sum, LinearMap.map_smul] at z
    exact funext fun t => (map_eq_zero ι).1 (Fintype.linearIndependent_iff.1 indep _ z t)
  · obtain ⟨n, B', hB⟩ := Periods.exists_form h tame (fun z => (hP z).2) hv
    have mem := onto n B' v hB
    rw [← Submodule.map_top, ← Periods.span_eq_top ι, Submodule.map_span, ← Set.range_comp, ← span,
      Submodule.mem_span_range_iff_exists_fun] at mem
    refine (existsUnique_congr fun a => ?_).1
      (existsUnique_of_exists_of_unique mem fun a b p q => funext (Fintype.linearIndependent_iffₛ.1 indep a b (p.trans q.symm)))
    simp only [Periods.raise_map, Periods.hasPeriods_iff] at hc
    simp only [Function.comp, fun t => eq _ _ (hc t), ← LinearMap.map_smul, ← map_sum]
    refine eq_comm.trans <| (Submodule.Quotient.eq _).trans <| exists_congr fun x => forall₃_congr fun i j _ => ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sub_eq_iff_eq_add']

end PCurvatureTheory.Monodromy
