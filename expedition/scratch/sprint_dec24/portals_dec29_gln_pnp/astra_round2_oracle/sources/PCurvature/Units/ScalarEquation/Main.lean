import PCurvature.Basic.Tame
import PCurvature.TraceFormula.PadicCrystal
import PCurvature.Units.ScalarEquation.UniversalFamily

namespace PCurvatureTheory.Diag
open Filter Polynomial Scalar
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

theorem geo_crystal {S : Sys F ι} (hS : S.Tame) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : F →+* ℚ_[p]) (T : Sys ℤ_[p] ι), T.map (algebraMap ℤ_[p] ℚ_[p]) = S.map f → ∀ (Φ : Crystal T) (a b),
      GeoSeries ((Φ.Y a b).map (algebraMap ℤ_[p] ℂ_[p])) ∧ GeoSeries ((Φ.Y⁻¹ a b).map (algebraMap ℤ_[p] ℂ_[p])) := by
  classical
  let e := (Fintype.equivFin ι).symm
  obtain ⟨W, d, a, h⟩ := exists_equation _ (hS.reindex e)
  obtain ⟨c, inj, hc, c0⟩ : ∃ c : Fin d.natDegree → F, c.Injective ∧ (∀ j, d.eval (c j) ≠ 0) ∧ c ⟨0, h.pos⟩ = 0 := by
    let n := (finite_setOfPred_isRoot h.monic.ne_zero).infinite_compl.natEmbedding
    let c := Equiv.swap (n 0) ⟨0, h.zero⟩ ∘ n
    exact ⟨fun j => c j, fun i j h => Fin.ext (n.injective (Equiv.injective _ (Subtype.ext h))), fun j => (c j).2, by simp [c]⟩
  have ev (z : F) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (f : F →+* ℚ_[p]), ‖f z‖ ≤ 1 ∧ (z ≠ 0 → ∀ u : ℤ_[p], algebraMap _ _ u = f z → IsUnit u) := by
    obtain rfl | hz := eq_or_ne z 0
    · exact .of_forall (by simp)
    filter_upwards [Trace.Padic.eventually_norm hz] with p hp _ f
    exact ⟨(hp f).le, fun _ u hu => PadicInt.isUnit_iff.2 ((congr_arg _ hu).trans (hp f))⟩
  filter_upwards [eventually_ne_atTop 2, d.support.eventually_all.2 fun n _ => ev (d.coeff n), eventually_all.2 fun j => ev (c j),
    eventually_all.2 fun j => ev (d.eval (c j)), eventually_all.2 fun j => ev (S.q.eval (c j)),
    eventually_all.2 fun i => eventually_all.2 fun j => ev (c i - c j)] with p hp h₁ h₂ h₃ h₄ h₅ _ f T hT Φ x y
  have := Fact.mk hp
  obtain ⟨lead, hl, deg, monic⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((lifts_iff_coeff_lifts _).2 fun n => ⟨⟨(d.map f).coeff n, by
      by_cases hn : d.coeff n = 0
      · simp [hn]
      · simpa using (h₁ n (mem_support_iff.2 hn) f).1⟩, rfl⟩) (h.monic.map f)
  let z (j) : ℤ_[p] := ⟨f (c j), (h₂ j f).1⟩
  have hz (j) : algebraMap ℤ_[p] ℚ_[p] (z j) = f (c j) := rfl
  have val {P : ℤ_[p][X]} {Q : F[X]} (h : P.map (algebraMap ℤ_[p] ℚ_[p]) = Q.map f) (j) : algebraMap ℤ_[p] ℚ_[p] (P.eval (z j)) = f (Q.eval (c j)) := by
    rw [← eval_map_apply, h, hz, eval_map_apply]
  let D : Nodes p d.natDegree := ⟨z, lead, monic, by simpa using deg, fun j => (h₃ j f).2 (hc j) _ (val hl j),
    fun i j ne => (h₅ i j f).2 (sub_ne_zero.2 (inj.ne ne)) _ (by simp only [map_sub, hz])⟩
  have hq : T.q.map (algebraMap ℤ_[p] ℚ_[p]) = S.q.map f := congr_arg Sys.q hT
  have hA (x y) : (T.A x y).map (algebraMap ℤ_[p] ℚ_[p]) = (S.A x y).map f := congr_arg (·.A x y) hT
  have unit (j) : IsUnit (T.q.eval (z j)) :=
    (h₄ j f).2 (ne_zero_of_dvd_ne_zero (hc j) (eval_dvd (dvd_of_mul_right_dvd h.dvd))) _ (val hq j)
  let g := (algebraMap ℚ_[p] ℂ_[p]).comp f
  have up {P : ℤ_[p][X]} {Q : F[X]} (h : P.map (algebraMap ℤ_[p] ℚ_[p]) = Q.map f) : P.map (algebraMap ℤ_[p] ℂ_[p]) = Q.map g := by
    rw [← Polynomial.map_map, ← h, Polynomial.map_map]
    exact congr_arg P.map (RingHom.ext Trace.Padic.incl_eq)
  let U (j) := (T.shift (z j) (unit j)).map (algebraMap ℤ_[p] ℂ_[p])
  have key := h.geo g D (up hl) (Y := fun j => (U j).fund.submatrix e e) (fun j => Matrix.ext fun x y => ?_)
    (fun j => by rw [← Matrix.submatrix_map, Sys.constantCoeff_fund]; simp)
    (fun j => (hasFrobenius_shift Φ _ (unit j)).submatrix e) ⟨0, h.pos⟩ (e.symm x) (e.symm y)
  · have z0 : z ⟨0, h.pos⟩ = 0 := Subtype.ext (by simp [z, c0])
    have hU : U ⟨0, h.pos⟩ = T.map (algebraMap ℤ_[p] ℂ_[p]) := by
      simp only [U, z0, Sys.shift, taylor_zero']; rfl
    have hY := (Φ.solves.map (algebraMap ℤ_[p] ℂ_[p])).eq_fund (by
      rw [← map_one (algebraMap ℤ_[p] ℂ_[p]).mapMatrix, ← Φ.initial]; rfl)
    have det : IsUnit Φ.Y.det := PowerSeries.isUnit_iff_constantCoeff.2 (by simp [RingHom.map_det, Φ.initial])
    have inv : (Φ.Y.map (PowerSeries.map (algebraMap ℤ_[p] ℂ_[p])))⁻¹ = Φ.Y⁻¹.map (PowerSeries.map (algebraMap ℤ_[p] ℂ_[p])) :=
      Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ det]; simp)
    simpa only [Matrix.inv_submatrix_equiv, hU, ← hY, inv, Matrix.submatrix_apply, e.apply_symm_apply, Matrix.map_apply] using key
  · have := Sys.solves_iff.1 (U j).solves_fund (e x) (e y)
    rw [← e.sum_comp] at this
    have H {P : ℤ_[p][X]} {Q : F[X]} (h : P.map (algebraMap ℤ_[p] ℚ_[p]) = Q.map f) :
        ser g (D.point j) Q = ((taylor (z j) P).map (algebraMap ℤ_[p] ℂ_[p]) : ℂ_[p][X]) := by rw [map_taylor, up h]; rfl
    simp only [Sys.reindex, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.submatrix_apply, H hq, H (hA _ _)]
    exact this

end PCurvatureTheory.Diag
