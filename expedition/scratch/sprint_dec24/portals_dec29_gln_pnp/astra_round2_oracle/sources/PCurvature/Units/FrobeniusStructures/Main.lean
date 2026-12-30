import PCurvature.Units.FrobeniusStructures.Transport

namespace PCurvatureTheory.Diag
open Polynomial Matrix Lift
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime] [Fact (p ≠ 2)] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Y Z W : Matrix ι ι ℂ_[p]⟦X⟧}

theorem hasFrobenius_shift {T : Sys ℤ_[p] ι} (Φ : Crystal T) (c : ℤ_[p]) (hc : IsUnit (T.q.eval c)) :
    HasFrobenius ((T.shift c hc).map (algebraMap ℤ_[p] ℂ_[p])).fund := by
  convert hasFrobenius_near Φ rfl (inside_iff.2 hc) using 2
  simp [Sys.near, Sys.shift, Sys.map, Function.comp_def, map_taylor]

omit [Fact (p ≠ 2)] in
theorem HasFrobenius.submatrix (h : HasFrobenius Y) (e : κ ≃ ι) : HasFrobenius (Y.submatrix e e) :=
  have ⟨g, a, b, c⟩ := h
  ⟨g.submatrix e e, fun _ _ => a _ _, by rwa [← submatrix_map, det_submatrix_equiv_self], by simp only [← submatrix_map, submatrix_mul_equiv, c]⟩

theorem Lift.geoSeries_expand {f : ℂ_[p]⟦X⟧} (h : GeoSeries f) : GeoSeries (f.expand p (NeZero.ne p)) := by
  rw [geoSeries_iff, PowerSeries.expand_apply]
  exact h.subst ((Tame.X ()).pow p) (by simp [NeZero.ne p, PowerSeries.X])

theorem HasFrobenius.gauge (h : HasFrobenius Y) (hW : ∀ a b, GeoSeries (W a b)) {d : ℂ_[p]⟦X⟧} (hd : GeoSeries d) (e : d * W.det = 1)
    (hZ : Z * W.map (fun f => PowerSeries.C f.constantCoeff) = W * Y) : HasFrobenius Z := by
  obtain ⟨g, a, b, c⟩ := h
  obtain ⟨V, u, hV⟩ : ∃ V : Matrix ι ι ℂ_[p]⟦X⟧, V * W = 1 ∧ ∀ a b, GeoSeries (V a b) := by
    refine ⟨d • W.adjugate, by rw [Matrix.smul_mul, adjugate_mul, smul_smul, e, one_smul], fun i j => hd.mul ?_⟩
    obtain ⟨N, rfl⟩ : ∃ N, (GeoSeries.ring (p := p)).val.mapMatrix N = W := ⟨fun a b => ⟨_, hW a b⟩, rfl⟩
    rw [← AlgHom.map_adjugate]; exact (N.adjugate i j).2
  have v : V.map PowerSeries.constantCoeff * W.map PowerSeries.constantCoeff = 1 := by 
    rw [← Matrix.map_mul, u, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨W.map (PowerSeries.expand p (NeZero.ne p)) * g * V, GeoSeries.matrix_mul (GeoSeries.matrix_mul (fun _ _ => geoSeries_expand (hW _ _)) a) hV,
    by simp [b, Function.comp_def, det_ne_zero_of_left_inverse v, det_ne_zero_of_right_inverse v], ?_⟩
  let φ := (PowerSeries.expand (R := ℂ_[p]) p (NeZero.ne p)).toRingHom.mapMatrix (m := ι)
  let z := (PowerSeries.C.comp (PowerSeries.constantCoeff (R := ℂ_[p]))).mapMatrix (m := ι)
  have l : z (φ W) = z W := Matrix.ext fun _ _ => by simp [z, φ, PowerSeries.constantCoeff_expand]
  have r : φ (z W) = z W := Matrix.ext fun _ _ => by simp [z, φ, PowerSeries.expand_C]
  change Z * z W = _ at hZ
  change _ = φ Y * z g at c
  change φ W * g * V * Z = φ Z * z (φ W * g * V)
  refine ((IsUnit.of_mul_eq_one_right _ u).map z).mul_left_injective ?_
  simp only [mul_assoc, hZ, ← map_mul z, u, mul_one]
  rw [← mul_assoc V, u, one_mul, c, ← mul_assoc, ← map_mul φ, ← hZ, map_mul, map_mul, l, r, mul_assoc]

theorem HasFrobenius.rational (h : HasFrobenius Y) {d : ℤ_[p][X]} {P : Matrix ι ι ℤ_[p][X]} (hd : IsUnit (d.coeff 0)) (hP : IsUnit (P.det.coeff 0))
    (hW : ∀ a b, ((d.map (algebraMap ℤ_[p] ℂ_[p]) : ℂ_[p][X]) : ℂ_[p]⟦X⟧) * W a b = ((P a b).map (algebraMap ℤ_[p] ℂ_[p]) : ℂ_[p][X]))
    (hZ : Z * W.map (fun f => PowerSeries.C f.constantCoeff) = W * Y) : HasFrobenius Z := by
  let f : ℤ_[p][X] →+* ℂ_[p]⟦X⟧ := coeToPowerSeries.ringHom.comp (mapRingHom (algebraMap _ _))
  have e : f P.det = f (d ^ Fintype.card ι) * W.det := by
    rw [map_pow, ← det_smul, f.map_det]; exact congrArg det (Matrix.ext hW).symm
  have u : IsUnit (f P.det) := PowerSeries.isUnit_iff_constantCoeff.2 (by
    simpa only [f, RingHom.comp_apply, coeToPowerSeries.ringHom_apply, constantCoeff_coe, coe_mapRingHom, coeff_map] using hP.map (algebraMap ℤ_[p] ℂ_[p]))
  obtain ⟨w, hw⟩ := (isUnit_of_mul_isUnit_right (e ▸ u)).exists_left_inv
  refine h.gauge (fun a b => .of_mul hd (hW a b ▸ .coe _)) (.of_mul hP ?_) hw hZ
  change GeoSeries (f P.det * w)
  rw [e, mul_assoc, mul_comm _ w, hw, mul_one]; exact .coe _

end PCurvatureTheory.Diag
