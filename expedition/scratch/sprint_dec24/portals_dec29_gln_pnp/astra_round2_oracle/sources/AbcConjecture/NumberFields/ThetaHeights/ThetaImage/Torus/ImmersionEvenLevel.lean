module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Torus.Statement
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaHolomorphic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

private theorem exists_rows_det_ne_zero {m : Type*} [Fintype m] {g : ℕ}
    (A : Matrix m (Fin g) ℂ) (hA : LinearIndependent ℂ A.col) :
    ∃ I : Fin g → m, (A.submatrix I id).det ≠ 0 := by
  classical
  have hrank : A.rank = g := by
    rw [rank_eq_finrank_span_cols, finrank_span_eq_card hA, Fintype.card_fin]
  have hspan : Submodule.span ℂ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℂ A.row
  have : Finite κ := hli.finite_of_isNoetherian
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = g := by
    rw [← finrank_span_eq_card hli, hsp, hspan, finrank_top, Module.finrank_fin_fun]
  let e : Fin g ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent ℂ (A.submatrix (a ∘ e) id).row :=
    hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

private theorem fderiv_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f d : E → ℂ} {z : E} (v : E) (hf : DifferentiableAt ℂ f z)
    (hd : DifferentiableAt ℂ d z) (hz : d z ≠ 0) :
    fderiv ℂ (fun w => f w / d w) z v =
      (fderiv ℂ f z v * d z - f z * fderiv ℂ d z v) / d z ^ 2 := by
  have hline : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have h0 : z = z + (0 : ℂ) • v := by simp
  have hq0 : DifferentiableAt ℂ (fun w => f w / d w) z := by
    fun_prop (disch := exact hz)
  have hF := hq0.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline h0
  have hf' := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline h0
  have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline h0
  have hq := hf'.div hd' (by simpa [Function.comp] using hz)
  simpa [Function.comp] using hF.unique hq

theorem thetaImmersionOfEven_holds : ThetaImmersionOfEven := by
  intro hEven g
  refine ⟨2, two_pos, fun M hM h2 τ hτ b z hb => ?_⟩
  have hli := hEven g M τ z hM h2 hτ
  have hdiff : ∀ c, DifferentiableAt ℂ (fun w => thetaFunction M τ w c) z :=
    fun c => thetaHolomorphic_holds g M τ hτ c z
  set D : Fin g → Characteristic g M → ℂ :=
    fun k c => fderiv ℂ (fun w => thetaFunction M τ w c) z (Pi.single k 1)
  set θ : Characteristic g M → ℂ := thetaFunctionVector M τ z
  let A : Matrix (Characteristic g M) (Fin g) ℂ := Matrix.of fun c k =>
    fderiv ℂ (fun w => thetaFunction M τ w c / thetaFunction M τ w b) z (Pi.single k 1)
  have hb' : θ b ≠ 0 := hb
  have hA : ∀ c k, A c k = (D k c * θ b - θ c * D k b) / θ b ^ 2 := fun c k =>
    fderiv_div_apply (Pi.single k 1) (hdiff c) (hdiff b) hb
  have hcol : LinearIndependent ℂ A.col := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro l hl k
    have hpt : ∀ c, ∑ k, l k * A c k = 0 := fun c => by
      simpa [Finset.sum_apply, Matrix.col] using congrFun hl c
    let m : Option (Fin g) → ℂ := fun s =>
      s.elim (∑ k, -(l k * D k b) / θ b ^ 2) fun k => l k / θ b
    have hm : ∑ s, m s • s.elim θ D = 0 := by
      funext c
      simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Option.elim, m, Pi.zero_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
      rw [← hpt c]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA]
      field_simp
      ring
    have := hli m hm (some k)
    simpa [m, hb'] using this
  obtain ⟨I, hI⟩ := exists_rows_det_ne_zero A hcol
  exact ⟨I, hI⟩

end AbcNumberFields.ThetaHeights
