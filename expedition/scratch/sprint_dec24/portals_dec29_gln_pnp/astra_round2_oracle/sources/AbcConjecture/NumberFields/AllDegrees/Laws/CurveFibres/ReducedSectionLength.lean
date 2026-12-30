import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReductionStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace RedGamLength

section Over
variable {A₀ : Arith} {F : Type} [Field F] [NumberField F] (B : ArithOver A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem intMatrixCast_map_residue_closure (π : Pair F) (t : Matrix κ ι ℤ) : (intCastMatrix₂ (𝓞 F) t).map π.res = intCastMatrix₂ (Kbar π.1) t := by
  ext i j
  simp [intCastMatrix₂]

omit [NumberField F] [Fintype ι] [Fintype κ] in
theorem toField_intMatrixCast_ringOfIntegers (t : Matrix κ ι ℤ) : toField (intCastMatrix₂ (𝓞 F) t) = intCastMatrix₂ F t := by
  ext i j
  simp [intCastMatrix₂, toField]

theorem red_map_le (π : Pair F) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    (B.red π S).map (intCastMatrix₂ _ t) ≤ B.red π (S.map (intCastMatrix₂ F t)) := by
  simpa only [intMatrixCast_map_residue_closure, toField_intMatrixCast_ringOfIntegers] using B.red_op π (intCastMatrix₂ (𝓞 F) t) S

theorem red_top (π : Pair F) : B.red π (⊤ : B.M.Sub ι) = ⊤ :=
  FiniteLengthSystem.eq_of_le_of_length_le₂ le_top (by rw [B.reduction_length, FiniteLengthSystem.length_top_eq, FiniteLengthSystem.length_top_eq, B.mass, (A₀.res π.1).mass])

omit [Fintype ι] [Fintype κ] in
private theorem cast_selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : intCastMatrix₂ R (selectionMatrix₂ ℤ f) = selectionMatrix₂ R f :=
  selectionMatrix_map₂ (Int.castRingHom R) f

omit [Fintype ι] [Fintype κ] in
private theorem cast_selectionMatrix_transpose (R : Type) [CommRing R] (f : κ → ι) :
    intCastMatrix₂ R (selectionMatrix₂ ℤ f).transpose = (selectionMatrix₂ R f).transpose := by
  rw [← cast_selectionMatrix R]
  rfl

private theorem directSum_eq_inf_comap {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (U : ι → M.Sub Unit) :
    HarderNarasimhan.directSumSub U = Finset.univ.inf fun j => (U j).comap (selectionMatrix₂ K fun _ => j) :=
  (Finset.inf_univ_eq_iInf _).symm

open PP.Sub in
theorem reduction_directSum (π : Pair F) (U : ι → B.M.Sub Unit) :
    B.red π (HarderNarasimhan.directSumSub U) = HarderNarasimhan.directSumSub fun j => B.red π (U j) := by
  classical
  rw [directSum_eq_inf_comap, directSum_eq_inf_comap]
  refine le_antisymm (Finset.le_inf fun j hj => ?_) (inf_comap_le _ _ (sum_selectionMatrix_unit _ ι) fun j => ?_)
  · rw [← cast_selectionMatrix]
    exact map_le_iff_le_comap.1 ((red_map_le B π (selectionMatrix₂ ℤ fun _ : Unit => j) _).trans
      ((B.red π).monotone (map_le_iff_le_comap.2 (cast_selectionMatrix F _ ▸ Finset.inf_le hj))))
  · rw [← cast_selectionMatrix_transpose]
    exact (red_map_le B π (selectionMatrix₂ ℤ fun _ : Unit => j).transpose _).trans
      ((B.red π).monotone (cast_selectionMatrix_transpose F _ ▸ map_le_inf_comap U j))

theorem red_lam {k : ℕ} (π : Pair F) (z : Fin k → B.M.F) (R : Fin k → ℕ) :
    B.red π (SectionHeight.lam z R) = SectionHeight.lam (fun v => B.reduceFiltration₃ π (z v)) R := by
  rw [SectionHeight.lam, SectionHeight.lam, reduction_directSum]
  rfl
end Over

variable (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k)

theorem word_src (e : ℕ) : A.B.Word ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R)) :=
  PP.Word.oplus (PP.Word.top _) (by
    rw [SectionHeight.lam, directSum_eq_inf_comap]
    exact PP.Word.finsetInf _ fun i _ => ((E.fin i.1).2 _).comap _)

theorem length_sub_eq_colength_image (π : A.FieldPair) (E' : HarderNarasimhan.Data (A.A₀.res π.1).M k) (h : E.IsRed π E') (e : ℕ) :
    FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e) =
      ((A.A₀.res π.1).M.rel
        (A.B.red π (((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R)).map
          (intCastMatrix₂ A.F (SectionHeight.gate (SectionHeight.co E.gz E.R e)))))
        ((A.B.red π ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))).map
          (intCastMatrix₂ _ (SectionHeight.gate (SectionHeight.co E.gz E.R e))))).toReal := by
  have hΓ := SectionHeight.Gam_eq E.toData E.cast E.one e
  have hΓ' : E'.Gam e = (A.B.red π (SectionHeight.lam E.z E.R)).comap (intCastMatrix₂ _ (SectionHeight.co E.gz E.R e)) := by
    rw [SectionHeight.Gam_eq E' h.1 E.one, red_lam, h.2.2, funext h.2.1]
  have g₁ := SectionHeight.length_graph (intCastMatrix₂ A.F (SectionHeight.co E.gz E.R e)) (SectionHeight.lam E.z E.R)
  have g₂ := SectionHeight.length_graph (intCastMatrix₂ (Kbar π.1) (SectionHeight.co E.gz E.R e))
    (A.B.red π (SectionHeight.lam E.z E.R))
  unfold SectionHeight.graph at g₁ g₂
  rw [← SectionHeight.castM_gate_eq_gate_castM] at g₁ g₂
  have below := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ A.F (SectionHeight.gate (SectionHeight.co E.gz E.R e)))
    ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))
  have above := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ (Kbar π.1) (SectionHeight.gate (SectionHeight.co E.gz E.R e)))
    (A.B.red π ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R)))
  have sum : A.B.red π ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R)) =
      (⊤ : (A.A₀.res π.1).M.Sub (Fin e)).oplus (A.B.red π (SectionHeight.lam E.z E.R)) := by
    rw [A.B.red_oplus, red_top]
  rw [FiniteLengthSystem.toReal_rel_of_le (red_map_le A.B π _ _), A.B.reduction_length, hΓ, hΓ', ← g₁, ← g₂]
  rw [A.B.reduction_length] at above
  rw [sum] at above
  rw [sum]
  linarith

end RedGamLength

open RedGamLength in
theorem redGamLength : RedGamLength := by
  intro A k E P s E' e h
  have each := fun τ (hτ : τ ∈ s) => length_sub_eq_colength_image A E ⟨P, τ⟩ (E' τ) (h τ hτ) e
  refine ⟨fun τ hτ => sub_nonneg.1 ((each τ hτ).trans_ge ENNReal.toReal_nonneg), ?_⟩
  have bound := A.B.red_map P s (SectionHeight.gate (SectionHeight.co E.gz E.R e))
    ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R))
  rw [← ArithOver.tauAtE] at bound
  have fin : A.B.tauAtE P (SectionHeight.gate (SectionHeight.co E.gz E.R e))
      ((⊤ : A.M.Sub (Fin e)).oplus (SectionHeight.lam E.z E.R)) ≠ ∞ := by
    have sum := A.dg.summable (SectionHeight.gate (SectionHeight.co E.gz E.R e)) _ (word_src A E e)
    have hP : ENNReal.ofReal (Real.log P) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast P.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top sum P (by rw [htop, ENNReal.mul_top hP])
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) fin) bound
  rw [ENNReal.toReal_sum fun _ _ => FiniteLengthSystem.rel_ne_top _ _, ENNReal.toReal_mul, ENNReal.toReal_natCast] at real
  rw [Finset.sum_congr rfl each, Host.dim]
  exact real

end AbcNumberFields.DegreeFree.Laws.CurveA
