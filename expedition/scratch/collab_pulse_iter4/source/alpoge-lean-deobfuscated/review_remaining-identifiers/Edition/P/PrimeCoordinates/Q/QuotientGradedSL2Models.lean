/- Reading edition
Transports integer gradings, graded SL2 data and SL2 graded models to a quotient through
the quotient action of a stabilizer algebra, checking tails, diagonal substitutions and
point filtrations are preserved.
-/

module
public import P.PrimeCoordinates.Q.QuotientActionOnSubmoduleQuotients
public import P.PrimeCoordinates.S.SignedGradedUnipotentFamilies

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open SubmoduleModel LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {O : M.Sub Unit}

namespace IntegerGrading
variable (G : IntegerGrading M) (h : ∀ i, Stab (G.π i) O)

def differenceQuotient : IntegerGrading (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top) where
  π i := quotientAction2 O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  trace_zero_on_real_span i j hij := by rw [← map_mul, ← map_zero (quotientAction2 O)]; exact congrArg _ (Subtype.ext (G.trace_zero_on_real_span i j hij))
  total := by simp only [endoRange_lift, ← quotient_image_iSup, G.total, quotient_image_top]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (FiniteRankModel.dim_nonneg _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [endoRange_lift]; exact dim_quotient_image_le _) (sq_nonneg _)

theorem quotient_projection (i : ℤ) : (G.differenceQuotient h).π i = quotientAction2 O ⟨G.π i, h i⟩ := rfl

theorem quotient_upper_tail (i : ℤ) : (G.differenceQuotient h).upperTail i = upper_companion ⊤ O le_top Unit (G.upperTail i) := by
  show ⨆ l ≥ i, endoRange (quotientAction2 O ⟨G.π l, h l⟩) = upper_companion ⊤ O le_top Unit (⨆ l ≥ i, endoRange (G.π l))
  simp only [endoRange_lift, quotient_image_iSup]

theorem quotient_lower_tail (i : ℤ) : (G.differenceQuotient h).lowerTail i = upper_companion ⊤ O le_top Unit (G.lowerTail i) := by
  show ⨆ l < i, endoRange (quotientAction2 O ⟨G.π l, h l⟩) = upper_companion ⊤ O le_top Unit (⨆ l < i, endoRange (G.π l))
  simp only [endoRange_lift, quotient_image_iSup]

theorem quotient_action_diagonal (φ : ℤ → K) (hφ : Stab (G.subst_computed_inputs φ) O) : quotientAction2 O ⟨G.subst_computed_inputs φ, hφ⟩ = (G.differenceQuotient h).subst_computed_inputs φ :=
  (G.differenceQuotient h).ext_mul_proj fun i => by
    rw [diagonal_mul_proj, quotient_projection, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.diagonal_mul_proj φ i))

theorem quotient_bounded_of_tails_le {n : ℕ} (h₁ : G.upperTail n ≤ O) (h₂ : G.lowerTail (-n) ≤ O) : (G.differenceQuotient h).boundedStepSet n := fun i hi => by
  rw [quotient_projection]
  exact quotientAction_eq_zero_of_range_le (hi.elim (fun hl => (G.range_proj_le_lowerTail hl).trans h₂) fun hg => (G.range_proj_le_upperTail hg).trans h₁)
end IntegerGrading

namespace GradedSL2Data
variable {S : GradedSL2Data M} {T : M.Sub Unit}

theorem BoundedTensorSublattice.stab_lower_unipotent (h : S.BoundedTensorSublattice T) (α : K) : Stab (S.u α) T :=
  S.upper_signed_family.diagonal_equalizer_stable h.1 (fun l => (h.2 l).1) α

theorem BoundedTensorSublattice.stab_upper_unipotent (h : S.BoundedTensorSublattice T) (β : K) : Stab (S.v β) T :=
  S.lower_signed_family.diagonal_equalizer_stable h.1 (fun l => (h.2 l).2) β

def differenceQuotient (S : GradedSL2Data M) (h : S.BoundedTensorSublattice O) : GradedSL2Data (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top) where
  toIntegerGrading := S.toIntegerGrading.differenceQuotient h.1
  U l := quotientAction2 O ⟨S.U l, (h.2 l).1⟩
  V l := quotientAction2 O ⟨S.V l, (h.2 l).2⟩
  u α := quotientAction2 O ⟨S.u α, h.stab_lower_unipotent α⟩
  v β := quotientAction2 O ⟨S.v β, h.stab_upper_unipotent β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  vertical_zero := (congrArg _ (Subtype.ext S.vertical_zero)).trans (map_one _)
  proj_mul_U2 i l := by
    simp only [IntegerGrading.quotient_projection, ← map_mul]
    exact congrArg _ (Subtype.ext (S.proj_mul_U2 i l))
  proj_shift_mul_V i l := by
    simp only [IntegerGrading.quotient_projection, ← map_mul]
    exact congrArg _ (Subtype.ext (S.proj_shift_mul_V i l))
  proj_u_proj_add α i l := by
    simp only [IntegerGrading.quotient_projection, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.proj_u_proj_add α i l))
  u_block_zero_of_gt α i j hij := by
    simp only [IntegerGrading.quotient_projection, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.u_block_zero_of_gt α i j hij))).trans (map_zero _)
  proj_add_v_proj β i l := by
    simp only [IntegerGrading.quotient_projection, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.proj_add_v_proj β i l))
  v_block_zero_of_lt β i j hij := by
    simp only [IntegerGrading.quotient_projection, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.v_block_zero_of_lt β i j hij))).trans (map_zero _)
  u_add α β := (congrArg _ (Subtype.ext (S.u_add α β))).trans (map_mul _ _ _)
  v_add α β := (congrArg _ (Subtype.ext (S.v_add α β))).trans (map_mul _ _ _)
  join i := by
    rw [IntegerGrading.quotient_upper_tail, IntegerGrading.quotient_lower_tail, quotient_image_map, quotient_image_map]
    exact congrArg _ (S.join i)

theorem BoundedTensorSublattice.differenceQuotient (h : S.BoundedTensorSublattice O) (hT : S.BoundedTensorSublattice T) : (S.differenceQuotient h).BoundedTensorSublattice (upper_companion ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.stabilizesTransportedSubmodule (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.stabilizesTransportedSubmodule (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.stabilizesTransportedSubmodule (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end GradedSL2Data

namespace SL2GradedModel
variable (S : SL2GradedModel M) (h : S.BoundedTensorSublattice O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def stabilizerRepresentation : SpecialLinearGroup (Fin 2) K →* stabilizerAlgebra O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (stabilizerAlgebra O) hρ

def differenceQuotient : SL2GradedModel (LocalModels.exists_lattice_matrix_factorization ⊤ O le_top) where
  toGradedSL2Data := S.toGradedSL2Data.differenceQuotient h
  ρ := ((quotientAction2 O).toRingHom.toMonoidHom.comp (S.stabilizerRepresentation hρ)).toHomUnits
  rho_lower_unipotent α := congrArg (quotientAction2 O) (Subtype.ext (S.rho_lower_unipotent α))
  rho_upper_unipotent β := congrArg (quotientAction2 O) (Subtype.ext (S.rho_upper_unipotent β))
  rho_diagonal_torus t := (congrArg (quotientAction2 O) (Subtype.ext (S.rho_diagonal_torus t))).trans
    (S.toIntegerGrading.quotient_action_diagonal h.1 _ (S.rho_diagonal_torus t ▸ hρ (diagonalTorus t)))

theorem quotient_projective_filtration (s : OnePoint K) : (S.differenceQuotient h hρ).pointFiltration s = subquotientFiltration ⊤ O le_top (S.pointFiltration s) := by
  refine Filtration2.ext (funext fun a => ?_)
  show (unitAction _ _).step a = upper_companion ⊤ O le_top Unit ((unitAction _ _).step a)
  rw [unitAction_step, unitAction_step, IntegerGrading.filtration_step2, IntegerGrading.filtration_step2]
  show Sub.mapEnd (quotientAction2 O (S.stabilizerRepresentation hρ (weylOrUnipotent s))) ((S.toIntegerGrading.differenceQuotient h.1).upperTail _) = _
  rw [IntegerGrading.quotient_upper_tail, quotient_image_map]
  rfl
end SL2GradedModel
end AuxiliaryTheory.PrimeCoordinates
