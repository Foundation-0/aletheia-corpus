/- Reading edition
Establishes evaluation and validity properties of joined constraints and combines graded
image bounds with weight nonnegativity to derive the stated auxiliary estimate.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 ProjectorGrading coordinatesOverSlots coordLevel)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial dualIndexWeight dualWeightLE dualWeightGE indicatorWeight2)

section CMFieldProperties2
variable {ι V : Type} {L : Type*} [Lattice L]

private theorem atom_le_eval_join_atoms (f : Constraint ι V → L) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) :
    ∀ v ∈ w :: ws, f (.t v T θ) ≤ (joinedThresholdExpr w ws T θ).eval f := by
  intro v hWitness
  unfold joinedThresholdExpr LatticeExpression.joinExpressions
  induction ws with
  | nil =>
    rw [List.mem_singleton] at hWitness
    subst hWitness
    rfl
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, LatticeExpression.eval]
    rcases List.mem_cons.1 hWitness with rfl | hv'
    · exact (ih List.mem_cons_self).trans le_sup_right
    · rcases List.mem_cons.1 hv' with rfl | hv''
      · exact le_sup_left
      · exact (ih (List.mem_cons_of_mem _ hv'')).trans le_sup_right

private theorem every_atom_join_atoms (q : Constraint ι V → Prop) (w : V) (ws : List V) (T : Finset ι)
    (θ : ℝ) (h : ∀ v, q (.t v T θ)) : (joinedThresholdExpr w ws T θ).everyAtom q := by
  unfold joinedThresholdExpr LatticeExpression.joinExpressions
  induction ws with
  | nil => exact h w
  | cons u us ih =>
    simp only [List.map_cons, List.foldr_cons, LatticeExpression.everyAtom]
    exact ⟨h u, ih⟩
end CMFieldProperties2

section Cells
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem map_sub_le_of_proj_support [Fact p.Prime] {N : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {κ : Type} (G : ProjectorGrading N κ)
    (f : N.toSubmoduleModel.endomorphismAlgebra) {s s' : Set κ}
    (h : ∀ u t, t ∈ s → G.π u * f * G.π t ≠ 0 → u ∈ s') :
    (G.sub2 s).mapEnd f ≤ G.sub2 s' := by
  classical
  refine G.endoMap_sub_le_sup fun t ht => ?_
  have hZeroTerm : G.setProj s'ᶜ * f * G.π t = 0 := by
    simp only [ProjectorGrading.setProj, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with hu
    · by_contra hNonzero
      exact hu (h u t ht hNonzero)
    · simp
  have hsplit : f * G.π t = G.setProj s' * (f * G.π t) := by
    have h1 : G.setProj s' + G.setProj s'ᶜ = 1 := by
      rw [← G.setProj_union_of_disjoint disjoint_compl_right, Set.union_compl_self, G.setProj_univ]
    calc f * G.π t = (G.setProj s' + G.setProj s'ᶜ) * (f * G.π t) := by rw [h1, one_mul]
      _ = G.setProj s' * (f * G.π t) := by rw [add_mul, ← mul_assoc      (G.setProj s'ᶜ), hZeroTerm, add_zero]
  change (Sub.mapEnd (G.setProj {t}) ⊤).mapEnd f ≤ Sub.mapEnd (G.setProj s') ⊤
  rw [← Sub.mapEnd_mul, G.setProj_singleton, hsplit, Sub.mapEnd_mul]
  exact Sub.map_end_mono _ le_top

private theorem map_sub_le_of_weight_shift [Fact p.Prime] [Fintype ι] [DecidableEq ι]
    (shift : gradingShiftUnit) (Z : GradedWittAction p dep) (ω : ι → ℝ) (φ : CoordPolynomial (PrimeFieldClosure2 p) dep)
    {s s' : Set (CoordIndex dep → ℕ)}
    (h : ∀ a ∈ φ.support, ∀ u t, t ∈ s →
      weightedCoordSum p ω u = weightedCoordSum p ω t + dualIndexWeight p ω a → u ∈ s') :
    (Z.G.sub2 s).mapEnd (Z.ϱ φ) ≤ Z.G.sub2 s' := by
  refine map_sub_le_of_proj_support Z.G _ fun u t ht hNonzero => ?_
  obtain ⟨a, ha, hne'⟩ :
      ∃ a ∈ φ.support, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 := by
    by_contra imported_bound_spec
    simp only [not_exists, not_and, ne_eq, not_not] at imported_bound_spec
    apply hNonzero
    conv_lhs => rw [φ.as_sum]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hm : MvPolynomial.monomial a (φ.coeff a) =
        φ.coeff a • MvPolynomial.monomial a (1 : PrimeFieldClosure2 p) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, mul_smul_comm, smul_mul_assoc, imported_bound_spec a ha, smul_zero]
  exact h a ha u t ht ((shift p ι dep Z).1 a t u hne' ω)

private theorem weighted_coord_sum_indicator [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (t : CoordIndex dep → ℕ) :
    weightedCoordSum p (indicatorWeight2 T) t = ∑ β ∈ coordinatesOverSlots dep T, scaledCoord2 p t β := by
  simp only [weightedCoordSum, indicatorWeight2, coordinatesOverSlots, Finset.sum_filter, ite_mul, one_mul, zero_mul]

private theorem scaled_exponent_nonneg (t : CoordIndex dep → ℕ) (β : CoordIndex dep) : 0 ≤ scaledCoord2 p t β := by
  unfold scaledCoord2
  positivity

private theorem total_exponent_weight_nonneg [Fintype ι] (t : CoordIndex dep → ℕ) :
    0 ≤ weightedCoordSum p (1 : ι → ℝ) t :=
  Finset.sum_nonneg fun β _ => by
    rw [Pi.one_apply, one_mul]
    exact scaled_exponent_nonneg t β
end Cells

theorem upperRelativeBound : upperLengthReduction := by
  intro scale shift len hLenSpec hControlled word point p _ ι _ _ dep n a e σ S z w ws T T' x x' hT hTT' hz
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  obtain ⟨hΔ, hScaleSpec, heN, hScaleAux, -, -, hσ, -⟩ := scale _ n a e σ P S.sizes rfl
  set b : ℝ := (Fintype.card (CoordIndex dep) : ℝ) with hb
  have hb1 : (1 : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast S.sizes.blocks
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.eBounds
  have hσ1 : 1 ≤ σ := by nlinarith
  have hSigmaLeP : σ ≤ p := (le_self_pow₀ hσ1 (by norm_num : (3 : ℕ) ≠ 0)).trans S.prime
  have hNPos : 0 < P.N := by linarith
  have hPLower3 : (1 + e) * P.N ≤ p := by nlinarith
  obtain ⟨π, hπ⟩ := S.dist
  have hE :=
    point p ι dep π S.E hπ ((1 + e) * P.N) (x * P.N) z (w :: ws) T (mul_pos (by linarith) hNPos)
      hPLower3 hz
  have hT' : T'.Nonempty := hT.mono hTT'
  have hLenApp := hLenSpec p ι dep n a e σ S
  have hW := word p ι dep n a e σ S (joinedThresholdExpr w ws T (x + x' + e))
    (every_atom_join_atoms _ w ws T _ fun _ => hT)
  have hControlledApp := hControlled p ι dep n a e σ S z T' x' hT'
  set evalSup := (joinedThresholdExpr w ws T (x + x' + e)).eval S.Z.transportModel
  have hTermsLe : ∀ v ∈ w :: ws, S.Z.transportModel (.t v T (x + x' + e)) ≤ evalSup :=
    atom_le_eval_join_atoms S.Z.transportModel w ws T _
  have hLiftLe : S.Z.L.lift (S.X.exceptionalCell P) ≤ evalSup := le_sup_right.trans (hTermsLe w List.mem_cons_self)
  set sz : Set (CoordIndex dep → ℕ) :=
    {t | ∑ β ∈ coordinatesOverSlots dep T', (scaledCoord2 p t β - P.Δ + 6) ≤ x' * P.N} with hAtomCount2
  have hZeroTerm : (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ 0) ≤ evalSup := by
    rw [map_zero, Sub.mapEnd_zero]
    exact bot_le
  have hGBound : ∀ f g, (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ f) ≤ evalSup →
      (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ g) ≤ evalSup → (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ (f + g)) ≤ evalSup :=
    fun f g hf hg => by
    rw [map_add]
    exact (Sub.mapEnd_add_le _ _ _).trans (sup_le hf hg)
  have hsub : coordinatesOverSlots dep T ⊆ coordinatesOverSlots dep T' := fun β hβ => by
    simp only [coordinatesOverSlots, Finset.mem_filter] at hβ ⊢
    exact ⟨hβ.1, hTT' hβ.2⟩
  have hcard : ((coordinatesOverSlots dep T').card : ℝ) ≤ b := by
    rw [hb]
    exact_mod_cast Finset.card_le_univ _
  have hPhiBound : ∀ v ∈ w :: ws, ∀ φ ∈ dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 T) (x * P.N),
      (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ (S.E v * φ)) ≤ evalSup := by
    intro v hWitness φ hφ
    rw [map_mul, Sub.mapEnd_mul]
    refine (Sub.map_end_mono _ (map_sub_le_of_weight_shift shift S.Z.toGradedWittAction (indicatorWeight2 T) φ
      (s' := {t | ∑ β ∈ coordinatesOverSlots dep T, (scaledCoord2 p t β - P.Δ + 6) ≤ (x + x' + e) * P.N})
      ?_)).trans
      (le_sup_left.trans (hTermsLe v hWitness))
    intro c hc u t ht hut
    have hc' : dualIndexWeight p (indicatorWeight2 T) c ≤ x * P.N := ((MvPolynomial.mem_restrictSupport_iff _).1 hφ) hc
    rw [weighted_coord_sum_indicator, weighted_coord_sum_indicator] at hut
    have hmono :
        ∑ β ∈ coordinatesOverSlots dep T, scaledCoord2 p t β ≤ ∑ β ∈ coordinatesOverSlots dep T', scaledCoord2 p t β :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun β _ _ => scaled_exponent_nonneg t β
    rw [hAtomCount2] at ht
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul] at ht ⊢
    have h1 : ((coordinatesOverSlots dep T').card : ℝ) * P.Δ ≤ b * P.Δ :=
      mul_le_mul_of_nonneg_right hcard (by linarith)
    have h2 : 0 ≤ ((coordinatesOverSlots dep T).card : ℝ) * (P.Δ - 6) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hChiBound : ∀ χ ∈ dualWeightGE p dep (PrimeFieldClosure2 p) 1 ((1 + e) * P.N),
      (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ χ) ≤ evalSup := by
    intro χ hχ
    refine (map_sub_le_of_weight_shift shift S.Z.toGradedWittAction 1 χ ?_).trans
      (hLenApp.2.2.1.trans hLiftLe)
    intro c hc u t _ hut
    have hc' : (1 + e) * P.N ≤ dualIndexWeight p 1 c := ((MvPolynomial.mem_restrictSupport_iff _).1 hχ) hc
    have := total_exponent_weight_nonneg (p := p) t
    simp only [Set.mem_ofPred_eq]
    linarith
  have hZLe : S.Z.transportModel (.t z T' x') ≤ evalSup := by
    refine sup_le ?_ hLiftLe
    obtain ⟨y, hy, χ, hχ, hSumEq⟩ := Submodule.mem_sup.1 hE
    rw [← hSumEq]
    refine hGBound y χ ?_ (hChiBound χ hχ)
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ f) ≤ evalSup) hy
      (fun v f hf => ?_) hZeroTerm hGBound
    refine Submodule.iSup_induction _ (motive := fun f => (S.Z.G.sub2 sz).mapEnd (S.Z.ϱ f) ≤ evalSup) hf
      (fun hWitness g hg => ?_) hZeroTerm hGBound
    obtain ⟨φ, hφ, rfl⟩ := hg
    exact hPhiBound v hWitness φ hφ
  set evalPoint := initialNodeLabel S.X.toGeometricPoint2 P (.t z T' x')
  set J := (joinedThresholdExpr w ws T (x + x' + e)).eval (initialNodeLabel S.X.toGeometricPoint2 P)
  have hLeM : evalPoint ≤ S.X.M P := sup_le inf_le_left hLenApp.2.1
  have hLeMid : S.X.baseKernel P ≤ evalPoint := hLenApp.1.trans le_sup_right
  have hlen := ((len p (CoordIndex dep) (coordLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGeometricPoint2 P S.Z.G
    (scaledCoord2 p) S.Z.L evalPoint J hLeM).1 hLeMid (hLenApp.1.trans hW.1.1) hW.1.2).1
  have hrel : ValuedLattice.rel (S.Z.L.lift evalPoint) (S.Z.L.lift J) ≤
      ValuedLattice.rel (S.Z.L.lift evalPoint) (S.Z.transportModel (.t z T' x')) :=
    sub_le_sub_left (ValuedLattice.strict.monotone (inf_le_inf_left _ (hZLe.trans hW.2.1))) _
  have hSigmaPos : 0 < σ := by linarith
  have hsum : (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) = (18 / 5 * b + 1) / σ := by
    field_simp
    ring
  calc ValuedLattice.rel evalPoint J ≤ ValuedLattice.rel (S.Z.L.lift evalPoint) (S.Z.L.lift J) + 1 / (4 * σ) := by
        linarith [(abs_le.1 hlen).2]
    _ ≤ (18 / 5 * b + 3 / 4) / σ + 1 / (4 * σ) := by linarith [hControlledApp.2]
    _ = (18 / 5 * b + 1) / σ := hsum
    _ ≤ 5 * b / σ := div_le_div_of_nonneg_right (by linarith) hSigmaPos.le

end ArithmeticCore.PrimeBounds
