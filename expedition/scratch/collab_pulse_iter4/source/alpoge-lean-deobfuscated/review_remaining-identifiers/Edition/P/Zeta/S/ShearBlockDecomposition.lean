/- Reading edition
Groups coordinates of a marked model into paired blocks and rest blocks, builds the box
equivalence onto block coordinates, and shows sheared families and their lifts factor
through stacked block families.
-/

module
public import P.Zeta.P.PlaceLogListSums
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

variable {w : ZeroEstimates.Setup2}

section Blocks

variable {Pl Rest σ : Type}

def matrixBlock (e : PairDecomposition Pl Rest σ) (α : σ) : Pl ⊕ Rest :=
  match e.symm α with
  | .inl (π, _) => .inl π
  | .inr i => .inr i

theorem matrixBlock_inl (e : PairDecomposition Pl Rest σ) (π : Pl) (i : Fin 2) : matrixBlock e (e (.inl (π, i))) = .inl π := by
  simp [matrixBlock]

theorem matrixBlock_inr (e : PairDecomposition Pl Rest σ) (j : Rest) : matrixBlock e (e (.inr j)) = .inr j := by
  simp [matrixBlock]

theorem matrixBlock_eq_inl_iff (e : PairDecomposition Pl Rest σ) (α : σ) (π : Pl) :
    matrixBlock e α = .inl π ↔ α = e.up π ∨ α = e.lo π := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j
  · rw [matrixBlock_inl]
    simp only [Sum.inl.injEq, PairDecomposition.up, PairDecomposition.lo, e.injective.eq_iff, Prod.mk.injEq]
    fin_cases i <;> simp
  · rw [matrixBlock_inr]
    simp [PairDecomposition.up, PairDecomposition.lo, e.injective.eq_iff]

theorem matrixBlock_eq_inr_iff (e : PairDecomposition Pl Rest σ) (α : σ) (j : Rest) : matrixBlock e α = .inr j ↔ α = e (.inr j) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π', i⟩ | j'
  · rw [matrixBlock_inl]
    simp [e.injective.eq_iff]
  · rw [matrixBlock_inr]
    simp [e.injective.eq_iff]

theorem up_ne_lo (e : PairDecomposition Pl Rest σ) (π : Pl) : e.up π ≠ e.lo π := by
  intro h
  have := e.injective h
  simp at this

theorem lo_not_up (e : PairDecomposition Pl Rest σ) (π : Pl) : ¬ e.IsUpperIndex (e.lo π) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem rest_not_up (e : PairDecomposition Pl Rest σ) (j : Rest) : ¬ e.IsUpperIndex (e (.inr j)) := by
  rintro ⟨π', h⟩
  have := e.injective h
  simp at this

theorem shearMatrix_apply_eq_of_block_eq (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} (u : ℤ) (X X' : Box Q) (α : σ)
    (h : ∀ β, matrixBlock e β = matrixBlock e α → X β = X' β) : e.shearMatrix u X α = e.shearMatrix u X' α := by
  by_cases affine_height_linear_forms_le_add_const : e.IsUpperIndex α
  · obtain ⟨π, rfl⟩ := affine_height_linear_forms_le_add_const
    have hlo : matrixBlock e (e.lo π) = matrixBlock e (e.up π) := by
      rw [PairDecomposition.up, PairDecomposition.lo, matrixBlock_inl, matrixBlock_inl]
    rw [e.shear_matrix_up, e.shear_matrix_up, h (e.up π) rfl, h (e.lo π) hlo]
  · rw [e.shear_matrix_of_not_upper u X α affine_height_linear_forms_le_add_const, e.shear_matrix_of_not_upper u X' α affine_height_linear_forms_le_add_const]
    exact h α rfl

end Blocks

section AuxiliaryLemmas8

variable {Pl Rest σ : Type}

def blockCoordType (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) : Pl ⊕ Rest → Type
  | .inl π => Box fun i : Fin 2 => Q (pairCoord3 e π i)
  | .inr j => ZMod (Q (e (.inr j)))

instance instFintypeBlockCoord (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) [∀ α, NeZero (Q α)] :
    ∀ x, Fintype (blockCoordType e Q x)
  | .inl π => (inferInstance : Fintype (Box fun i : Fin 2 => Q (pairCoord3 e π i)))
  | .inr j => (inferInstance : Fintype (ZMod (Q (e (.inr j)))))

def splitPowerCoordinates (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) (X : Box Q) : ∀ x, blockCoordType e Q x
  | .inl π => fun i => X (pairCoord3 e π i)
  | .inr j => X (e (.inr j))

def unblock (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) (Y : ∀ x, blockCoordType e Q x) :
    ∀ y : (Pl × Fin 2) ⊕ Rest, ZMod (Q (e y))
  | .inl (π, i) => Y (.inl π) i
  | .inr j => Y (.inr j)

def boxEquivBlocks (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) : Box Q ≃ ∀ x, blockCoordType e Q x where
  toFun := splitPowerCoordinates e Q
  invFun Y := Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)
  left_inv X := by
    funext α
    obtain ⟨y, rfl⟩ := e.surjective α
    show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q (splitPowerCoordinates e Q X))) (e y) = X (e y)
    rw [Equiv.piCongrLeft_apply_apply]
    rcases y with ⟨π, i⟩ | j <;> rfl
  right_inv Y := by
    funext x
    rcases x with π | j
    · funext i
      show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inl (π, i))) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl
    · show (Equiv.piCongrLeft (fun α => ZMod (Q α)) e (unblock e Q Y)) (e (.inr j)) = _
      rw [Equiv.piCongrLeft_apply_apply]
      rfl

theorem nondegenerate_splitCoords (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [Fintype Rest] [DecidableEq Pl] [DecidableEq Rest] {X : SampleDomain → Box Q} (hX : Uniform2 X) : Uniform2 fun o => splitPowerCoordinates e Q (X o) :=
  TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (boxEquivBlocks e Q)) X hX

def blockFamily (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) :
    ∀ x, StructuralData w (blockCoordType e Q x)
  | .inl π => shearedFamily singlePairEquiv (fun i => J (pairCoord3 e π i)) u
  | .inr j => J (e (.inr j))

end AuxiliaryLemmas8

section Approximation4

variable {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [DecidableEq Pl] [DecidableEq Rest] [Fintype σ]
  [DecidableEq σ]

theorem shearFamily_Y_eq_stack (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ)
    (X : SampleDomain → Box Q) (hX : Uniform2 X) :
    (shearedFamily e J u).Y X = (StructuralData.stack (blockFamily e J u)).Y (fun o => splitPowerCoordinates e Q (X o)) := by
  set p : σ → w.A.M.F := fun α => (J α).Y (fun o => e.shearMatrix u (X o) α) with hp
  have hU : ∀ α, Uniform2 (fun o => e.shearMatrix u (X o) α) := fun α =>
    (nondegenerate_family_iff.mp (TransferCertificate.nondegenerate_comp_balanced (e.shear_matrix_balanced u) X hX)).1 α
  have hL : (shearedFamily e J u).Y X = listBoxSum3 (Finset.univ : Finset σ).toList p := rfl
  have hR : (StructuralData.stack (blockFamily e J u)).Y (fun o => splitPowerCoordinates e Q (X o)) =
      listBoxSum3 (Finset.univ : Finset (Pl ⊕ Rest)).toList
        (fun k => (blockFamily e J u k).Y (fun o => splitPowerCoordinates e Q (X o) k)) := rfl
  have hind : ∀ k, Indep (fun o (β : {β // matrixBlock e β = k}) => X o β) (fun o (β : {β // ¬ matrixBlock e β = k}) => X o β) :=
    fun k => Uniform2.linear_independent_of_cover (TransferCertificate.nondegenerate_comp_balanced
      (TransferCertificate.uniform_fibers_equiv (Equiv.piEquivPiSubtypeProd (fun β => matrixBlock e β = k) fun α => ZMod (Q α))) X hX)
  have hm : ∀ α, (p α).mean2 = 0 := fun α => (J α).mean _ (hU α)
  have hFixedBlocks : ∀ k α, matrixBlock e α = k → Invariant2 (fun o (β : {β // matrixBlock e β = k}) => X o β) (p α) := fun k α hk =>
    Invariant2.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      shearMatrix_apply_eq_of_block_eq e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, hβ.trans hk⟩
  have hout : ∀ k α, matrixBlock e α ≠ k → Invariant2 (fun o (β : {β // ¬ matrixBlock e β = k}) => X o β) (p α) := fun k α hk =>
    Invariant2.mono ((J α).fix _ (hU α)) fun ω ω' h =>
      shearMatrix_apply_eq_of_block_eq e u (X ω) (X ω') α fun β hβ => congrFun h ⟨β, by rw [hβ]; exact hk⟩
  rw [hL, hR, placeLogSum_regroup_by_key p (matrixBlock e) _ _ hind hm hFixedBlocks hout _ (Finset.nodup_toList _) _
    (fun i _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  apply placeLogSum_congr
  intro k _
  have hnd : ((Finset.univ : Finset σ).toList.filter fun i => decide (matrixBlock e i = k)).Nodup :=
    (Finset.nodup_toList _).filter _
  rcases k with π | j
  · rw [placeLogSum_pair hnd (up_ne_lo e π) (fun i => by simp [matrixBlock_eq_inl_iff]) p]
    show _ = coneSum Finset.univ (fun i : Fin 2 => (J (pairCoord3 e π i)).Y
      (fun o => singlePairEquiv.shearMatrix u (fun i => X o (pairCoord3 e π i)) i))
    rw [cone_sum_fin_two]
    congr 1
    · show (J (e.up π)).Y _ = (J (e.up π)).Y _
      congr 1
      funext o
      have h1 := singlePairEquiv.shear_matrix_up u (fun i => X o (pairCoord3 e π i)) ()
      rw [e.shear_matrix_up]
      exact h1.symm
    · show (J (e.lo π)).Y _ = (J (e.lo π)).Y _
      congr 1
      funext o
      have h1 := singlePairEquiv.shear_matrix_of_not_upper u (fun i => X o (pairCoord3 e π i)) 1 (by
        rintro ⟨x, h⟩
        cases x
        have h0 : (singlePairEquiv.up () : Fin 2) = 0 := rfl
        rw [h0] at h
        exact absurd h (by decide))
      rw [e.shear_matrix_of_not_upper u (X o) _ (lo_not_up e π)]
      exact h1.symm
  · rw [placeLogSum_singleton hnd (a := e (.inr j)) (fun i => by simp [matrixBlock_eq_inr_iff]) p]
    show (J (e (.inr j))).Y _ = (J (e (.inr j))).Y _
    congr 1
    funext o
    exact e.shear_matrix_of_not_upper u (X o) _ (rest_not_up e j)

theorem saturatedLift_shear_Y_eq_stack (e : PairDecomposition Pl Rest σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α)))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (X : SampleDomain → Box Q)
    (hX : Uniform2 X) :
    (TransferCertificate.averagedStructuralData hν pt t R fun v => shearedFamily e J (ν v)).Y X =
      (TransferCertificate.averagedStructuralData hν pt t R fun v => StructuralData.stack (blockFamily e J (ν v))).Y (fun o => splitPowerCoordinates e Q (X o)) := by
  show TransferCertificate.averagedFiberValue hν pt t R _ X = TransferCertificate.averagedFiberValue hν pt t R _ _
  unfold TransferCertificate.averagedFiberValue TransferCertificate.truncatedChartData
  simp only [shearFamily_Y_eq_stack e J _ X hX]

end Approximation4

section Range

theorem is_bounded_by_mono {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R R'' : ℝ} (hx : IsBoundedBy x R) (hR : R ≤ R'') :
    IsBoundedBy x R'' := by
  refine ⟨eq_top_iff.mpr ?_, fun a ha => hx.2 a (by linarith)⟩
  rw [← hx.1]
  exact x.anti (by linarith)

theorem isBoundedBy_add {L : Type} [CompleteValuedLattice L] {x y : Filtration2 L} {R R' : ℝ} (hx : IsBoundedBy x R) (hy : IsBoundedBy y R') :
    IsBoundedBy (x ⊞₂ y) (R + R') := by
  refine ⟨?_, ?_⟩
  · rw [Filtration2.box_step_eq_iSup_int]
    refine eq_top_iff.mpr (le_iInf₂ fun c' hc' => ?_)
    refine le_trans ?_ (le_iSup _ (-R))
    rw [hx.1, top_inf_eq]
    have hc : c' - -R ≤ -R' := by
      simp only [Set.mem_Iio] at hc'
      linarith
    have h1 : y.step (-R') ≤ y.step (c' - -R) := y.anti hc
    rw [hy.1] at h1
    exact h1
  · intro a ha
    rw [Filtration2.box_step_eq_iSup_int]
    refine eq_bot_iff.mpr ((iInf₂_le ((R + R' + a) / 2) (by simp only [Set.mem_Iio]; linarith)).trans ?_)
    refine iSup_le fun b => ?_
    by_cases hb : R < b
    · rw [hx.2 b hb, bot_inf_eq]
    · rw [not_lt] at hb
      rw [hy.2 _ (by linarith), inf_bot_eq]

end Range

section AdmissibleFamily

theorem vanishing_weights_bound_of_ge {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {ρ : ℝ}
    (hρ : sc.G ≤ ρ) : TransferCertificate.HasUniformBoundedApproximation J.toRationalApproximantFamily.toStructuralData ρ (2 * sc.e) := by
  intro Y hY
  obtain ⟨y, hy, hd⟩ := J.toRationalApproximantFamily.approx Y hY
  exact ⟨y, is_bounded_by_mono hy.range hρ, hd.trans (by linarith [sc.tPowInvPos])⟩

theorem shearFamily_filtered {sc : InfiniteDepthScaling} {Q : Fin 2 → ℕ} [∀ i, NeZero (Q i)] {a : Fin 2 → ℕ → ℝ → ℝ≥0}
    (J : ∀ i, w.VanishingWeights sc (Q i) (a i)) (u : ℤ) {ρ : ℝ} (hρ : 2 * sc.G ≤ ρ) :
    TransferCertificate.HasUniformBoundedApproximation (shearedFamily singlePairEquiv (fun i => (J i).toRationalApproximantFamily.toStructuralData) u) ρ (2 * sc.e) := by
  intro Y hY
  have hU : ∀ i, Uniform2 (fun o => singlePairEquiv.shearMatrix u (Y o) i) := fun i =>
    (nondegenerate_family_iff.mp (TransferCertificate.nondegenerate_comp_balanced (singlePairEquiv.shear_matrix_balanced u) Y hY)).1 i
  choose y hy hd using fun i => (J i).toRationalApproximantFamily.approx _ (hU i)
  refine ⟨coneSum Finset.univ y, ?_, ?_⟩
  · rw [cone_sum_fin_two]
    exact is_bounded_by_mono (isBoundedBy_add (hy 0).range (hy 1).range) (by linarith)
  · show dist (coneSum Finset.univ y)
      (coneSum Finset.univ fun i => (J i).toRationalApproximantFamily.Y fun o => singlePairEquiv.shearMatrix u (Y o) i) ≤ _
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    rw [Fin.sum_univ_two]
    linarith [hd 0, hd 1]

end AdmissibleFamily

theorem twelve_mul_inv_pow_le (T : ℝ) (hT : 100 ≤ T) {c₁ c : ℕ} (hc : c₁ + 4 ≤ c) : 12 * T * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
  have hTPos : 0 < T := by linarith
  have hTPowLe : T ^ (c₁ + 4) ≤ T ^ c := pow_le_pow_right₀ (by linarith) hc
  have hHundredTLe : 100 * T ≤ T ^ 2 := by nlinarith
  have hT2LeT4 : T ^ 2 ≤ T ^ 4 := by
    rw [show T ^ 4 = T ^ 2 * T ^ 2 by ring]
    nlinarith
  have h12 : 12 * T ≤ T ^ 4 := by linarith
  have hMulLe : T ^ c₁ * (12 * T) ≤ T ^ c := by
    calc T ^ c₁ * (12 * T) ≤ T ^ c₁ * T ^ 4 := by gcongr
      _ = T ^ (c₁ + 4) := by ring
      _ ≤ T ^ c := hTPowLe
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

end ZetaTheory.ShearBlockAnalysis
