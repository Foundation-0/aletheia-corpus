/- Reading edition
Combines density of torsion evaluations, projective chart bounds and weighted tangent
height estimates to obtain quantitative matrix descent with computable parameters.
-/

import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.D.DiscriminantGapBoundWithHeightBudget
import P.AdditionalResults.W.WeightedHomogeneousVanishingTransfer
import P.AdditionalResults.G.GenericPolynomialTangentMinors

namespace PeriodLatticeRealization

open Transcendence.K Bound3 HeightFunctions MvPolynomial NumberField Height Module Function Set

def jetCountBound (k g N : ℕ) : ℕ := N ^ (2 * g) * (g + 2) ^ k

def replicate2 (k g N : ℕ) : ℕ := (jetCountBound k g N + 1) * k + 2

def size (k g N : ℕ) : ℕ := jetCountBound k g N + replicate2 k g N * N ^ (2 * g) + replicate2 k g N + k + 1

def degree3 (e : ℕ → ℕ) (k g N : ℕ) : ℕ := bound e (size k g N) + replicate2 k g N * N ^ (2 * g) * k + k

theorem card_layeredIndex (g N : ℕ) : Fintype.card (LayeredIndex (Fin g) N) = N ^ (2 * g) := by
  simp [two_mul, pow_add]

section
variable {ι B L : Type} [DecidableEq B] [Field L]

theorem multihomogeneous_map (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : IsBlockHomogeneous β Q) : IsBlockHomogeneous β (map i Q) :=
  let _ := i.toAlgebra
  h.map i

theorem eval_scaled_map_eq_zero_iff [Fintype B] (i : L →+* ℂ) {β : ι → B} {Q : MvPolynomial ι L} (h : IsBlockHomogeneous β Q) {κ : B → ℂ}
    (hκ : ∀ b, κ b ≠ 0) (x : ι → L) : eval (fun l => κ (β l) * i (x l)) (map i Q) = 0 ↔ eval x Q = 0 := by
  rw [(multihomogeneous_map i h).eval_scale_eq_zero_iff hκ]
  exact .trans (by rw [map_eval]; rfl) (_root_.map_eq_zero i)

theorem LatticeDescription.hEvalZero7 {i : L →+* ℂ} {x : ι → L} {p : ι → ℂ} (h : LatticeDescription i x p)
    {Q : MvPolynomial ι L} {n : ℕ} (hQ : Q.IsHomogeneous n) : eval p (map i Q) = 0 ↔ eval x Q = 0 := by
  obtain ⟨κ, hκ, rfl⟩ := h
  exact eval_scaled_map_eq_zero_iff i (blockHomogeneous_unit_iff.2 ⟨n, hQ⟩) (κ := fun _ => κ) (fun _ => hκ) x

end

variable {g N M c d k r : ℕ} {L : Type} [Field L] [NumberField L] {z : AlgebraicThetaPoint g M L}
  {f : Option (Fin g) → LayeredIndex (Fin g) N} {ρ : LayeredIndex (Fin g) N → (Fin d → Option (Option (Fin g))) → L}

theorem TorsionEvaluationDensity.thetaExpressionValue2 (h : TorsionEvaluationDensity) {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : CellAssignment Ω) (hN : Even N) (hM : M ≠ 0)
    (hk : N * k.factorial ∣ M) {J : Type} (s : Finset J) (H : J → MvPolynomial (Fin r × LayeredIndex (Fin g) N) ℂ)
    (hs : ∑ j ∈ s, (H j).totalDegree ≤ k) (hH : ∀ j ∈ s, IsBlockHomogeneous Prod.fst (H j) ∧
      ∃ a : Fin r → V (Fin g), eval (fun v => trivialAbelianVariety N Ω (a v.1) v.2) (H j) ≠ 0) :
    ∃ l : Fin r → _, ∀ j ∈ s, eval (fun v => trivialAbelianVariety N Ω (scaledShiftPoint M (l v.1)) v.2) (H j) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ := h g N M k r Ω (s.image H) hPos22 hN hM hk
    ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans hs) (Finset.forall_mem_image.2 hH)
  exact ⟨l, fun j hj => hl _ (Finset.mem_image_of_mem H hj)⟩

variable (z f ρ) in
def regularTorsionRepresentatives : Set (LayeredIndex (Fin g) N → L) :=
  {x | ∃ l, LatticeDescription z.i x (trivialAbelianVariety N z.Ω (scaledShiftPoint M l)) ∧ logHeight x ≤ logHeight z.y ∧
    ∀ b ∉ range f, eval x (pderiv b (homogeneousForm f b (ρ b))) ≠ 0}

theorem regular_torsion_has_dense_range (hT : TorsionValueHeightBound) (hD : TorsionEvaluationDensity) (hN : Even N) (hM : M ≠ 0) {a : ℕ}
    (hk : N * k.factorial ∣ M) (ha : a + r * N ^ (2 * g) * d ≤ k)
    (hf : ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (trivialAbelianVariety N z.Ω a ∘ f) Q = 0) → Q = 0)
    (hρ : ∀ b ∉ range f, ∃ a, eval (trivialAbelianVariety N z.Ω a) (pderiv b (map z.i (homogeneousForm f b (ρ b)))) ≠ 0) :
    Bound3.AvoidsBoundedBlockHomogeneousZeros r a f (regularTorsionRepresentatives z f ρ) := by
  classical
  intro S hS h
  have hom (b) : (pderiv b (homogeneousForm f b (ρ b))).IsHomogeneous (d - 1) := (genericPoly_isHomogeneous b (ρ b)).pderiv
  have d₁ (H : MvPolynomial (Fin r × Option (Fin g)) L) :
      (rename (Prod.map id f) (map z.i H)).totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le _ _).trans (Finset.sup_mono (support_map_subset _ _))
  have d₂ (v : Fin r × LayeredIndex (Fin g) N) :
      (rename (Prod.mk v.1) (map z.i (pderiv v.2 (homogeneousForm f v.2 (ρ v.2))))).totalDegree ≤ d :=
    (totalDegree_rename_le _ _).trans (((hom v.2).map z.i).totalDegree_le.trans (Nat.sub_le _ _))
  obtain ⟨l, hl⟩ := hD.thetaExpressionValue2 z.siegelProof hN hM hk
    (S.disjSum (Finset.univ.filter fun v : Fin r × LayeredIndex (Fin g) N => v.2 ∉ range f))
    (Sum.elim (fun H => rename (Prod.map id f) (map z.i H))
      fun v => rename (Prod.mk v.1) (map z.i (pderiv v.2 (homogeneousForm f v.2 (ρ v.2))))) (by
      rw [Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (add_le_add ((Finset.sum_le_sum fun H _ => d₁ H).trans hS)
        ((Finset.sum_le_card_nsmul _ _ d fun v _ => d₂ v).trans (Nat.mul_le_mul_right d ?_))).trans ha
      exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, card_layeredIndex, Fintype.card_fin])) (by
      rintro (H | v) m
      · obtain ⟨h0, hb⟩ := h H (Finset.inl_mem_disjSum.1 m)
        obtain ⟨a, ha⟩ := (multihomogeneous_map z.i hb).exists_eval_ne_zero_of_homogeneous_dense (p := fun a => trivialAbelianVariety N z.Ω a ∘ f) hf
          ((map_ne_zero_iff _ (map_injective z.i z.i.injective)).2 h0)
        exact ⟨(multihomogeneous_map z.i hb).rename (φ := Prod.map id f) (β' := Prod.fst) id fun _ => rfl, a,
          by rwa [Sum.elim_inl, eval_rename]⟩
      · obtain ⟨a, ha⟩ := hρ v.2 (Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 m)).2
        refine ⟨(blockHomogeneous_unit_iff.2 ⟨_, (hom v.2).map z.i⟩).rename (φ := Prod.mk v.1) (β' := Prod.fst) (fun _ => v.1)
          fun _ => rfl, fun _ => a, ?_⟩
        rwa [Sum.elim_inr, eval_rename, ← pderiv_map])
  choose x hx hh using fun j => hT g N M L z hM ((dvd_mul_right _ _).trans hk) (l j)
  refine ⟨x, fun j => ⟨l j, hx j, hh j, fun b hb => mt ((hx j).hEvalZero7 (hom b)).2 ?_⟩, fun H m => ?_⟩
  · have := hl (.inr (j, b)) (Finset.inr_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))
    rwa [Sum.elim_inr, eval_rename] at this
  · have := hl (.inl H) (Finset.inl_mem_disjSum.2 m)
    choose κ hκ e using hx
    rw [Sum.elim_inl, eval_rename] at this
    refine mt (eval_scaled_map_eq_zero_iff z.i (h H m).2 hκ _).2 fun o => this ?_
    rw [← o]
    exact congrArg (MvPolynomial.eval · (map z.i H)) (funext fun v => congrFun (e v.1) (f v.2))

theorem regular_torsion_tangent_bounds (hK : RelationGradientKernel) (hI : TangentDeterminantNonzero g N) (hH : TangentHeightComparison g N M c)
    (hρ : ∀ b ∉ range f, ∀ a, eval (trivialAbelianVariety N z.Ω a) (map z.i (homogeneousForm f b (ρ b))) = 0)
    {x : LayeredIndex (Fin g) N → L} (hx : x ∈ regularTorsionRepresentatives z f ρ) :
    IsRegularCoordinateSystem2 f (fun b => homogeneousForm f b (ρ b)) x ∧ logHeight x ≤ logHeight z.y ∧
      ∀ v, IsDualTangentFamily f (fun b => homogeneousForm f b (ρ b)) x v →
        (g + 2) * logHeight z.y - c * finrank ℚ L ≤ logHeight (coordinateMinor v) := by
  obtain ⟨l, hl, hh, hs⟩ := hx
  have h (b) (hb : b ∉ range f) : eval x (homogeneousForm f b (ρ b)) = 0 ∧ eval x (pderiv b (homogeneousForm f b (ρ b))) ≠ 0 :=
    ⟨(hl.hEvalZero7 (genericPoly_isHomogeneous b (ρ b))).1 (hρ b hb _), hs b hb⟩
  refine ⟨nondegenerate_of_simple_roots h, hh, fun v hv => sub_le_iff_le_add.2 (hH L z l _ ?_)⟩
  obtain ⟨κ, hκ, e⟩ := hl
  have := minors_eq_det_smul_tangentMinors z.i hκ h hv (jetMatrix N z.Ω (scaledShiftPoint M l)) fun b hb j => by
    rw [← e, ← map_genericPoly]
    exact hK g N d z.Ω _ z.siegelProof ((genericPoly_isHomogeneous b (ρ b)).map z.i) (hρ b hb) _ j
  exact ⟨_, fun o => hI z.Ω z.siegelProof (scaledShiftPoint M l) (this.trans (by rw [o, zero_smul])), this⟩

theorem matrix_descent_of_tangent_bounds {e : ℕ → ℕ} {k C : ℕ → ℕ → ℕ} (hC : EliminationBound e C) (hK : RelationGradientKernel)
    (hT : TorsionValueHeightBound) (hD : TorsionEvaluationDensity) (hE : ProjectiveChartBounds k) (h2 : Even N) (hI : TangentDeterminantNonzero g N)
    (hM : M ≠ 0) (hd : N * (degree3 e (k g N) g N).factorial ∣ M) (hH : TangentHeightComparison g N M c) :
    ThetaHeightBound2 g M fun d => bound e (size (k g N) g N) * (c + 1) * d +
      ∑ n ∈ Finset.range (bound e (size (k g N) g N)), C n d := by
  intro L _ _ z
  obtain ⟨f, d, ρ, hk, hf, hz, hρ⟩ := hE g N M L z h2 hI hM
    ((Nat.mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hd)
  generalize k g N = k at hd hk hz ⊢
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (hf _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hIndexCardLe : Fintype.card (LayeredIndex (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ jetCountBound k g N := by
    rw [Fintype.card_prod, card_layeredIndex, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have h := tangent_height_bound_of_iterated_degree (n := size k g N) (r := replicate2 k g N) (R := universalHomogeneousForm d f)
    (z := fun s : _ × _ => ρ s.1 s.2) hC inj (by rw [card_layeredIndex, size]; omega) (by rw [size]; omega)
    (fun b _ => universalPoly_small (by rw [size]; omega) b) (logHeight_nonneg z.y)
    (fun x hx => by
      simp only [specialize_universalPoly]
      exact regular_torsion_tangent_bounds hK hI hH (fun b hb => by rw [map_genericPoly]; exact (hρ b hb).1) hx)
    (regular_torsion_has_dense_range hT hD h2 hM hd (by
      have := Nat.mul_le_mul_left (replicate2 k g N * N ^ (2 * g)) hk
      rw [degree3]
      omega) hf fun b hb => by rw [map_genericPoly]; exact (hρ b hb).2)
  have hr : (replicate2 k g N : ℝ) ≤ bound e (size k g N) :=
    Nat.cast_le.2 (le_trans (by rw [size]; omega) (le_bound2 e _))
  have hc : (replicate2 k g N : ℝ) = (jetCountBound k g N + 1) * k + 2 := by rw [replicate2]; push_cast; rfl
  have h1 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have h3 := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hIndexCardLe) 1) hz (logHeight_nonneg _) (by positivity)
  have h4 : (replicate2 k g N : ℝ) * (c + 1) * finrank ℚ L ≤
      bound e (size k g N) * (c + 1) * finrank ℚ L * (1 + Real.log |(discr L : ℝ)|) :=
    le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [Fintype.card_option, Fintype.card_fin] at h
  rw [Nat.cast_add, add_mul]
  push_cast at h h4 ⊢
  rw [hc] at h h4
  have : (0 : ℝ) ≤ finrank ℚ L := by positivity
  linarith

theorem computable_degree_and_size {k : ℕ → ℕ → ℕ} (hk : Computable₂ k) :
    (Computable fun p : ℕ × ℕ => replicate2 (k p.1 p.2) p.1 p.2) ∧
      Computable fun p : ℕ × ℕ => size (k p.1 p.2) p.1 p.2 := by
  have hk : Computable fun p : ℕ × ℕ => k p.1 p.2 := hk
  have h₁ : Computable fun p : ℕ × ℕ => jetCountBound (k p.1 p.2) p.1 p.2 := by
    unfold jetCountBound
    fun_prop
  have h₂ : Computable fun p : ℕ × ℕ => replicate2 (k p.1 p.2) p.1 p.2 :=
    Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.add h₁ (.const 1)) hk) (.const 2)
  exact ⟨h₂, Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.add h₁ (Computable2.tailComplementSum.mul h₂ (by fun_prop))) h₂) hk) (.const 1)⟩

theorem computable_height_bound_exists : ComputableHeightBound := by
  intro e k
  refine ⟨fun g N => (degree3 e (k g N) g N).factorial - 1, fun g N => bound e (size (k g N) g N),
    fun he hk => ?_, fun C hC hK hT hD hE g N c hN h2 hI hH => ?_⟩
  · obtain ⟨h₁, h₂⟩ := computable_degree_and_size hk
    have h₃ := (computable_bound6 he).comp h₂
    have h₄ : Computable fun p : ℕ × ℕ => degree3 e (k p.1 p.2) p.1 p.2 :=
      Computable2.tailComplementSum.add (Computable2.tailComplementSum.add h₃ (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul h₁ (by fun_prop)) hk)) hk
    exact ⟨Computable2.tailComplementSum.sub2 (Computable2.tailComplementSum.factorial2 h₄) (.const 1), h₃⟩
  · exact matrix_descent_of_tangent_bounds hC hK hT hD hE h2 hI (mul_ne_zero hN (Nat.succ_ne_zero _))
      (by rw [Nat.sub_add_cancel (Nat.factorial_pos _)]) hH

end PeriodLatticeRealization
