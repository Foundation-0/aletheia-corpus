/- Reading edition
Builds cofactor pairing matrices from projective points, bounds their valuations, and
constructs nested countable subfields with generic points of large height giving algebraic
independence and nonzero determinants.
-/

import P.AdditionalResults.U.UltraproductSubfieldsAndDerivationFrames
import P.AdditionalResults.V.ValuedPowerSeriesJetDeterminants
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open SupplementaryConditions MvPolynomial Module IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section
variable {ν : ℕ}

def matrixBlock {L : Type} [Field L] (z : Fin (ν + 1) ⊕ Fin (ν + 1) → CoordSpace L ν) : Fin (ν + 1) → L := fun a =>
  (Matrix.updateRow (Matrix.of (z ∘ Sum.inl)) a (z (.inr 0))).det * (Matrix.updateRow (Matrix.of (z ∘ Sum.inr)) 0 (z (.inl a))).det
theorem valuation_det_le_mul_prod_max_valuation {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (h : M.det ≠ 0)
    (A : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) : O.valuation A.det ≤ O.valuation M.det * ∏ i, maxValuation2 O (M⁻¹.mulVec (A i)) := by
  rw [← Matrix.det_transpose, ← Matrix.mul_nonsing_inv_cancel_left M A.transpose h.isUnit, Matrix.det_mul, map_mul]
  exact mul_le_mul_right (valuation_det_le_prod_column_bounds3 O _ (fun i => maxValuation2 O (M⁻¹.mulVec (A i))) fun a i =>
    InfiniteDepthScaling.valuation_le_sup_valuation O (M⁻¹.mulVec (A i)) a) _
theorem prod_maxValuation_updateRow {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L)
    (A : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (a : Fin (ν + 1)) (y : CoordSpace L ν) :
    ∏ i, maxValuation2 O (M⁻¹.mulVec (Matrix.updateRow A a y i)) =
      maxValuation2 O (M⁻¹.mulVec y) * ∏ i ∈ Finset.univ.erase a, maxValuation2 O (M⁻¹.mulVec (A i)) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Matrix.updateRow_self]
  exact congrArg _ (Finset.prod_congr rfl fun i hi => by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hi)])
theorem maxValuation_matrixBlock_le {L : Type} [Field L] (O : ValuationSubring L) (M : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L) (h : M.det ≠ 0)
    (z : Fin (ν + 1) ⊕ Fin (ν + 1) → CoordSpace L ν) : maxValuation2 O (matrixBlock z) ≤ O.valuation M.det ^ 2 * ∏ t, maxValuation2 O (M⁻¹.mulVec (z t)) := by
  refine Finset.sup_le fun a _ => ?_
  have e1 := valuation_det_le_mul_prod_max_valuation O M h (Matrix.updateRow (Matrix.of (z ∘ Sum.inl)) a (z (.inr 0)))
  have e2 := valuation_det_le_mul_prod_max_valuation O M h (Matrix.updateRow (Matrix.of (z ∘ Sum.inr)) 0 (z (.inl a)))
  rw [prod_maxValuation_updateRow] at e1 e2
  have E : ∏ t, maxValuation2 O (M⁻¹.mulVec (z t)) =
      (maxValuation2 O (M⁻¹.mulVec (z (.inl a))) * ∏ i ∈ Finset.univ.erase a, maxValuation2 O (M⁻¹.mulVec (Matrix.of (z ∘ Sum.inl) i))) *
        (maxValuation2 O (M⁻¹.mulVec (z (.inr 0))) * ∏ i ∈ Finset.univ.erase 0, maxValuation2 O (M⁻¹.mulVec (Matrix.of (z ∘ Sum.inr) i))) := by
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm (Finset.mul_prod_erase _ _ (Finset.mem_univ 0)).symm
  rw [E, pow_two]
  exact (map_mul _ _ _).trans_le ((mul_le_mul' e1 e2).trans_eq (by ac_rfl))
theorem det_mem_subfield_of_entries_mem {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] (E : Subfield L) (A : Matrix ι ι L) (h : ∀ i j, A i j ∈ E) :
    A.det ∈ E := by
  have e : A = E.subtype.mapMatrix (Matrix.of fun i j => (⟨A i j, h i j⟩ : E)) := Matrix.ext fun i j => rfl
  rw [e, ← RingHom.map_det]
  exact Subtype.prop _
def cofactorPairingMatrix {L : Type} [Field L] (p : Fin (ν + 1) → CoordSpace L ν) (q : Fin ν → CoordSpace L ν) : Matrix (Fin (ν + 1)) (Fin (ν + 1)) L :=
  .of fun a b => (Matrix.updateRow (Matrix.of p) a (Pi.single b 1)).det *
    (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → CoordSpace L ν)).det
theorem cofactorPairingMatrix_eq_diagonal_mul {L : Type} [Field L] (p : Fin (ν + 1) → CoordSpace L ν) (q : Fin ν → CoordSpace L ν) :
    cofactorPairingMatrix p q = Matrix.diagonal (fun a => (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → CoordSpace L ν)).det) *
      (Matrix.adjugate (Matrix.of p)).transpose := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.adjugate_apply, cofactorPairingMatrix, Matrix.of_apply, mul_comm]
theorem updateRow_cons_zero {L : Type} [Field L] (q : Fin ν → CoordSpace L ν) (x y : CoordSpace L ν) :
    Matrix.updateRow (Matrix.of (Fin.cons y q : Fin (ν + 1) → CoordSpace L ν)) 0 x = Matrix.of (Fin.cons x q : Fin (ν + 1) → CoordSpace L ν) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Matrix.updateRow_self]; rfl
  · rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]; rfl
theorem matrixBlock_elim_cons_eq_mulVec {L : Type} [Field L] (p : Fin (ν + 1) → CoordSpace L ν) (q : Fin ν → CoordSpace L ν) (y : CoordSpace L ν) :
    matrixBlock (Sum.elim p (Fin.cons y q)) = (cofactorPairingMatrix p q).mulVec y := by
  funext a
  rw [cofactorPairingMatrix_eq_diagonal_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.adjugate_transpose, ← Matrix.cramer_eq_adjugate_mulVec,
    Matrix.cramer_transpose_apply, matrixBlock]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, updateRow_cons_zero]
  exact mul_comm _ _
theorem det_cofactorPairingMatrix {L : Type} [Field L] (p : Fin (ν + 1) → CoordSpace L ν) (q : Fin ν → CoordSpace L ν) :
    (cofactorPairingMatrix p q).det = (∏ a, (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → CoordSpace L ν)).det) * (Matrix.of p).det ^ ν := by
  rw [cofactorPairingMatrix_eq_diagonal_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, Nat.add_sub_cancel]
theorem cofactorPairingMatrix_mem_subfield {L : Type} [Field L] (E : Subfield L) (p : Fin (ν + 1) → CoordSpace L ν) (q : Fin ν → CoordSpace L ν)
    (hp : ∀ a b, p a b ∈ E) (hq : ∀ i b, q i b ∈ E) (a b) : cofactorPairingMatrix p q a b ∈ E := by
  refine mul_mem (det_mem_subfield_of_entries_mem E _ fun i j => ?_) (det_mem_subfield_of_entries_mem E _ fun i j => ?_)
  · rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · exact hp i j
  · refine Fin.cases ?_ (fun i => ?_) i
    exacts [hp a j, hq i j]
theorem det_ne_zero_of_successively_generic {L : Type} [Field L] (E : Fin (ν + 1) → Subfield L) (z : Fin (ν + 1) → CoordSpace L ν)
    (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, isGenericOverSubfield (E i) (z i)) : (Matrix.of z).det ≠ 0 := by
  have := eval_matrix_det_ne_zero X (linearIndependent_X _ L) (isHomogeneous_X L) E z
    (fun i a α => by rw [coeff_X']; split_ifs; exacts [one_mem _, zero_mem _]) hz h
  simp only [eval_X] at this
  rwa [← Matrix.det_transpose]
theorem generic_over_subfield_of_le {L : Type} [Field L] {E E' : Subfield L} (h : E ≤ E') {z : CoordSpace L ν} (hz : isGenericOverSubfield E' z) : isGenericOverSubfield E z :=
  fun G m a b => hz G m a fun α => h (b α)
namespace Data2
variable {s : ℕ} {η : ℝ} (d : Data2 ν s η)
def Condition (z : CoordSpace d.σ.Q ν) : Prop :=
  z 0 = 1 ∧ (∀ a, d.toNegligibleNumberFieldFamily.Support2 (z a)) ∧ d.σ.indicatorWeight z ≤ 1 ∧ d.σ.indicatorWeight (fun a => eval z (d.Φ a)) ≤ 1
def Good (E : Subfield d.σ.Q) : Prop := (E : Set d.σ.Q).Countable ∧ ∀ a ∈ E, d.toNegligibleNumberFieldFamily.Support2 a
theorem closure_countable_supported {S : Set d.σ.Q} (h : S.Countable) (h' : ∀ a ∈ S, d.toNegligibleNumberFieldFamily.Support2 a) : d.Good (Subfield.closure S) := by
  obtain ⟨E, hE⟩ := d.toNegligibleNumberFieldFamily.exists_subfield_iff_supportedOn
  exact ⟨Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max S).trans (max_le h.le_aleph0 le_rfl)),
    fun a ha => (hE a).1 (Subfield.closure_le.2 (fun b hb => (hE b).2 (h' b hb)) ha)⟩
theorem ext1 {E : Subfield d.σ.Q} (h : d.Good E) (u : Matrix (Fin (ν + 1)) (Fin (ν + 1)) d.σ.Q) (hu : ∀ a b, u a b ∈ E)
    (u0 : u.det ≠ 0) :
    ∃ z E', d.Good E' ∧ E ≤ E' ∧ (∀ a, z a ∈ E') ∧ (d.Condition z ∧ isGenericOverSubfield E z) ∧ ENNReal.ofReal η ≤ d.σ.indicatorWeight (u.mulVec z) := by
  obtain ⟨z, a1, a2, a3, hIterPowAckFour, hIterLeAckFive, hIterAckFourLeSix⟩ := d.pick E h.1 h.2 u hu u0
  exact ⟨z, _, d.closure_countable_supported (h.1.union (Set.countable_range z)) (fun a ha => ha.elim (h.2 a) fun ⟨i, e⟩ => e ▸ a2 i),
    fun a ha => Subfield.subset_closure (.inl ha), fun a => Subfield.subset_closure (.inr ⟨a, rfl⟩), ⟨⟨a1, a2, hIterPowAckFour, hIterLeAckFive⟩, a3⟩, hIterAckFourLeSix⟩
theorem exists_generic_block_subfield_tower {E : Subfield d.σ.Q} (h : d.Good E) : ∃ (w : ℕ → CoordSpace d.σ.Q ν) (F : ℕ → Subfield d.σ.Q), F 0 = E ∧ Monotone F ∧
    (∀ n, d.Good (F n)) ∧ (∀ n a, w n a ∈ F (n + 1)) ∧ ∀ n, d.Condition (w n) ∧ isGenericOverSubfield (F n) (w n) := by
  choose w E' g l m s _ using fun E : {E // d.Good E} => d.ext1 E.2 1 (fun a b => by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (by simp)
  let F : ℕ → {E // d.Good E} := Nat.rec ⟨E, h⟩ fun _ E => ⟨E' E, g E⟩
  exact ⟨fun n => w (F n), fun n => (F n).1, rfl, monotone_nat_of_le_succ fun n => l (F n), fun n => (F n).2,
    fun n a => m (F n) a, fun n => s (F n)⟩
theorem exists_block_pair_large_height {E : Subfield d.σ.Q} (h : d.Good E) : ∃ (z : Fin (ν + 1) ⊕ Fin (ν + 1) → CoordSpace d.σ.Q ν) (E' : Subfield d.σ.Q),
    d.Good E' ∧ E ≤ E' ∧ (∀ t a, z t a ∈ E') ∧ (∀ t, d.Condition (z t) ∧ isGenericOverSubfield E (z t)) ∧ ENNReal.ofReal η ≤ d.σ.indicatorWeight (matrixBlock z) := by
  obtain ⟨w, F, hFZero, mono, g, m, s⟩ := d.exists_generic_block_subfield_tower h
  let p : Fin (ν + 1) → CoordSpace d.σ.Q ν := fun a => w a
  let q : Fin ν → CoordSpace d.σ.Q ν := fun i => w (ν + 1 + i)
  have mem : ∀ n k a, n < k → w n a ∈ F k := fun n k a hk => mono (Nat.succ_le_of_lt hk) (m n a)
  have gen : ∀ n, isGenericOverSubfield E (w n) := fun n => generic_over_subfield_of_le (hFZero ▸ mono n.zero_le) (s n).2
  have dp : (Matrix.of p).det ≠ 0 := det_ne_zero_of_successively_generic (fun i => F i) p (fun i j hj a => mem _ _ a hj) fun i => (s i).2
  have dq : ∀ a, (Matrix.of (Fin.cons (p a) q : Fin (ν + 1) → CoordSpace d.σ.Q ν)).det ≠ 0 := fun a =>
    det_ne_zero_of_successively_generic (Fin.cons E fun i : Fin ν => F (ν + 1 + i) : Fin (ν + 1) → Subfield d.σ.Q) _ (fun i j hj b => by
      induction i using Fin.cases with
      | zero => exact absurd hj (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact mem _ _ b (by have := a.isLt; omega)
        | succ j =>
          simp only [Fin.cons_succ]
          exact mem _ _ b (by have : (j : ℕ) < i := Fin.succ_lt_succ_iff.1 hj; omega))
      fun i => by
        induction i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using gen a
        | succ i => simpa only [Fin.cons_succ] using (s _).2
  have top : ∀ n, n < 2 * ν + 1 → ∀ a, w n a ∈ F (2 * ν + 1) := fun n hn a => mem _ _ a hn
  obtain ⟨extElem, E'', g', l', m', s', q'⟩ := d.ext1 (g (2 * ν + 1)) (cofactorPairingMatrix p q)
    (cofactorPairingMatrix_mem_subfield _ p q (fun a b => top _ (by have := a.isLt; omega) b) (fun i b => top _ (by have := i.isLt; omega) b))
    (by rw [det_cofactorPairingMatrix]; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => dq a) (pow_ne_zero _ dp))
  have hELeExt : E ≤ E'' := (hFZero ▸ mono (Nat.zero_le (2 * ν + 1))).trans l'
  refine ⟨Sum.elim p (Fin.cons extElem q), E'', g', hELeExt, ?_, ?_, q'.trans_eq (congrArg _ (matrixBlock_elim_cons_eq_mulVec p q extElem).symm)⟩
  · rintro (a | i) b
    · exact l' (top _ (by have := a.isLt; omega) b)
    · induction i using Fin.cases with
      | zero => simpa only [Sum.elim_inr, Fin.cons_zero] using m' b
      | succ i => simpa only [Sum.elim_inr, Fin.cons_succ] using l' (top _ (by have := i.isLt; omega) b)
  · rintro (a | i)
    · exact ⟨(s _).1, gen _⟩
    · induction i using Fin.cases with
      | zero => simpa only [Sum.elim_inr, Fin.cons_zero] using
          (⟨s'.1, generic_over_subfield_of_le ((hFZero ▸ mono (Nat.zero_le (2 * ν + 1)))) s'.2⟩ : d.Condition extElem ∧ isGenericOverSubfield E extElem)
      | succ i => simpa only [Sum.elim_inr, Fin.cons_succ] using (⟨(s _).1, gen _⟩ : d.Condition (q i) ∧ isGenericOverSubfield E (q i))
theorem flattenFinEquiv (E₀ : Subfield d.σ.Q) (h : (E₀ : Set d.σ.Q).Countable) (h' : ∀ a ∈ E₀, d.toNegligibleNumberFieldFamily.Support2 a) :
    ∃ (z : ℕ → Fin (ν + 1) ⊕ Fin (ν + 1) → CoordSpace d.σ.Q ν) (E : ℕ → Subfield d.σ.Q), (∀ i, E₀ ≤ E i) ∧
      (∀ i j, j < i → ∀ t a, z j t a ∈ E i) ∧
      ∀ i, (∀ t, d.Condition (z i t) ∧ isGenericOverSubfield (E i) (z i t)) ∧ ENNReal.ofReal η ≤ d.σ.indicatorWeight (matrixBlock (z i)) := by
  choose z E' g l m s q using fun E : {E // d.Good E} => d.exists_block_pair_large_height E.2
  let E : ℕ → {E // d.Good E} := Nat.rec ⟨E₀, h, h'⟩ fun _ E => ⟨E' E, g E⟩
  have mono : Monotone fun i => (E i).1 := monotone_nat_of_le_succ fun i => l (E i)
  exact ⟨fun i => z (E i), fun i => (E i).1, fun i => mono i.zero_le, fun i j hj t a => mono (Nat.succ_le_of_lt hj) (m (E j) t a),
    fun i => ⟨s _, q _⟩⟩
theorem algebraicIndependent_tail_of_generic {L S : Type} [Field L] [CommRing S] [Algebra S L] (inj : Function.Injective (algebraMap S L)) {E : Subfield L}
    (hS : ∀ a, algebraMap S L a ∈ E) {z : CoordSpace L ν} (h0 : z 0 = 1) (h : isGenericOverSubfield E z) : AlgebraicIndependent S (z ∘ Fin.succ) := by
  refine algebraicIndependent_iff.2 fun b hb => ?_
  have h1 : ∀ (M : Type) [CommRing M] [Algebra S M] (y : Fin (ν + 1) → M), y 0 = 1 → aeval y (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * rename Fin.succ (homogeneousComponent i b)) =
        aeval (y ∘ Fin.succ) b := fun M _ _ y hy => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hy, one_pow, one_mul, aeval_rename]
  have h2 := h (MvPolynomial.map (algebraMap S L) _) b.totalDegree (IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun i hi => by
    have := (isHomogeneous_X_pow (R := S) (0 : Fin (ν + 1)) (b.totalDegree - i)).mul
      ((homogeneousComponent_isHomogeneous i b).rename_isHomogeneous (f := Fin.succ))
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this) _) (fun α => by rw [coeff_map]; exact hS _)
    ((eval_map _ _ _).trans ((h1 L z h0).trans hb))
  have := h1 (MvPolynomial (Fin ν) S) (Fin.cons 1 X) rfl
  rw [(map_eq_zero_iff _ (map_injective _ inj)).1 h2, map_zero] at this
  exact (aeval_X_left_apply b).symm.trans this.symm
theorem linear_independent_of_cover {L : Type} [Field L] (κ : Subfield L) (z : ℕ → CoordSpace L ν) (E : ℕ → Subfield L) (h0 : ∀ i, κ ≤ E i ∧ z i 0 = 1)
    (h1 : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, isGenericOverSubfield (E i) (z i)) (n : ℕ) :
    AlgebraicIndependent κ fun p : Fin n × Fin ν => z p.1 p.2.succ := by
  induction n with
  | zero => exact algebraicIndependent_empty_type
  | succ n ih =>
    have le : Algebra.adjoin κ (Set.range fun p : Fin n × Fin ν => z p.1 p.2.succ) ≤
        ((E n).toIntermediateField fun c : κ => (h0 n).1 c.2).toSubalgebra :=
      Algebra.adjoin_le (Set.range_subset_iff.2 fun p => h1 n _ p.1.2 _)
    have := (ih.sumElim (algebraicIndependent_tail_of_generic Subtype.val_injective (fun a => le a.2) (h0 n).2 (h n))).comp
      (fun p : Fin (n + 1) × Fin ν => Fin.lastCases (motive := fun _ => Fin ν ⊕ Fin n × Fin ν) (.inl p.2) (fun i => .inr (i, p.2)) p.1)
      (by
        rintro ⟨i, a⟩ ⟨j, b⟩ e
        cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp_all)
    convert this using 1
    funext ⟨i, a⟩
    cases i using Fin.lastCases <;> simp
theorem null (hs : 0 < s) : ∃ (b₀ : ℕ) (A : Fin (ν + 1) → Fin (ν + 1) → ProjPolynomial d.σ.Q ν) (e : ∀ O : ValuationSubring d.σ.Q, O.ValueGroup) (c : ℝ≥0∞),
    (∀ j, X j ^ b₀ = ∑ i, A j i * d.Φ i) ∧ c ≠ ⊤ ∧ ResidueBox d.σ e c ∧
      ∀ O, 1 ≤ e O ∧ (∀ a, HasCoeffValuationBound O (d.Φ a) (e O)) ∧ ∀ a b, HasCoeffValuationBound O (A a b) (e O) := by
  classical
  obtain ⟨E, hE⟩ := d.toNegligibleNumberFieldFamily.exists_subfield_iff_supportedOn
  obtain ⟨M, q, -, hq⟩ := exists_homogeneous_power_identity d.Φ s d.hom d.hTrivialZero
  obtain ⟨π, hπ⟩ := (Algebra.linearMap E d.σ.Q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  replace hπ : ∀ c : E, π c = c := LinearMap.congr_fun hπ
  obtain ⟨A, hA⟩ : ∃ A : Fin (ν + 1) → Fin (ν + 1) → ProjPolynomial d.σ.Q ν, ∀ a b α, (A a b).coeff α = π ((q a b).coeff α) :=
    ⟨fun a b => ∑ α ∈ (q a b).support, monomial α (π ((q a b).coeff α) : d.σ.Q), fun a b α => by
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with h
      exacts [rfl, by simp [notMem_support_iff.1 h]]⟩
  let P : Option (Fin (ν + 1) ⊕ Fin (ν + 1) × Fin (ν + 1)) → ProjPolynomial d.σ.Q ν := fun o => o.elim 1 (Sum.elim d.Φ fun p => A p.1 p.2)
  let t : (Σ o, (P o).support) → d.σ.Q := fun x => (P x.1).coeff x.2
  have hPlaceProp : ∀ O o, HasCoeffValuationBound O (P o) (maxValuation2 O t) := fun O o α => (em _).elim (fun h => InfiniteDepthScaling.valuation_le_sup_valuation O t ⟨o, α, h⟩) fun h => by
    rw [notMem_support_iff.1 h, map_zero]; exact zero_le
  refine ⟨M + s, A, fun O => maxValuation2 O t, _, fun j => MvPolynomial.ext _ _ fun α => ?_, d.toNegligibleNumberFieldFamily.tuple_height_ne_top_of_coordinates t ?_,
    ⟨_, inferInstance, t, fun e => ?_, fun _ => rfl, le_rfl⟩, fun O => ⟨by simpa [P] using hPlaceProp O none 0,
      fun a => hPlaceProp O (some (.inl a)), fun a b => hPlaceProp O (some (.inr (a, b)))⟩⟩
  · have m : (X j ^ (M + s) : ProjPolynomial d.σ.Q ν).coeff α ∈ E := by rw [coeff_X_pow]; split_ifs; exacts [one_mem _, zero_mem _]
    refine (congrArg Subtype.val (hπ ⟨_, m⟩)).symm.trans ?_
    simp only [← hq j, coeff_sum, coeff_mul, map_sum, AddSubmonoidClass.coe_finset_sum, hA]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl   fun x _ => ?_
    rw [mul_comm, mul_comm (π _ : d.σ.Q)]
    exact congrArg Subtype.val (π.map_smul ⟨_, (hE _).2 (d.coef   i x.2)⟩ _)
  · rintro ⟨_ | a | p, α, h⟩
    exacts [(hE _).1 (show (1 : ProjPolynomial d.σ.Q ν).coeff α ∈ E by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]),
      d.coef a α, (hE _).1 (show (A p.1 p.2).coeff α ∈ E from hA _ _ _ ▸ (π _).2)]
  · simpa [t, P] using congrFun e ⟨none, 0, by simp [P]⟩
end Data2
theorem coeff_mem_of_generatorProduct {L : Type} [Field L] {E : Subfield L} {Φ : Fin (ν + 1) → ProjPolynomial L ν} (h : ∀ a α, (Φ a).coeff α ∈ E) {a b : ℕ}
    {g : ProjPolynomial L ν} (hg : isFormMonomial Φ a b g) (α) : g.coeff α ∈ E := by
  choose Ψ hΨ using fun a => (mem_range_map_iff_coeffs_subset (f := E.subtype) (x := Φ a)).2 fun c e =>
    (mem_coeffs_iff.1 e).elim fun α e => ⟨⟨_, h a α⟩, e.2.symm⟩
  obtain ⟨p, q, rfl⟩ := hg
  rw [show (∏ i, Φ (p i)) * ∏ i, X (q i) = MvPolynomial.map E.subtype ((∏ i, Ψ (p i)) * ∏ i, X (q i)) by simp [hΨ], coeff_map]
  exact Subtype.prop _
theorem det_eval_basis_ne_zero2 {L ι : Type} [Field L] [Fintype ι] [DecidableEq ι] {n m : ℕ} (ε : ι ≃ Fin n)
    (g : Basis ι L (homogeneousSubmodule (Fin (ν + 1)) L m)) (E : ℕ → Subfield L) (z : ℕ → CoordSpace L ν)
    (hc : ∀ i a α, (g a : ProjPolynomial L ν).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i) (h : ∀ i, isGenericOverSubfield (E i) (z i)) :
    (Matrix.of fun α i => eval (z (ε i)) (g α : ProjPolynomial L ν)).det ≠ 0 := by
  have l : LinearIndependent L fun a => (g a : ProjPolynomial L ν) := g.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have := eval_matrix_det_ne_zero _ (l.comp _ ε.symm.injective) (fun i => (g _).2) (fun i => E i) (fun i => z i) (fun i a => hc i _)
    (fun i j => hz i j) fun i => h i
  rw [← Matrix.det_submatrix_equiv_self ε] at this
  simpa [Matrix.submatrix] using this

end
end SupportingContext.HeightAndValuationLemmas
