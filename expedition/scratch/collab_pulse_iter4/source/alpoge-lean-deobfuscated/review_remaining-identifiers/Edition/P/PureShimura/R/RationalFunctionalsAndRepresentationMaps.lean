/- Reading edition
Develops how ℚ-linear functionals and ring maps interact with rational matrices and a
linear combination map from coordinates to matrices, then combines these to obtain
rational trace identities tied to the Killing form.
-/

import P.PureShimura.L.LieRepresentationLiftLemmas
import P.PureShimura.I.IntertwinerSubalgebraCyclicSpans
import P.PureShimura.T.TotallyRealScalarRestriction
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ScalarDescent
open Matrix Finset SubmoduleModel PureShimura2.L PureShimura2.Top.U
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum Pair)
open SubdataAndModularForms (hPolar)
open E.Estimates31 (adCentralizer mem_centralizer_iff3)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem evalRight {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem matrix_mem_of_rat_functionals (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, hqMem3 R (X.map φ) ∈ W) : X ∈ W :=
  evalRight (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem map_real_mul_rat (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * hqMem3 R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, hqMem3, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem map_rat_mul_real (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (hqMem3 R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, hqMem3, map_sum, pm]
theorem functional_comp_ratMatrix_mulVec (φ : R →ₗ[ℚ] ℚ) (x : Vec2 b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (hqMem3 R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, hqMem3, map_sum, pm]
theorem map_commute_of_commute_cast (φ : R →ₗ[ℚ] ℚ) {X : SquareMatrix m R} {A : SquareMatrix m ℚ} (h : X * hqMem3 R A = hqMem3 R A * X) : X.map φ * A = A * X.map φ := by
  rw [← map_real_mul_rat, h, map_rat_mul_real]
variable (R) in
def ratMatrixAlgHom : SquareMatrix m ℚ →ₐ[ℚ] SquareMatrix m R := (Algebra.ofId ℚ R).mapMatrix
theorem ratMatrix_eq_mapMatrix (A : SquareMatrix m ℚ) : hqMem3 R A = ratMatrixAlgHom R A := rfl
theorem ratMatrix_map_ringHom (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (hqMem3 R A).map τ = hqMem3 R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem ratMatrix_mem_adjoin {a x : SquareMatrix m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : hqMem3 R x ∈ Algebra.adjoin R {hqMem3 R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {hqMem3 R a}).restrictScalars ℚ).comap (ratMatrixAlgHom R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem map_functional_mem_adjoin (φ : R →ₗ[ℚ] ℚ) {a : SquareMatrix m ℚ} {x : SquareMatrix m R} (h : x ∈ Algebra.adjoin R {hqMem3 R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : SquareMatrix m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [ratMatrix_eq_mapMatrix, ← map_pow, show φ.mapMatrix (P.coeff i • ratMatrixAlgHom R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem mem_adjoin_of_mem_adjoin_mul_self {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem transpose_mul_eq_of_mem_adjoin_sq {S : Type} [CommRing S] {ψ a x : SquareMatrix m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, commute_of_mem_adjoin (commute_of_mem_adjoin rfl p).symm q]
variable (R) in
def linearCombo2 (ρ : Fin b → SquareMatrix m ℚ) : Vec2 b R →ₗ[R] SquareMatrix m R := Fintype.linearCombination R fun k => hqMem3 R (ρ k)
section
variable (ρ : Fin b → SquareMatrix m ℚ)
theorem repCombination_apply (u : Vec2 b R) : linearCombo2 R ρ u = ∑ k, u k • hqMem3 R (ρ k) := rfl
theorem ratMatrix_sum_smul_eq_repCombination (x : Vec2 b ℚ) : hqMem3 R (∑ k, x k • ρ k) = linearCombo2 R ρ (padicVal R x) := Matrix.ext fun i j => by simp [repCombination_apply, hqMem3, padicVal, Matrix.sum_apply]
theorem map_functional_repCombination (φ : R →ₗ[ℚ] ℚ) (u : Vec2 b R) : (linearCombo2 R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [repCombination_apply, hqMem3, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem map_ringHom_repCombination (τ : R →+* R') (u : Vec2 b R) : (linearCombo2 R ρ u).map τ = linearCombo2 R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [repCombination_apply, hqMem3, Matrix.sum_apply]
theorem repCombination_single (k) : linearCombo2 R ρ (Pi.single k 1) = hqMem3 R (ρ k) := by simp [linearCombo2]
theorem repCombination_mulVec (S : Matrix (Fin b) (Fin c) R) (x : Vec2 c R) : linearCombo2 R ρ (S *ᵥ x) = ∑ k, x k • linearCombo2 R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem ratio_scalar_descends {ρ' : Fin c → SquareMatrix d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * hqMem3 R (ρ' k) = linearCombo2 R ρ (Sᵀ k) * W) (x : Vec2 c R) : W * linearCombo2 R ρ' x = linearCombo2 R ρ (S *ᵥ x) * W := by
  simp only [repCombination_mulVec, repCombination_apply ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def weightedProductSum : Subalgebra R (SquareMatrix b R × SquareMatrix m R) where
  carrier := {x | ∀ u, linearCombo2 R ρ (x.1 *ᵥ u) = x.2 * linearCombo2 R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem map_ringHom_mem_intertwiner (τ : R →+* R') {X Y} (h : (X, Y) ∈ weightedProductSum R ρ) : (X.map τ, Y.map τ) ∈ weightedProductSum R' ρ := fun u => by
  rw [repCombination_mulVec, repCombination_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← ratMatrix_map_ringHom τ, ← Matrix.map_mul, ← repCombination_single, ← h, map_ringHom_repCombination, mulVec_single_one]; rfl
variable {ρ} in
theorem lie_statement_of_inputs {B : Fin b → SquareMatrix m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : SquareMatrix m R} (e : ∀ u, x * linearCombo2 R ρ u = y * linearCombo2 R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← castMatrix_one4, ← h]
  simp only [ratCastMatrix_sum, castMatrix_mul6, mul_sum, ← mul_assoc, ← repCombination_single, e]
end
variable {D : Datum2} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ} {y v : Vec2 D.n ℝ}
theorem map_functional_mem_centralizer (φ : R →ₗ[ℚ] ℚ) {X : SquareMatrix D.n R} (h : X ∈ adCentralizer D.L R) : X.map φ ∈ boundedIntegralGeneratorData D := fun x => map_commute_of_commute_cast φ (ad_ratCast_eq_ratCastMatrix_ad (R := R) x ▸ mem_centralizer_iff3.1 h _)
theorem twisted_killing_eq_of_weight (h : weightAt D.L y v) (u) : u ⬝ᵥ D.twistedKillingForm y *ᵥ v = u ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v := by rw [PrimeFiltrationFamily.twisted_killing_pairing_eq, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem mem_pp_iff_weight (h : y ∈ D.X) : v ∈ D.pp y ↔ weightAt D.L y v := ⟨fun k => isOdd_iff_ad_sq.2 (ad_sq_on_pp_eq_neg h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (isOdd_iff_ad_sq.1 k))⟩⟩
theorem exists_rat_trace_of_bracket_span {T : SquareMatrix D.n ℝ} {r : Vec2 D.n ℝ →ₗ[ℝ] SquareMatrix m ℝ} (monoElt : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : SquareMatrix m ℝ} (l : ℝ)
    (hIdem4 : E * E = E) (hCommE2 : ∀ x, T *ᵥ x = x → Commute (r x) E) (hCommZeta : ∀ x, Commute (r x) ζ) (hCommEZeta : Commute E ζ) {𝔭 : Set (Vec2 D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [monoElt, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← monoElt, (h v p).2, map_zero])).smul_right l).add_right (hCommZeta v)).mul_right (hCommE2 v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((hCommE2 _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right hCommEZeta).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (exists_rat_trace_of_commute_cube_neg (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (hCommE2 v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((hCommE2 y f).symm.smul_right l).add_right hCommEZeta).eq, mul_assoc _ E, hIdem4, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (hCommZeta v).mul_right (hCommE2 v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem repCombination_bracket (x y : Vec2 D.n R) : linearCombo2 R ρ (ad D.L R x *ᵥ y) = linearCombo2 R ρ x * linearCombo2 R ρ y - linearCombo2 R ρ y * linearCombo2 R ρ x := sum_ad_smul_eq_commutator _ (fun i j => by
  simpa only [ratMatrix_eq_mapMatrix, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (ratMatrixAlgHom R) (p.lie i j).1) x y
omit p in
theorem cast_transpose_mul_eq_neg_of_skew {x : SquareMatrix m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (hqMem3 R x)ᵀ * hqMem3 R ψ = -(hqMem3 R ψ * hqMem3 R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (ratMatrixAlgHom R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem repCombination_transpose_skew (x : Vec2 D.n R) : (linearCombo2 R ρ x)ᵀ * hqMem3 R ψ = -(hqMem3 R ψ * linearCombo2 R ρ x) := by
  simp only [repCombination_apply, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => cast_transpose_mul_eq_neg_of_skew (R := R) (p.lie k k).2.1]
theorem repCombination_commute_center (x : Vec2 D.n R) : Commute (linearCombo2 R ρ x) (hqMem3 R a) := repCombination_apply ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (ratMatrixAlgHom R)) _
theorem hat : ∃ ω ∈ boundedIntegralGeneratorData D, (hqMem3 R ω, hqMem3 R a * hqMem3 R a) ∈ weightedProductSum R ρ ∧ ∀ X ∈ adCentralizer D.L R, ∃ Y ∈ Algebra.adjoin R {hqMem3 R a * hqMem3 R a}, (X, Y) ∈ weightedProductSum R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (hqMem3 R ω, hqMem3 R a * hqMem3 R a) ∈ weightedProductSum R ρ := fun u => by
    rw [repCombination_mulVec, repCombination_apply, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← castMatrix_mul6, ← castMatrix_mul6, ← h, ratMatrix_sum_smul_eq_repCombination]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (matrix_mem_of_rat_functionals (Algebra.adjoin R {hqMem3 R ω}).toSubmodule fun φ => ratMatrix_mem_adjoin (k (map_functional_mem_centralizer φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, aeval_pair_mem3 this P⟩
theorem fixed_iff_commute_idempotent (i) (u : Vec2 D.n R) : hqMem3 R (t i) *ᵥ u = u ↔ Commute (linearCombo2 R ρ u) (hqMem3 R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => evalRight (W := LinearMap.eqLocus (LinearMap.mulRight R (hqMem3 R (e i)) ∘ₗ linearCombo2 R ρ) (LinearMap.mulLeft R (hqMem3 R (e i)) ∘ₗ linearCombo2 R ρ)) fun φ =>
    (ratMatrix_sum_smul_eq_repCombination (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← functional_comp_ratMatrix_mulVec, h])) (ratMatrixAlgHom R) : Commute (linearCombo2 R ρ _) _),
  fun h => evalRight (W := LinearMap.eqLocus (hqMem3 R (t i)).mulVecLin .id) fun φ => (ratCastMatrix_mulVec _ _).trans (congrArg (padicVal R) ((k (φ ∘ u)).2
    (map_functional_repCombination ρ φ u ▸ map_commute_of_commute_cast φ h)))⟩
theorem exists_pos_rat_trace_eq_killing (hy : y ∈ D.X) (f : ∀ i, reindexRat (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, reindexRat (t i) v = v →
    (rhoCombination ρ v ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, reindexRat (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, rhoCombination]⟩
  push Not at o
  obtain ⟨i, v₀, a0, hVCondition, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, realSquareMatrix (t i) *ᵥ v = v → (linearCombo2 ℝ ρ v ^ 2 * realSquareMatrix (e i)).trace = q * (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (realSquareMatrix (t i)).mulVecLin .id
  have hT : harm D.L (realSquareMatrix (t i)) := realMatrix_mul_ad_eq_ad_mul (p.inv i).1.2.2
  have hθ := isAut_involution (mem_periods_of_mem_domain hy).1
  have hTiFixesY : realSquareMatrix (t i) *ᵥ y = y := f i
  have s : ∀ c, twistMatrix D.L y *ᵥ c = c → realSquareMatrix (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(mem_pp_iff_weight hy).2 ((hθ.monoElt _ _).trans (by rw [a, (mem_pp_iff_weight hy).1 m.1, ad_neg, neg_mulVec])), (hT.monoElt _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have hCommE2 := fun x => (fixed_iff_commute_idempotent (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), twistMatrix D.L y *ᵥ x = x ∧ realSquareMatrix (t i) *ᵥ x = x ∧
      (linearCombo2 ℝ ρ x * linearCombo2 ℝ ρ y * realSquareMatrix (e i)).trace = q * (x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.monoElt _ _).trans (by rw [(mem_pp_iff_weight hy).1 a.1, (mem_pp_iff_weight hy).1 b.1, ad_neg, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.monoElt _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y involution_mulVec_self hTiFixesY v a
      have hTraceSwap : ∀ X, (linearCombo2 ℝ ρ v * X * realSquareMatrix (e i)).trace = (X * linearCombo2 ℝ ρ v * realSquareMatrix (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (hCommE2 v a.2).symm
      have s2 : (linearCombo2 ℝ ρ (ad D.L ℝ v *ᵥ y) * linearCombo2 ℝ ρ w * realSquareMatrix (e i)).trace = (linearCombo2 ℝ ρ w * linearCombo2 ℝ ρ (ad D.L ℝ v *ᵥ y) * realSquareMatrix (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (linearCombo2 ℝ ρ w * Y).trace) (hCommE2 _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (linearCombo2 ℝ ρ w * Y * realSquareMatrix (e i)).trace) (repCombination_bracket p v y)
      have := hTraceSwap (linearCombo2 ℝ ρ w * linearCombo2 ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, killing_symm _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [killing_ad_mulVec_left, repCombination_bracket p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (PrimeFiltrationFamily.twisted_killing_posDef hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ PrimeFiltrationFamily.twisted_killing_pairing_eq _ x ▸ o x m)
  obtain ⟨hYSubCondition, hYSubAux, hYSubConclusion⟩ := k y' m
  have c : ∀ v ∈ 𝔭, realSquareMatrix (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, involution_mulVec_self, hYSubCondition]) (by rw [mulVec_sub, hTiFixesY, hYSubAux]) v a
    have := (PrimeFiltrationFamily.twisted_killing_posDef hy).dotProduct_mulVec_pos n
    rw [star_trivial, twisted_killing_eq_of_weight ((mem_pp_iff_weight hy).1 b.1), killing_ad_mulVec_left, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have hMappedCommute := Commute.map (p.inv i).2.2.2.2.2.1.symm ratMatrixToRealHom
  have hIdem4 : realSquareMatrix (e i) * realSquareMatrix (e i) = realSquareMatrix (e i) := (map_mul ratMatrixToRealHom _ _).symm.trans (congrArg ratMatrixToRealHom (p.inv i).2.2.2.1)
  obtain ⟨firstWitness, e1⟩ := exists_rat_trace_of_bracket_span (repCombination_bracket p) 2 hIdem4 hCommE2 (fun x => commute_of_mem_adjoin (repCombination_commute_center p x) p.cm.2.2.2.2.2.1) (commute_of_mem_adjoin hMappedCommute p.cm.2.2.2.2.2.1) (by
    have : Commute (doubledPeriodMatrix ρ z y) (realSquareMatrix (e i)) := (commute_doubledPeriodMatrix p hMappedCommute (hCommE2 y hTiFixesY).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 hIdem4, pow_succ', mul_assoc, show doubledPeriodMatrix ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m hTiFixesY hYSubAux c
  obtain ⟨secondWitness, e2⟩ := exists_rat_trace_of_bracket_span (r := adLinear D.L ℝ) ad_bracket_eq_commutator 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← ad_eq_ad_linear] using (mem_periods_of_mem_domain hy).1) m hTiFixesY hYSubAux c
  rw [one_pow, one_mul, mul_one, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ← killing_eq_trace_ad_mul] at e2
  refine ⟨firstWitness / 4 / secondWitness, ?_⟩
  push_cast
  rw [← e1, hYSubConclusion, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (PrimeFiltrationFamily.twisted_killing_posDef hy).dotProduct_mulVec_pos n'
    rw [star_trivial, PrimeFiltrationFamily.twisted_killing_pairing_eq, hYSubCondition, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), killing_symm, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, hVCondition⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((ad_sq_on_pp_eq_neg hy a0).symm.trans (by rw [ad_mul_vec_antisymm y v₀, b, neg_zero, mulVec_zero]))
variable (k : IsPositiveDefiniteAt ρ ψ z y)
include k
theorem neg2 (a0 : a ≠ 0) {P : SquareMatrix m ℝ} {c : ℝ} (h : realSquareMatrix a * realSquareMatrix a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, hWitness⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at hWitness
  have k : (realSquareMatrix ψ * expPeriod ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := realSquareMatrix a *ᵥ P *ᵥ v) fun e => hWitness (mulVec_injective_of_isUnit
    ((kerFixedField p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map ratMatrixToRealHom) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (realSquareMatrix a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, transpose_mul_form_neg p, neg_mul,
    mul_assoc, (commute_copyTailWeight p (.refl _) (commute_productMultiplicity_a p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (realSquareMatrix a), mulVec_mulVec _ (realSquareMatrix a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos hWitness).le
theorem exists_partition_of_unity (s : ∀ c : SquareMatrix m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (hyPos : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → SquareMatrix m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → Vec2 m ℚ) →ₗ[ℚ] Vec2 m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases invariant_subspace_trivial p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, reindexRat (t 0) u = u := fun u => (fixed_iff_commute_idempotent p 0 u).2 (by simp [repCombination_apply, r, ratCastMatrix_zero])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (hyPos (eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ scaleFactor5.SpanProjection.basePoint_mem (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((PrimeFiltrationFamily.twisted_killing_posDef scaleFactor5.SpanProjection.basePoint_mem).dotProduct_mulVec_pos n)).ne' ((congrArg _ (twisted_killing_eq_of_weight (isOdd_ad_self D.mem w) _)).trans
      (this.symm.trans (by simp [r, realSquareMatrix])))
  choose v hWitness using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (hWitness j) i⟩

end PureShimura2.ModularFunctionBounds.ScalarDescent
