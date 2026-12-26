/- Reading edition
Relates a p-adic valuation ring embedded in ℂ to Galois action and torus matrices, proving
integrality of matrix products, descent of rational height matrices to diagonal torus
form, and uniqueness of commuting sections.
-/

import P.PureShimura.F.FrameMatricesAndBracketMorphisms
import P.PureShimura.P.PadicChartAndGaugeBasicLemmas
import P.PureShimura.E.EigenspaceSumsAndKillingOrthogonality

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel LatticeModel.K LatticeModel.A Complex
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt IsBoundedIsogeny PreservesIntegralityOnKernel)
variable {p : ℕ}

def toComplex2 (e : Loc p) : e.W →+* ℂ := e.w.V.subtype.comp e.ι
theorem embedding_injective3 (e : Loc p) : Function.Injective (toComplex2 e) := Subtype.val_injective.comp (iota_injective2 e)
theorem embed_frobenius_eq_galois (e : Loc p) (w) : toComplex2 e (e.frobeniusOnValuationRing w) = e.v.σ (toComplex2 e w) := e.hK.1 w.1
theorem embed_mem_valuation_ring (e : Loc p) (w) : toComplex2 e w ∈ e.w.V := (e.ι w).2
theorem huSpec3 (k : LocalRingLiftAxioms) {ι a b : Type} [Finite ι] [Finite a] [Finite b] (R : ι → Matrix a b ℂ → Prop) (u : ∀ i M M', R i M → R i M' → M = M')
    (s : ∀ i M (σ : IsIntegralAutomorph), R i M → R i (M.map σ)) : ∃ c, ∀ p (e : Loc p), c < p → ∀ i M, R i M → ∃ M₀ : Matrix a b e.W, M₀.map (toComplex2 e) = M := by
  have : ∀ t : ι × a × b, ∃ c, ∀ M, R t.1 M → ∀ p (e : Loc p), c < p → ∃ w, toComplex2 e w = M t.2.1 t.2.2 := fun t => by
    by_cases! h : ∃ M, R t.1 M
    · obtain ⟨M, h⟩ := h
      obtain ⟨q, f⟩ := exists_rat_of_galois_fixed fun σ => congrFun₂ (u _ _ _ (s _ _ σ h) h) t.2.1 t.2.2
      exact (k.1 _ (f ▸ isAlgebraic_algebraMap q)).imp fun c g M' h' => u _ _ _ h h' ▸ g
    · exact ⟨0, fun M g => (h M g).elim⟩
  choose c h using this
  obtain ⟨c', g⟩ := Finite.exists_le c
  refine ⟨c', fun p e l i M r => ?_⟩
  choose w f using fun x y => h (i, x, y) M r p e ((g _).trans_lt l)
  exact ⟨of w, Matrix.ext f⟩
theorem map_select_block {R R' : Type} [CommRing R] [CommRing R'] {l : ℕ} (φ : R →+* R') (u : Fin l → Rˣ) (w) :
    φ (selectCoordinateBlock u w) = (selectCoordinateBlock (fun k => Units.map (φ : R →* R') (u k)) w).1 := by
  change (Units.map (φ : R →* R') _).1 = _
  simp only [selectCoordinateBlock, map_prod, map_zpow]
theorem select_block_fixed {R : Type} [CommRing R] {l : ℕ} {φ : R →+* R} {u : Fin l → Rˣ} (h : ∀ k, φ (u k) = u k) (w) : φ (selectCoordinateBlock u w) = selectCoordinateBlock u w := by
  rw [map_select_block, show (fun k => Units.map (φ : R →* R) (u k)) = u from funext fun k => Units.ext (h k)]
theorem torusMatrix_map {R R' : Type} [CommRing R] [CommRing R'] {n l : ℕ} (H : WeightedLieData n l) (φ : R →+* R') (u : Fin l → Rˣ) :
    (torusElement2 H u).map φ = torusElement2 H fun k => Units.map φ (u k) := by simp only [torusElement2, diagonal_map (map_zero φ), map_select_block]
theorem projection_zero_of_neg_eigenvector (e : Loc p) : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 e.v.hp.1.ne_zero
theorem branchSelector (w : boundedFiberWitnesses) (e : Loc p) {c : ℂ} (m : c ∈ e.K) (z : c ≠ 0) (s : e.v.σ c = c) :
    ∃ (k : ℤ) (u : e.Wˣ), e.frobeniusOnValuationRing u = u ∧ c = toComplex2 e u * p ^ (-k) := by
  have := (w.2 p e).1.1
  obtain ⟨-, pa, hPa, -⟩ := exists_rat_point_near w e
  have k : ∀ a : e.W, toComplex2 e a ≠ 0 → ∃ (j : ℕ) (u : e.Wˣ), toComplex2 e a = toComplex2 e u * p ^ j := fun a h => by
    obtain ⟨j, b, f, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := a) (x := p) (fun o => h (o ▸ map_zero _))
      fun o => hPa.ne_top (Ideal.span_singleton_eq_top.2 o)
    exact ⟨j, (isUnit_of_not_p_dvd pa hPa f).unit, by simp [mul_comm]⟩
  obtain ⟨j, u, f⟩ : ∃ (k : ℤ) (u : e.Wˣ), c = toComplex2 e u * p ^ (-k) := (e.W.mem_or_inv_mem ⟨c, m⟩).elim
    (fun h => let ⟨j, u, f⟩ := k ⟨_, h⟩ z; ⟨-j, u, f.trans (by simp)⟩) fun h => by
      obtain ⟨j, u, f⟩ := k ⟨_, h⟩ (inv_ne_zero z)
      exact ⟨j, u⁻¹, inv_injective (f.trans (by simp [mul_comm]))⟩
  refine ⟨j, u, embedding_injective3 e (mul_right_cancel₀ (zpow_ne_zero (-j) (projection_zero_of_neg_eigenvector e)) ?_), f⟩
  rw [embed_frobenius_eq_galois, ← f, ← s, f, map_mul, map_zpow₀, map_natCast]
theorem valuation_unit_mul_pow2 (e : Loc p) (u : e.Wˣ) (k : ℤ) : e.w.V.valuation (toComplex2 e u * p ^ k) = e.w.V.valuation p ^ k ∧ (toComplex2 e u * p ^ k ∈ e.w.V ↔ 0 ≤ k) := by
  have a : e.w.V.valuation (toComplex2 e u * p ^ k) = e.w.V.valuation p ^ k := by
    rw [map_mul, map_zpow₀, show e.w.V.valuation (toComplex2 e u) = 1 from (e.w.V.valuation_eq_one_iff _).1 (u.isUnit.map e.ι), one_mul]
  exact ⟨a, by rw [← e.w.V.valuation_le_one_iff, a, zpow_le_one_iff_right_of_lt_one₀ ((e.w.V.valuation.pos_iff).2 (projection_zero_of_neg_eigenvector e)) e.w.lt]⟩
theorem den_eq_one_of_mem_valuationRing (e : Loc p) {q : ℚ} {j : ℕ} (N : ℕ) (h : (((p ^ j : ℕ) : ℚ) * q).den = 1) (m : (p : ℂ) ^ N * q ∈ e.w.V) :
    (((p ^ N : ℕ) : ℚ) * q).den = 1 := by
  generalize f : ((p ^ N : ℕ) : ℚ) * q = r
  replace m : (r : ℂ) ∈ e.w.V := by simpa [← f] using m
  have p1 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)
  have d : r.den ∣ p ^ j := Int.natCast_dvd_natCast.1 (by
    convert Rat.den_dvd (p ^ N * (((p ^ j : ℕ) : ℚ) * q).num) (p ^ j : ℕ)
    rw [Rat.divInt_eq_div, Int.cast_mul, Rat.coe_int_num_of_den_eq_one h, ← f]
    push_cast
    field_simp)
  refine Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right _ (e.v.hp.1.coprime_iff_not_dvd.2 fun ⟨c, g⟩ => ?_).symm) d
  obtain ⟨a, b, t⟩ := r.isCoprime_num_den
  refine absurd ((valuation_unit_mul_pow2 e 1 (-1)).2.1 ?_) (by norm_num)
  have t1 : (a * r.num + b * (p * c) : ℂ) = 1 := by rw [g] at t; exact_mod_cast t
  have t2 : (r * (p * c) : ℂ) = r.num := by have := r.mul_den_eq_num; rw [g] at this; exact_mod_cast this
  rw [Units.val_one, map_one, one_mul, _root_.zpow_neg_one, inv_eq_of_mul_eq_one_right (show (p : ℂ) * ((a * r + b) * c) = 1 by linear_combination t1 + a * t2)]
  exact mul_mem (add_mem (mul_mem (intCast_mem _ _) m) (intCast_mem _ _)) (natCast_mem _ _)

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {τ : SquareMatrix D.n ℚ} {ν : Fin e.l₀ → ℤ} {u : Fin e.l₀ → e.Wˣ} {h : Vec2 D.n ℂ}
theorem mul_apply_mem {T a b c : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {M' : Matrix b c ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i j, M' i j ∈ A) (i j) : (M * M') i j ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _ _)
theorem mulVec_mem_subring2 {T a b : Type} [Fintype b] [SetLike T ℂ] [SubringClass T ℂ] {A : T} {M : Matrix a b ℂ} {x : b → ℂ}
    (h : ∀ i j, M i j ∈ A) (h' : ∀ i, x i ∈ A) (i) : (M *ᵥ x) i ∈ A := sum_mem fun _ _ => mul_mem (h _ _) (h' _)
theorem rational_period_map_of_height {d} (k : IsBoundedIsogeny D D d τ) : RationalPeriodMap D.L D.L (ratMatrixToComplex τ) := bracket_morphism_iff_ad.2 (B.isHom_intMatrixToReal (Rat.castHom ℂ) k.2.1.1)
variable (e) in
structure HasLocalProductExpansion : Prop where
  w : boundedFiberWitnesses
  d : termModel D e.𝔱 e.H₀ e.P₀
  P : ∃ P P' : SquareMatrix D.n e.W, netParams e P = e.P₀ ∧ netParams e P' = e.P₀⁻¹
variable (e τ ν u) in
def extendedDegree : Prop := (∀ k, e.frobeniusOnValuationRing (u k) = u k) ∧
  ratMatrixToComplex τ * e.P₀ = e.P₀ * diagonal fun j => toComplex2 e.toLoc (selectCoordinateBlock u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))
theorem torusElement_mem_of_fixed {u : Fin e.l → e.Wˣ} (h : ∀ k, e.frobeniusOnValuationRing (u k) = u k) : torusElement2 e.H u ∈ frobeniusFixedTorus e :=
  ⟨SecondAuxIndex.torusElement_mem_torus u, (torusMatrix_map _ _ _).trans (congrArg _ (funext fun k => Units.ext (h k)))⟩
theorem extendedDegree.fin {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {V ν' u' N} (w : IsWeightVector e.H e.H₀ (netParams e F * e.P₀) V) (i : IsUnit e.P₀) (g : extendedDegree e τ ν u) (g' : extendedDegree e e.δ ν' u') (m : V *ᵥ ν' = e.μ)
    (b : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ (N : ℕ)) :
    ∃ t ∈ frobeniusFixedTorus e, (p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex (τ * e.δ ^ N)) = netParams e (t * diagScale p e.H e.μ N (V *ᵥ ν) e.W * F) := by
  refine ⟨_, torusElement_mem_of_fixed (u := fun k => selectCoordinateBlock (u * u' ^ N) (V k)) fun k => select_block_fixed (fun k => by simp [g.1, g'.1]) _, ?_⟩
  have k : ratMatrixToComplex (e.δ ^ N) * e.P₀ = _ := (congrArg (· * _) (map_pow (Rat.castHom ℂ).mapMatrix _ _)).trans (SemiconjBy.pow_right g'.2.symm N).eq.symm
  rw [← Matrix.mul_one (_ • _), ← Matrix.mul_one (netParams e (_ * F)), ← mul_nonsing_inv _ (isUnit_det2 i), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  rw [rat_cast_int_matrix_mulVec, Matrix.smul_mul, Matrix.mul_assoc, mul_assoc, k, ← mul_assoc, g.2, mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_smul, complexify_mul2,
    Matrix.mul_assoc (netParams e _) (netParams e F), diagonal_pow, diagonal_mul_diagonal, ← diagonal_smul, torusElement2, diagScale, diagonal_mul_diagonal,
    show ∀ d, netParams e (diagonal d) = diagonal fun i => toComplex2 e.toLoc (d i) from fun d => diagonal_map (map_zero (toComplex2 e.toLoc))]
  refine mul_diagonal_comm_iff.2 fun i j a => ?_
  have hAbsLe := abs_le.1 (b i)
  have hAbsLeAux := abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)
  have cp : ∀ v, selectCoordinateBlock (u' ^ N) v = selectCoordinateBlock u' v ^ N := fun v => (Finset.prod_congr rfl fun k _ => by
    rw [Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]).trans (Finset.prod_pow _ _ _)
  rw [select_block_comp, ← w i j a, SecondAuxIndex.selectCoordinateBlock_mul, cp, map_mul, map_pow, map_natCast, ← zpow_natCast (p : ℂ) (Int.toNat _), Int.toNat_of_nonneg (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [Int.natCast_nonneg N])]
  simp only [Pi.smul_apply, Pi.pow_apply, w.weight_dot_eq_of_entry_ne_zero a, m, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_pow,
    dotProduct_add, dotProduct_smul, sub_eq_add_neg, neg_add, zpow_add₀ (projection_zero_of_neg_eigenvector e.toLoc), ← zpow_natCast (p : ℂ), ← zpow_natCast ((p : ℂ) ^ (_ : ℤ)),
    ← _root_.zpow_mul]
  push_cast
  rw [neg_mul, mul_comm _ (N : ℤ)]
  ring_nf
namespace HasLocalProductExpansion
variable (s : HasLocalProductExpansion e)
include s
theorem partitionEntropy {T : Type} [SetLike T ℂ] {A : T} (a : ∀ w, toComplex2 e.toLoc w ∈ A) : (∀ i j, e.P₀ i j ∈ A) ∧ ∀ i j, e.P₀⁻¹ i j ∈ A :=
  let ⟨_, _, b, c⟩ := s.P; ⟨fun _ _ => b ▸ a _, fun _ _ => c ▸ a _⟩
theorem signMatrix : e.P₀.map e.v.σ = e.P₀ ∧ e.P₀⁻¹.map e.v.σ = e.P₀⁻¹ := by
  have a : e.P₀.map e.v.σ = e.P₀ := Matrix.ext e.fix.2.2
  exact ⟨a, (inv_eq_right_inv (by
    conv_lhs => lhs; rw [← a]
    rw [← Matrix.map_mul, s.d.r, Matrix.map_one _ (map_zero _) (map_one _)])).symm⟩
theorem degree4 {d} (k : IsBoundedIsogeny D D d τ) (f : ∀ a ∈ e.𝔱, τ *ᵥ a = a) : ∃ ν u, extendedDegree e τ ν u := by
  obtain ⟨v, a⟩ := s.d.tor (rational_period_map_of_height k) (ratMatrix_mul_inv_of_isogeny k) fun x m => M.degreeBlock_le2 (W := LinearMap.eqLocus (ratMatrixToComplex τ).mulVecLin LinearMap.id) (fun t b =>
    funext fun i => ((Rat.castHom ℂ).map_mulVec τ t i).symm.trans (congrArg _ (congrFun (f t b) i))) m
  have b : torusElement2 e.H₀ v = e.P₀⁻¹ * (ratMatrixToComplex τ * e.P₀) := by rw [a, ← mul_assoc, s.d.ignoreExtra, one_mul]
  have c := s.partitionEntropy (A := e.K) fun w => w.1.2
  choose ν u f g using fun k => (s.d.σ.base.1 k).elim fun i o => by
    have t : (v k : ℂ) = torusElement2 e.H₀ v i i := by rw [torusElement2, diagonal_apply_eq, o, SecondAuxIndex.unitPow_single]
    exact branchSelector s.w e.toLoc (c := v k) (t ▸ b ▸ mul_apply_mem c.2 (mul_apply_mem (fun i j => SubfieldClass.ratCast_mem _ _) c.1) i i) (v k).ne_zero (by
      rw [t, ← map_apply (f := e.v.σ), b, Matrix.map_mul, Matrix.map_mul, s.signMatrix.1, s.signMatrix.2,
        show (ratMatrixToComplex τ).map e.v.σ = ratMatrixToComplex τ from Matrix.ext fun i j => map_ratCast e.v.σ (τ i j)])
  refine ⟨ν, u, f, a.trans (congrArg _ (congrArg diagonal (funext fun j => ?_)))⟩
  rw [show v = (fun k => Units.map (toComplex2 e.toLoc) (u k)) * fun k => Units.mk0 _ (projection_zero_of_neg_eigenvector e.toLoc) ^ (-ν) k from
    funext fun k => Units.ext (by simpa using g k), SecondAuxIndex.selectCoordinateBlock_mul, SecondAuxIndex.selectCoordinateBlock_zpow, map_select_block]
  simp
variable (g : extendedDegree e τ ν u)
include g
theorem int (N : ℕ) : (∀ i j, (p : ℂ) ^ N * τ i j ∈ e.w.V) ↔ ∀ j, e.H₀.wt j ⬝ᵥ ν ≤ N := by
  have c := s.partitionEntropy (embed_mem_valuation_ring e.toLoc)
  have k := congrArg ((p : ℂ) ^ N • ·) g.2
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul] at k
  have v : ∀ j, ((p : ℂ) ^ N • fun j => toComplex2 e.toLoc (selectCoordinateBlock u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) j ∈ e.w.V ↔ e.H₀.wt j ⬝ᵥ ν ≤ N :=
    fun j => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← zpow_natCast, ← zpow_add₀ (projection_zero_of_neg_eigenvector e.toLoc), (valuation_unit_mul_pow2 _ _ _).2, ← sub_eq_add_neg, sub_nonneg]
  simp only [← v]
  generalize ((p : ℂ) ^ N • fun j => toComplex2 e.toLoc (selectCoordinateBlock u (e.H₀.wt j)) * (p : ℂ) ^ (-(e.H₀.wt j ⬝ᵥ ν))) = d at k
  refine ⟨fun a j => ?_, fun a => show ∀ i j, ((p : ℂ) ^ N • ratMatrixToComplex τ) i j ∈ e.w.V from ?_⟩
  · rw [← diagonal_apply_eq d, ← one_mul (diagonal d), ← s.d.ignoreExtra, mul_assoc, ← k]
    exact mul_apply_mem c.2 (mul_apply_mem (M := (p : ℂ) ^ N • ratMatrixToComplex τ) a c.1) j j
  · rw [← mul_one (_ • _), ← s.d.r, ← mul_assoc, k]
    exact mul_apply_mem (mul_apply_mem c.1 fun i j => by rw [diagonal_apply]; split_ifs; exacts [a i, zero_mem _]) c.2
theorem inv2 {d} (k : IsBoundedIsogeny D D d τ) : extendedDegree e τ⁻¹ (-ν) u⁻¹ := by
  refine ⟨fun j => congrArg (fun x : e.Wˣ => x⁻¹.1) (Units.ext (g.1 j) : Units.map (e.frobeniusOnValuationRing : e.W →* e.W) (u j) = u j), ?_⟩
  rw [← one_mul (_ * diagonal _), ← ratMatrix_inv_mul_of_isogeny k, mul_assoc, ← mul_assoc (ratMatrixToComplex τ), g.2, mul_assoc, diagonal_mul_diagonal]
  refine congrArg _ ((mul_one _).symm.trans (congrArg _ (diagonal_one.symm.trans (congrArg _ (funext fun j => ?_)))))
  rw [mul_mul_mul_comm, ← map_mul, ← Units.val_mul, ← SecondAuxIndex.selectCoordinateBlock_mul, mul_inv_cancel, ← zpow_add₀ (projection_zero_of_neg_eigenvector e.toLoc)]
  simp [selectCoordinateBlock]
theorem rowSchedule {N : ℕ} (k : IsBoundedIsogeny D D (p ^ N) τ) (j) : |e.H₀.wt j ⬝ᵥ ν| ≤ N := by
  have a := (s.int g N).1 fun i j => by
    obtain ⟨A, f⟩ := (absoluteHeight_iff.1 k).2.2.2.2.1
    rw [show (p : ℂ) ^ N * τ i j = A i j by exact_mod_cast (congrFun₂ f i j).symm]
    exact intCast_mem _ _
  obtain ⟨i, f⟩ := SecondAuxIndex.of_equiv2 s.d.σ j
  exact abs_le'.2 ⟨a j, SecondAuxIndex.dotProduct_neg_of_add_eq_zero f ν ▸ a i⟩
theorem height_properties_of_number_field_eq {N j : ℕ} (k : IsBoundedIsogeny D D (p ^ j) τ) (b : ∀ j, |e.H₀.wt j ⬝ᵥ ν| ≤ N) : IsBoundedIsogeny D D (p ^ N) τ :=
  let ⟨_, a1, a2, a3, hMulLeftLe, ack_iterate_bound⟩ := absoluteHeight_iff.1 k
  absoluteHeight_iff.2 ⟨pow_pos e.v.hp.1.pos _, a1, a2, a3, mem_all_valuation_iff_integral.1 fun i j => den_eq_one_of_mem_valuationRing e.toLoc N (mem_all_valuation_iff_integral.2 hMulLeftLe i j) ((s.int g N).2 (fun j => (abs_le'.1 (b j)).1) i j),
    mem_all_valuation_iff_integral.1 fun i j => den_eq_one_of_mem_valuationRing e.toLoc N (mem_all_valuation_iff_integral.2 ack_iterate_bound i j) ((s.int (s.inv2 g k) N).2 (fun j => dotProduct_neg _ ν ▸ (abs_le'.1 (b j)).2) i j)⟩
variable (t : normProduct.DiagonalTorsion e.w e.𝔱 3 h τ) (m : h ∈ degreeBlock e.𝔱)
include t m
theorem val {j} {k : ℤ} (a : diagEntryForm e.H₀ j (e.P₀⁻¹ *ᵥ h) = k) : e.H₀.wt j ⬝ᵥ ν = -k := by
  have := t.2.2.2 (e.P₀ *ᵥ basisVec3 j) k _ (fun z => basis_vec_ne_zero (by rw [← s.d.affineLineGrading (basisVec3 _), z, mulVec_zero]))
    (by rw [← s.d.mulVec_inv_mulVec h, ← bracket_apply, ← s.d.rational_period_map, bracket_cartan_basis (s.d.inv_mulVec_mem_zeroWeight m), mulVec_smul, a]) (by rw [mulVec_mulVec, g.2, ← mulVec_mulVec, SecondAuxIndex.diagonal_mulVec_single2, mulVec_smul])
  rw [(valuation_unit_mul_pow2 _ _ _).1] at this
  exact neg_eq_iff_eq_neg.1 (zpow_right_injective₀ ((e.w.V.valuation.pos_iff).2 (projection_zero_of_neg_eigenvector e.toLoc)) e.w.lt.ne this)
theorem agreeOff (z : ∀ x, (∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) : PreservesIntegralityOnKernel e.w D τ := fun x a => by
  have c := s.partitionEntropy (embed_mem_valuation_ring e.toLoc)
  have k : ∀ x, (∀ i, (e.P₀ *ᵥ x) i ∈ e.w.V) ↔ ∀ i, x i ∈ e.w.V := fun x => ⟨fun b => s.d.affineLineGrading x ▸ mulVec_mem_subring2 c.2 b, mulVec_mem_subring2 c.1⟩
  have o := congrArg (e.P₀⁻¹ *ᵥ ·) (z x a)
  simp only [← bracket_apply, s.d.rational_period_map.inv2 s.d.r _ _, mulVec_zero] at o
  rw [← s.d.mulVec_inv_mulVec x, mulVec_mulVec _ (ratMatrixToComplex τ), g.2, ← mulVec_mulVec _ e.P₀, k, k]
  refine forall_congr' fun j => ?_
  rw [mulVec_diagonal]
  rcases mul_eq_zero.1 ((bracket_cartan_apply (s.d.inv_mulVec_mem_zeroWeight m) _ j).symm.trans (congrFun o j)) with b | b
  · rw [s.val g t m (k := 0) (b.trans Int.cast_zero.symm), neg_neg, zpow_zero, mul_one]
    exact ⟨mul_mem (embed_mem_valuation_ring _ _), fun f => by
      have := mul_mem (embed_mem_valuation_ring _ (selectCoordinateBlock u (e.H₀.wt j))⁻¹.1) f
      rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at this⟩
  · rw [b, mul_zero]
end HasLocalProductExpansion
theorem section_unique_of_commuting {n N} {L : LieLattice2 n} (k : (killingMatrix2 L ℂ).det ≠ 0) {Q : Matrix (Fin N) (Fin n) ℂ} {S S' : Matrix (Fin n) (Fin N) ℂ} (a : Q * S = 1)
    (a' : Q * S' = 1) (c : IsCompatibleDerivation L (S * Q)) (c' : IsCompatibleDerivation L (S' * Q)) : S = S' := by
  have := IsCompatibleDerivation.topPath k (fun y => (c y).sub_left (c' y)) (by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, a, a', Matrix.one_mul, sub_self])
  rw [← Matrix.mul_one S, ← a', ← Matrix.mul_assoc, sub_eq_zero.1 this, Matrix.mul_assoc, a', Matrix.mul_one]
theorem matrixMap_injective {a b : Type} : Function.Injective (netParams e (a := a) (b := b)) := Matrix.map_injective (embedding_injective3 e.toLoc)
theorem HasLocalProductExpansion.segmentProfile (s : HasLocalProductExpansion e) {E V} (f : Frame2 e.toTaggedSlotIndex D.y₀ E) (q : IsCompatibleProjection e.H e.H₀ (E * e.P₀)) (w : IsWeightVector e.H e.H₀ (E * e.P₀) V) :
    (IsBoundedIsogeny D D p e.δ ∧ PreservesIntegralityOnKernel e.w D e.δ) ∧ ∃ ν u, extendedDegree e e.δ ν u ∧ V *ᵥ ν = e.μ := by
  have t := e.exists_iterated_contraction.bounded_equiv_of_indep_specialization
  obtain ⟨j, k⟩ := t.1
  obtain ⟨ν, u, g⟩ := s.degree4 k t.2.1
  have m := s.d.hyPos I
  refine ⟨⟨(congrArg (IsBoundedIsogeny D D · e.δ) (pow_one p)).mp (s.height_properties_of_number_field_eq g k fun j => ?_), s.agreeOff g t m fun x a => ?_⟩, ν, u, g, coweight_injective e.hH.1 fun i => ?_⟩
  · obtain ⟨z, a, b⟩ := LT.norm_charpoly_root_le D.mem (x := e.P₀ *ᵥ basisVec3 j) (fun z => basis_vec_ne_zero (by rw [← s.d.affineLineGrading (basisVec3 _), z, mulVec_zero])) (by
      rw [← s.d.mulVec_inv_mulVec (permutationTags _), ← bracket_apply, ← s.d.rational_period_map, bracket_cartan_basis (s.d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock e.hundred_le_lam.1.2.2)), mulVec_smul])
    rwa [s.val g t m (k := -z) (by rw [mulVec_smul, map_smul, b, smul_eq_mul, ← mul_assoc]; simp), neg_neg]
  · rw [ad_smul, smul_mulVec]
    exact (congrArg _ (a _ e.hundred_le_lam.1.1)).trans (smul_zero _)
  · obtain ⟨j, a⟩ := q.row i
    rw [← w.weight_dot_eq_of_entry_ne_zero a, s.val g t m (k := -(e.H.wt i ⬝ᵥ e.μ)) (by
      rw [q.partitionEntropy (s.d.inv_mulVec_mem_zeroWeight m) a, ← mulVec_mulVec, s.d.mulVec_inv_mulVec, Int.cast_neg, ← (f.co (s.d.mulVec_mem_zero_weight q (s.d.hyPos _))).2, neg_smul, mulVec_neg, map_neg, neg_neg]), neg_neg]

theorem intervalProjection2 (w : boundedFiberWitnesses) (k : LocalRingLiftAxioms) (ap : LocalIntegrality2) : ExistenceStatement := fun D C g hG => by
  choose b hb using g.hH.1.base.1
  have u1 : ∀ (t : Fin g.l → _) Q Q', (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → (IsCompatibleProjection g.H g.H₀ Q' ∧ ∀ j, Q' (b j) (t j) = 1) → Q = Q' :=
    fun t Q Q' a a' => a.1.model_hom_ext_of_projection a'.1 hb a.2 a'.2
  have hGaloisStable : ∀ (t : Fin g.l → _) Q (σ : IsIntegralAutomorph), (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) → IsCompatibleProjection g.H g.H₀ (Q.map σ) ∧ ∀ j, Q.map σ (b j) (t j) = 1 :=
    fun t Q σ a => ⟨a.1.map σ, fun j => (congrArg σ (a.2 j)).trans (map_one σ)⟩
  obtain ⟨c₁, h₁⟩ := huSpec3 k _ u1 hGaloisStable
  obtain ⟨c₂, h₂⟩ := huSpec3 k (fun (t : Fin g.l → _) (S : Matrix (Fin D.n) (Fin g.s.N) ℂ) =>
      ∃ Q, (IsCompatibleProjection g.H g.H₀ Q ∧ ∀ j, Q (b j) (t j) = 1) ∧ Q * S = 1 ∧ IsCompatibleDerivation g.H₀.L (S * Q))
    (fun t S S' ⟨Q, a, c, d⟩ ⟨Q', a', c', d'⟩ => by obtain rfl := u1 t Q Q' a a'; exact section_unique_of_commuting (killingMatrix_det_ne_zero a.1.σ₀) c c' d d')
    fun t S σ ⟨Q, a, c, d⟩ => ⟨_, hGaloisStable t Q σ a, by rw [← Matrix.map_mul, c, Matrix.map_one _ (map_zero _) (map_one _)],
      by rw [← Matrix.map_mul]; exact d.map σ⟩
  obtain ⟨c₃, -, h₃⟩ := ap D C g hG
  refine ⟨c₁ + c₂ + c₃ + 1, by omega, fun p _ e u l => ?_⟩
  have s : HasLocalProductExpansion e := ⟨w, term_model_exists D C e.toDominatesLogIterates, (h₃ p e u (by omega)).1⟩
  subst u
  obtain ⟨-, -, -, -, ⟨i, ci, -⟩, -⟩ := e.exists_iterated_contraction.hLiftCongr
  obtain ⟨a, ha, x, E, on⟩ := e.approxData.cover 1 D.y₀ (Nat.coprime_one_left p) ⟨i, ci⟩
  obtain ⟨g, g1, f, q, t, ht⟩ := s.d.binaryEquiv integral_semisimple_conjugacy ((frame_iff_frame_matrix (s := e.toTaggedSlotIndex)).1 (a.fr x _ E on).2.1) hb
  obtain ⟨Q, hQ⟩ := h₁ p e.toLoc (by omega) t _ ⟨q, ht⟩
  obtain ⟨S', e1, cd⟩ := q.filteredWindow
  obtain ⟨S, rfl⟩ := h₂ p e.toLoc (by omega) t S' ⟨_, ⟨q, ht⟩, e1, cd⟩
  obtain ⟨P, P', p1, p2⟩ := s.P
  have hF : netParams e (Q * P') = g * E := by rw [complexify_mul2, p2, show netParams e Q = _ from hQ, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
  have sF := u1 t _ _ (hGaloisStable t _ e.v.σ ⟨q, ht⟩) ⟨q, ht⟩
  obtain ⟨g', g2, e2⟩ := SecondAuxIndex.G_le_units (exists_factorial_bound2 e.hH.1).1.toTaggedIndex g1
  have hE : E = g' * netParams e (Q * P') := by rw [hF, ← Matrix.mul_assoc, mul_eq_one_comm.1 e2, Matrix.one_mul]
  rw [← hF] at f q e1 cd sF
  refine ⟨Q * P', ?_⟩
  clear hF hQ ht h₁ h₂ h₃ u1 hGaloisStable
  generalize Q * P' = F at *
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  obtain ⟨dl, ν', u', hDeg, mu⟩ := s.segmentProfile f q exists_shift
  refine ⟨⟨frame_iff_frame_matrix.2 f, matrixMap_injective ?_, fun a m => s.d.mulVec_mem_zero_weight q (M.mem_degreeBlock (cast_mem_realSpan m))⟩, ⟨P * S, matrixMap_injective ?_, fun d α hk => ?_⟩, fun L a' m x y E' o => ?_, dl,
    fun N τ ⟨h, t, hk, m, z⟩ => ?_, fun N ν rowSchedule => ?_⟩
  · rw [Matrix.map_mul, s.signMatrix.1] at sF
    rw [← Matrix.mul_one (netParams e F), ← s.d.r, ← Matrix.mul_assoc, ← sF, Matrix.mul_assoc, s.d.r, Matrix.mul_one]
    exact Matrix.ext fun i j => embed_frobenius_eq_galois _ _
  · rw [complexify_mul2, complexify_mul2, p1, ← Matrix.mul_assoc]
    exact e1.trans (Matrix.map_one _ (map_zero (toComplex2 e.toLoc)) (map_one (toComplex2 e.toLoc))).symm
  · have c := cd.powAct s.d.rational_period_map s.d.r
    rw [mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, s.d.r, Matrix.mul_one, ← Matrix.mul_assoc] at c
    rw [complexify_mul2, complexify_mul2, p1]
    rw [Matrix.mul_assoc] at e1
    change Commute _ (e.P₀ * S.map (toComplex2 e.toLoc) * netParams e F)
    generalize e.P₀ * S.map (toComplex2 e.toLoc) = T at *
    have k : ∀ d β, IsBoundedIsogeny D D d β → T * netParams e F * ratMatrixToComplex β * (T * netParams e F) = T * netParams e F * ratMatrixToComplex β := fun d β hk => ext_iff_mulVec.2 fun x => by
      have := (f.ker _).2 (kernel_preserved_by_rational_action hk ((f.ker ((T * netParams e F) *ᵥ x - x)).1 (by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e1, Matrix.one_mul, sub_self])))
      rw [mulVec_sub, mulVec_sub, sub_eq_zero] at this
      simp only [← mulVec_mulVec] at this ⊢
      rw [this]
    have hAtOne := k _ _ (admissible_one2 one_pos)
    have hAtK := k _ _ hk
    have hAtSucc := k _ _ (admissible_inv hk)
    rw [rat_cast_single_one, mul_one] at hAtOne
    generalize T * netParams e F = π at *
    have := IsCompatibleDerivation.topPath (killing_det_ne_zero D.mem) (fun y => (c.powAct (rational_period_map_of_height hk) (ratMatrix_mul_inv_of_isogeny hk) y).sub_left (c y)) (by
      linear_combination (norm := noncomm_ring) ratMatrixToComplex α * π * ratMatrix_inv_mul_of_isogeny hk * π * ratMatrixToComplex α⁻¹ + ratMatrixToComplex α * hAtOne * ratMatrixToComplex α⁻¹ - ratMatrixToComplex α * hAtSucc - hAtK * ratMatrixToComplex α⁻¹ - π * ratMatrix_mul_inv_of_isogeny hk + hAtOne)
    change ratMatrixToComplex α * π = π * ratMatrixToComplex α
    linear_combination (norm := noncomm_ring) this * ratMatrixToComplex α - ratMatrixToComplex α * π * ratMatrix_inv_mul_of_isogeny hk
  · obtain ⟨g₂, hMem, rfl⟩ := e.approxData.inner_frame_apply_eq_matrix_sum _ _ a ha a' m _ _ _ _ _ _ on o
    exact ⟨_, mul_mem hMem g2, by rw [Matrix.mul_assoc, ← hE]⟩
  · obtain ⟨ν, u, dg⟩ := s.degree4 hk t.2.1
    have rowSchedule : ∀ i, |e.H.wt i ⬝ᵥ V *ᵥ ν| ≤ N := fun i => let ⟨j, a⟩ := q.row i; exists_shift.weight_dot_eq_of_entry_ne_zero a ν ▸ s.rowSchedule dg hk j
    obtain ⟨t', t1, t2⟩ := dg.fin exists_shift s.d.un hDeg mu rowSchedule
    exact ⟨s.agreeOff dg t (M.span_real_image_eq_complexSpan ▸ m) z, _, t', t1, rowSchedule, t2⟩
  · obtain ⟨hLift, rfl, z, y, co, z'⟩ := q.lift exists_shift ν
    have m := (s.d.isActiveSlot _).2 (neg_mem co.1)
    obtain ⟨τ, t⟩ := e.exists_iterated_contraction.upperRay _ (M.span_real_image_eq_complexSpan ▸ m) fun x l o a => by
      obtain ⟨j, r⟩ := Function.ne_iff.1 (show e.P₀⁻¹ *ᵥ x ≠ 0 from fun r => o (by rw [← s.d.mulVec_inv_mulVec x, r, mulVec_zero]))
      have := congrFun (congrArg (e.P₀⁻¹ *ᵥ ·) a) j
      simp only [← bracket_apply, s.d.rational_period_map.inv2 s.d.r _ _, s.d.affineLineGrading, bracket_cartan_apply (neg_mem co.1), mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨_, by rw [← mul_right_cancel₀ r this, map_neg, co.2, ← Int.cast_neg]⟩
    obtain ⟨j, hk⟩ := t.1
    obtain ⟨ν, u, dg⟩ := s.degree4 hk t.2.1
    obtain rfl : ν = hLift := coweight_injective s.d.σ fun j => (s.val dg t m (by rw [s.d.affineLineGrading, map_neg, co.2, ← Int.cast_neg])).trans (neg_neg _)
    obtain ⟨t', t1, t2⟩ := dg.fin exists_shift s.d.un hDeg mu rowSchedule
    refine ⟨τ, t', t1, ⟨_, t, s.height_properties_of_number_field_eq dg hk fun j => ?_, M.span_real_image_eq_complexSpan ▸ m, fun x a => ?_⟩, t2⟩
    · by_cases! o : ∃ i, (netParams e F * e.P₀) i j ≠ 0
      · exact o.elim fun i a => exists_shift.weight_dot_eq_of_entry_ne_zero a ν ▸ rowSchedule i
      · rw [z j (funext fun i => by simpa using o i)]; simp
    · rw [← s.d.mulVec_inv_mulVec x, ← bracket_apply, ← s.d.rational_period_map, map_neg, LinearMap.neg_apply, z' _ (by rw [← mulVec_mulVec, s.d.mulVec_inv_mulVec, (f.ker x).2 a]), neg_zero, mulVec_zero]

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
