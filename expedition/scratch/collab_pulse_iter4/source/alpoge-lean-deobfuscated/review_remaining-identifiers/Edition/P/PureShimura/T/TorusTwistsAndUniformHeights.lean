/- Reading edition
Constructs torus units with prescribed Frobenius twists and residues, relates torus
matrices under complexification, and combines these inputs to derive the heights statement
from uniform bounds.
-/

import P.PureShimura.T.TorusFixingAndResidueLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel LatticeModel.K LatticeModel.A Complex IsLocalRing Filter
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt IsBoundedIsogeny)
variable {n l p : ℕ}

def weightDifference (H : WeightedLieData n l) (ν : Fin n → Fin l → ℤ) (t : Fin n × Fin n × Finset (Fin n) × (Fin n → ℤˣ)) : Fin l → ℤ :=
  (2 : ℤ) • (H.wt t.1 - H.wt t.2.1) - ∑ o ∈ t.2.2.1, ((1 - t.2.2.2 o) * (H.wt t.1 - H.wt t.2.1) ⬝ᵥ ν o) • H.wt o
def SubFamily (e : Loc p) (H : WeightedLieData n l) (k : Fin n) (ν : Fin l → ℤ) (u : Fin l → e.Wˣ) : Prop :=
  (∀ v, e.frobeniusOnValuationRing (selectCoordinateBlock u v) = (selectCoordinateBlock u (v - (v ⬝ᵥ ν) • H.wt k)).1) ∧ (∀ a b, H.wt a ≠ H.wt b → IsUnit ((selectCoordinateBlock u (H.wt a)).1 - selectCoordinateBlock u (H.wt b))) ∧
    IsUnit ((selectCoordinateBlock u (H.wt k)).1 ^ (2 * (p - 1)) - 1)
theorem sector_and_auxiliary_inputs (w : boundedFiberWitnesses) (e : Loc p) {H : WeightedLieData n l} {s op m ν h k ν₁} (r : CommutingSl2Family H s op m ν h) (hk : k ∈ s) (hEightLt3 : 8 < p)
    (g : ∀ t, weightDifference H ν t ≠ 0 → (2 : ResidueField e.W) ^ (weightDifference H ν t ⬝ᵥ ν₁) ≠ 1) {u : Fin l → e.Wˣ} {ζ : Fin n → e.Wˣ} {unitU : e.Wˣ} {ε : Fin n → ℤˣ}
    (u1 : ∀ k, e.frobeniusOnValuationRing (u k) = u k) (hLeMul3 : ∀ v, residue e.W (selectCoordinateBlock u v) = 2 ^ (v ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (H.wt o ⬝ᵥ ν₁) • ν o)))
    (hWeightOne2 : selectCoordinateBlock u (H.wt k) = 1) (z0 : ∀ j : ℤ, ¬ (p + 1 : ℤ) ∣ j → IsUnit ((unitU ^ j).1 - 1))
    (hOneLeZ2 : ∀ o ∈ s, o ≠ k → residue e.W (ζ o) = (2 ^ (H.wt o ⬝ᵥ ν₁)) ^ (ε o : ℤ) ∧ e.frobeniusOnValuationRing (ζ o) = ζ o)
    (dvd_of_hat_eq_zero : residue e.W (ζ k) = residue e.W unitU ^ (ε k : ℤ) ∧ e.frobeniusOnValuationRing (ζ k) = (ζ k)⁻¹.1) : SubFamily e H k (ν k) (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) := by
  classical
  have two : (2 : ResidueField e.W) ≠ 0 := by simpa using int_cast_ne_zero_of_lt_prime e.v.hp.1 (prime_cast_residue_eq_zero w e) two_ne_zero (by simpa using hEightLt3.trans' (by norm_num))
  have c := r.coordStepRel_spec k (r.mem_roots_map_of_eval_eq_zero k hk)
  have L : ∀ v, selectCoordinateBlock (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) v = selectCoordinateBlock u v * ∏ o ∈ s, ζ o ^ (v ⬝ᵥ ν o) := fun v => by rw [SecondAuxIndex.selectCoordinateBlock_mul, select_block_prod_pow]
  generalize (u * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u' at *
  have hEvalWt : selectCoordinateBlock u' (H.wt k) = ζ k ^ (2 : ℤ) := by
    rw [L, hWeightOne2, one_mul, Finset.prod_eq_single_of_mem k hk fun o a b => by rw [r.weight_dot_eq_of_entry_ne_zero hk a b.symm, zpow_zero], c.two]
  have zp : ∀ {F : Type} [CommRing F] (φ : e.W →+* F) (a : e.Wˣ) (j : ℤ), φ (a ^ j).1 = (Units.map (φ : e.W →* F) a ^ j).1 := fun φ a j => by
    rw [← map_zpow]; rfl
  have frameZeroSet : ∀ (a : e.Wˣ) (j : ℤ), residue e.W (a ^ j).1 = residue e.W a ^ j := fun a j => (zp _ a j).trans (Units.val_zpow_eq_zpow_val _ _)
  have S1 : ∀ v, e.frobeniusOnValuationRing (selectCoordinateBlock u' v) = (selectCoordinateBlock u' v * ζ k ^ (2 * -(v ⬝ᵥ ν k))).1 := fun v => by
    rw [L, ← Finset.mul_prod_erase s _ hk, mul_assoc, mul_right_comm, ← _root_.zpow_add]
    simp only [Units.val_mul, map_mul, select_block_fixed u1, Units.coe_prod, map_prod, zp]
    congr 2
    · rw [show Units.map (e.frobeniusOnValuationRing : e.W →* e.W) (ζ k) = (ζ k)⁻¹ from Units.ext dvd_of_hat_eq_zero.2, _root_.inv_zpow']; congr 2; ring
    · exact Finset.prod_congr rfl fun o a => by
        rw [show Units.map (e.frobeniusOnValuationRing : e.W →* e.W) (ζ o) = ζ o from Units.ext (hOneLeZ2 o (Finset.mem_erase.1 a).2 (Finset.mem_erase.1 a).1).2]
  have nz : ∀ j : ℤ, residue e.W (ζ k ^ j).1 = 1 → (p + 1 : ℤ) ∣ j := fun j a => by_contra fun b =>
    ((z0 _ (mt (ε k).dvd_mul_left.1 b)).map (residue e.W)).ne_zero (by rw [map_sub, map_one, frameZeroSet, _root_.zpow_mul, ← dvd_of_hat_eq_zero.1, ← frameZeroSet, a, sub_self])
  refine ⟨fun v => ?_, fun a b ne => (residue_ne_zero_iff_isUnit _).1 fun z => ?_, (residue_ne_zero_iff_isUnit _).1 fun z => ?_⟩
  · rw [S1, _root_.zpow_mul, ← hEvalWt, sub_eq_add_neg, ← neg_smul, SecondAuxIndex.selectCoordinateBlock_add]
    simp only [selectCoordinateBlock, ← Finset.prod_zpow, ← _root_.zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · rw [← sub_add_cancel (H.wt a) (H.wt b), SecondAuxIndex.selectCoordinateBlock_add, Units.val_mul, ← sub_one_mul, map_mul, map_sub] at z
    replace z := sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right ((Units.isUnit _).map _).ne_zero)
    have z' := residue_frobenius_congr w e z
    rw [S1, Units.val_mul, map_mul, z, map_one e.frobeniusOnValuationRing, map_one, one_mul] at z'
    have hDotZero : (H.wt a - H.wt b) ⬝ᵥ ν k = 0 := by
      have := Int.eq_zero_of_abs_lt_dvd (nz _ z') (by
        have := c.rowSchedule a; have := c.rowSchedule b
        rw [sub_dotProduct, abs_lt]; omega)
      omega
    have hProdPow : ∀ (s : Finset (Fin n)) (f : Fin n → ℤ), ∏ o ∈ s, (2 : ResidueField e.W) ^ f o = 2 ^ ∑ o ∈ s, f o := fun s f => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s b ih => rw [Finset.prod_insert b, Finset.sum_insert b, zpow_add₀ two, ih]
    refine g (a, b, s, ε) (fun y => ?_) ?_
    · have hDotZeroAll : ∀ o ∈ s, (H.wt a - H.wt b) ⬝ᵥ ν o = 0 := fun o t => by
        have := congrArg (· ⬝ᵥ ν o) y
        simp only [weightDifference, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
        rw [Finset.sum_eq_single_of_mem o t fun o' a b => by rw [r.weight_dot_eq_of_entry_ne_zero a t b, mul_zero], (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o t)).two] at this
        exact (mul_eq_zero.1 (show (ε o : ℤ) * _ = 0 by linarith)).resolve_left (ε o).ne_zero
      rw [weightDifference, Finset.sum_eq_zero fun o t => by rw [hDotZeroAll o t, mul_zero, zero_smul], sub_zero] at y
      exact ne (sub_eq_zero.1 ((smul_eq_zero.1 y).resolve_left two_ne_zero))
    · rw [L, Units.val_mul, map_mul, hLeMul3, Units.coe_prod, map_prod, Finset.prod_congr rfl (g := fun o =>
        2 ^ (H.wt o ⬝ᵥ ν₁ * ε o * (H.wt a - H.wt b) ⬝ᵥ ν o)) fun o t => (em (o = k)).elim (fun q => by rw [q, hDotZero]; simp) fun q => by
          rw [frameZeroSet, (hOneLeZ2 o t q).1, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc], hProdPow, ← zpow_add₀ two, map_one] at z
      rw [← z]
      simp only [weightDifference, sub_dotProduct _ (∑ _ ∈ _, _), sum_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_sub, dotProduct_sum, dotProduct_smul,
        sub_add, ← Finset.sum_sub_distrib]
      congr 2
      exact Finset.sum_congr rfl fun o _ => by ring
  · rw [hEvalWt, map_sub, map_one, sub_eq_zero, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← _root_.zpow_mul] at z
    have := Int.le_of_dvd (by omega) (dvd_sub (dvd_mul_left (p + 1 : ℤ) 4) (nz _ z))
    omega

variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem complexify_torusMatrix {n l} (H : WeightedLieData n l) (u : Fin l → e.Wˣ) : netParams e (torusElement2 H u) = torusElement2 H fun k => Units.map (toComplex2 e.toLoc : e.W →* ℂ) (u k) := torusMatrix_map H (toComplex2 e.toLoc) u
variable (e) in
def IntertwiningCompatibility : Prop := ∀ ν (z : e.Wˣ) (k : ℕ), e.frobeniusOnValuationRing z = z → ∃ (θ : SquareMatrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ), SubmoduleModel D p θ ∧
  translateWitt θ D.y₀ = D.y₀ ∧ ratMatrixToComplex θ * e.P₀ = e.P₀ * netParams e (torusElement2 e.H₀ u) ∧ (∀ k, e.frobeniusOnValuationRing (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (selectCoordinateBlock u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : IsIntegralAutomorph) V, IsWeightVector e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → selectCoordinateBlock u w = 1)
variable {s op m ν h k T} (t : HasLocalProductExpansion e) (r : CommutingSl2Family e.H₀ s op m ν h) (hbMem : ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, UniformPowerComparison e.P₀ σ a k) (hsCompat : k ∈ s)
  (hT : degreeBlock T = Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ basisVec3 o ∨ v = e.P₀ *ᵥ basisVec3 (op o)})
include t r hbMem hsCompat
theorem HasLocalProductExpansion.galois_permutes_roots_up_to_sign (exists_rat_point_near : LocalRingLiftAxioms) (hEightLt3 : 8 < p) (hm : ∀ o ∈ s, (m o).natAbs < p) (τ : Fin D.n → e.Wˣ) (η : Fin D.n → ℤˣ)
    (ht : ∀ o ∈ s, e.frobeniusOnValuationRing (τ o) = (τ o ^ (η o : ℤ)).1 ∧ residue e.W (τ o) ^ 4 ≠ 1)
    (ap : ∀ (J : Set (Fin D.n)) (x : Vec2 D.n e.W) (k : ℕ),
      (∀ (σ : IsIntegralAutomorph) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.frobeniusOnValuationRing (x i) = x i ∧ (i ∉ J → x i = 0)) →
      ∃ (a : Vec2 D.n ℚ) (x' : Vec2 D.n e.W), permutationTags (countable_algebraicClosure_rat a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
        ∀ i, e.frobeniusOnValuationRing (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i) :
    ∃ y ∈ D.X, ∃ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, UniformPowerComparison e.P₀ σ a k ∧ e.H₀.wt a = v}, ∃ (ζ : Fin D.n → e.Wˣ) (ε : Fin D.n → ℤˣ),
      permutationTags y = e.P₀ *ᵥ g *ᵥ e.P₀⁻¹ *ᵥ permutationTags D.y₀ ∧
      permutationTags y - permutationTags D.y₀ ∈ Submodule.span ℂ {v | ∃ o ∈ s, v = e.P₀ *ᵥ h o ∨ v = e.P₀ *ᵥ basisVec3 o ∨ v = e.P₀ *ᵥ basisVec3 (op o)} ∧
      (∀ o ∈ s, residue e.W (ζ o) = residue e.W (τ o) ^ (ε o : ℤ) ∧ e.frobeniusOnValuationRing (ζ o) = (ζ o ^ (η o : ℤ)).1) ∧ ∀ σ : IsIntegralAutomorph, ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ,
        S σ ((e.P₀ * g) *ᵥ h o) = ((ε : ℤ) : ℂ) • (e.P₀ * g) *ᵥ h o' ∧ σ (toComplex2 e.toLoc (ζ o)) = toComplex2 e.toLoc (ζ o') ^ (ε : ℤ) := by
  classical
  have d := t.d
  have f := r.mem_roots_map_of_eval_eq_zero k hsCompat
  have hInvExists : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → ∃ b : e.W, z * b = 1 ∧ e.frobeniusOnValuationRing b = b := fun z a b => by
    have u := (residue_ne_zero_iff_isUnit (z : e.W)).1 (map_intCast (residue e.W) z ▸ int_cast_ne_zero_of_lt_prime e.v.hp.1 (prime_cast_residue_eq_zero t.w e.toLoc) a b)
    exact u.exists_right_inv.imp fun c q => ⟨q, u.mul_left_cancel (by rw [q, ← map_intCast e.frobeniusOnValuationRing, ← map_mul, q, map_one])⟩
  obtain ⟨hf, f1, f2⟩ := hInvExists 2 two_ne_zero (by omega)
  choose! invCoeff m1 rho_inv_mul_rho using fun o u => hInvExists (m o) (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).ne (hm o u)
  choose! coeffFactor d1 d2 using fun o u => exists_cayley_transform_unit t.w e.toLoc exists_rat_point_near (by omega) (τ o) (η o) (ht o u).1 (ht o u).2
  have hOpOp : ∀ o, e.H₀.wt o ≠ 0 → op (op o) = o := fun o u =>
    (e.H₀.one _ _ (by rw [(r.coordStepRel_spec _ (r.coordStepRel_spec o u).wt_ne_zero_right).neg2, (r.coordStepRel_spec o u).neg2, neg_neg]) u).symm
  have on : ∀ o ∈ s, op o ∉ s := fun o u v => by
    have c := r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)
    have c1 := c.hSum8
    have c2 := c.two
    have := r.weight_dot_eq_of_entry_ne_zero v u fun q => by rw [q] at c1; omega
    omega
  obtain ⟨a₁, y, theta_mem_projective_cone, y2⟩ := ap {a | ∃ σ, UniformPowerComparison e.P₀ σ a k} (fun a => if a ∈ s then 1 else if op a ∈ s ∧ e.H₀.wt a ≠ 0 then 2 * coeffFactor (op a) * invCoeff (op a) else 0) 1
    (fun σ i j q => ⟨fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans (d.comparison_entry_symm q ((d.sj σ).weight_ne_zero_of_entry_ne_zero q ((d.sj _).weight_ne_zero_of_entry u f))) u f⟩, fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans q u f⟩⟩) fun i =>
      ⟨by split_ifs with a b; exacts [map_one _, by rw [map_mul, map_mul, d1 _ b.1, rho_inv_mul_rho _ b.1, map_ofNat], map_zero _], fun q => by
        rw [if_neg fun a => q ((hbMem i).1 ⟨i, a, .inl rfl⟩), if_neg fun a => q ((hbMem i).1 ⟨_, a.1, .inr (hOpOp i a.2).symm⟩)]⟩
  have hZero5 : GaloisFixedImage e.P₀ fun i => toComplex2 e.toLoc (y i) := by have := d.galoisFixed_of_rat a₁; rwa [theta_mem_projective_cone, d.affineLineGrading] at this
  obtain ⟨a₀, m₀, n₀⟩ := d.exists_torus_element_regular
  have hProd5 := d.eventually_exists_domain_perturbation r m₀ (fun o u => n₀ o (r.mem_roots_map_of_eval_eq_zero o u)) hZero5
  have c₀ := d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock (cast_mem_realSpan m₀))
  have r₀ := d.galoisFixed_of_rat a₀
  choose! valOrder correctionCoeff k1_2 k2 using fun o u => branchSelector t.w e.toLoc (c := diagEntryForm e.H₀ o (e.P₀⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀))) (by
    rw [coord_eq_ad_diag, ad, Matrix.sum_apply]
    exact sum_mem fun i _ => mul_mem (mulVec_mem_subring2 (t.partitionEntropy (A := e.K) fun w => w.1.2).2 (fun j => LT.ratToComplex_eq_ofReal a₀ ▸ SubfieldClass.ratCast_mem e.K (a₀ j)) i)
      (intCast_mem _ _)) (n₀ o (r.mem_roots_map_of_eval_eq_zero o u)) (d.invariant_coord_galois_eq r₀ c₀ (d.comparison_diag_of_fixed t.signMatrix.1))
  generalize e.P₀⁻¹ *ᵥ permutationTags (countable_algebraicClosure_rat a₀) = x₀ at *
  obtain ⟨N, ⟨y₁, hYMem21, z, hOneLeZ2, dvd_of_hat_eq_zero⟩, hN⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt))).eventually hProd5).and
      (eventually_all.2 fun o => eventually_gt_atTop (valOrder o).toNat)).exists
  have hPowNeZero : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (projection_zero_of_neg_eigenvector e.toLoc)
  push_cast at hOneLeZ2 dvd_of_hat_eq_zero
  have hx : ∀ o ∈ s, toComplex2 e.toLoc (p * (correctionCoeff o * p ^ (N - valOrder o - 1).toNat)) = p ^ N * diagEntryForm e.H₀ o x₀ := fun o u => by
    have := hN o
    rw [k2 o u, map_mul, map_mul, map_pow, map_natCast, mul_left_comm, mul_left_comm (_ ^ N), ← pow_succ', ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ (projection_zero_of_neg_eigenvector e.toLoc)]
    congr 2; omega
  have hTwoInv : toComplex2 e.toLoc hf = 2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [map_ofNat] using congrArg (toComplex2 e.toLoc) f1)
  have hSqEq : ∀ o ∈ s, (p ^ N * z o) ^ 2 = (p ^ N * diagEntryForm e.H₀ o x₀) ^ 2 + m o / 2 * toComplex2 e.toLoc (y o) * toComplex2 e.toLoc (y (op o)) := fun o u => by
    rw [mul_pow, hOneLeZ2 o u, inv_pow]; field_simp
  choose! Z ζ ε e1 e2 e3 using fun o u => d2 o u ((p * (correctionCoeff o * p ^ (N - valOrder o - 1).toNat)) ^ 2 + m o * hf * y o * y (op o)) (p ^ N * z o)
    (by simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, k1_2 o u, f2, (y2 _).1]) (by
      have hVal := (residue_eq_iff_dvd_sub t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 o).2.2)
      have complement_mul_add := (residue_eq_iff_dvd_sub t.w e.toLoc).2 (pow_one (p : e.W) ▸ (y2 (op o)).2.2)
      rw [if_pos u] at hVal
      rw [if_neg (on o u), hOpOp o (r.mem_roots_map_of_eval_eq_zero o u), if_pos ⟨u, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).wt_ne_zero_right⟩] at complement_mul_add
      rw [map_add, map_pow, map_mul, map_natCast, prime_cast_residue_eq_zero t.w, zero_mul, zero_pow two_ne_zero, zero_add, map_mul, map_mul, hVal, complement_mul_add, ← map_mul, ← map_mul]
      exact congrArg _ (by push_cast at f1; linear_combination (m o * invCoeff o * coeffFactor o) * f1 + coeffFactor o * m1 o u))
    (by rw [hSqEq o u, map_add, map_pow, hx o u, map_mul, map_mul, map_mul, hTwoInv, map_intCast, div_eq_mul_inv])
  have z0 : ∀ o ∈ s, (p : ℂ) ^ N * z o ≠ 0 := fun o u => e1 o u ▸ ((Z o).isUnit.map _).ne_zero
  obtain ⟨g, g1, g2⟩ := r.liftArgumentPerm (A := e.w.V.toSubring) (Ψ := {v | ∃ a σ, UniformPowerComparison e.P₀ σ a k ∧ e.H₀.wt a = v}) (fun o => p ^ N * diagEntryForm e.H₀ o x₀)
    (fun i => toComplex2 e.toLoc (y i)) (fun o => p ^ N * z o) fun o u => by
      obtain ⟨b, hb⟩ := (residue_ne_zero_iff_isUnit (Z o + p * (correctionCoeff o * p ^ (N - valOrder o - 1).toNat) : e.W)).1 (by
        simp [prime_cast_residue_eq_zero t.w, ((Z o).isUnit.map (residue e.W)).ne_zero])
      have q := congrArg (toComplex2 e.toLoc) hb
      rw [map_add, hx o u, e1 o u] at q
      refine ⟨⟨_, ((hbMem _).1 ⟨o, u, .inl rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, ⟨_, ((hbMem _).1 ⟨o, u, .inr rfl⟩).imp fun _ a => ⟨a, rfl⟩⟩, z0 o u,
        q ▸ (b.isUnit.map _).ne_zero, hSqEq o u, ?_, ?_⟩
      · simpa [← e1 o u, hTwoInv, div_eq_mul_inv] using embed_mem_valuation_ring e.toLoc (-y o * ((Z o)⁻¹.1 * hf))
      · simpa [← q, div_eq_mul_inv] using embed_mem_valuation_ring e.toLoc (y (op o) * b⁻¹.1)
  refine ⟨y₁, hYMem21, g, g1, ζ, ε, ?_, ?_, e3, fun σ o u => ?_⟩
  · rw [dvd_of_hat_eq_zero, g2 _ (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock e.hundred_le_lam.1.2.2))]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun o u => ?_))
    have := right_ne_zero_of_mul (z0 o u)
    rw [inv_pow]
    match_scalars <;> field_simp
  · simp only [dvd_of_hat_eq_zero, mulVec_add, d.mulVec_inv_mulVec, add_sub_cancel_left, mulVec_sum, mulVec_smul, mulVec_sub]
    exact sum_mem fun o u => Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (add_mem (add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inl rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inl rfl)⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, u, .inr (.inr rfl)⟩)))) (Submodule.subset_span ⟨o, u, .inl rfl⟩))
  have hMulVecEq : ∀ o ∈ s, (e.P₀ * g) *ᵥ h o = (p ^ N * z o)⁻¹ • ((p : ℂ) ^ N • e.P₀ *ᵥ (diagEntryForm e.H₀ o x₀ • h o) +
      e.P₀ *ᵥ (toComplex2 e.toLoc (y o) • basisVec3 o + toComplex2 e.toLoc (y (op o)) • basisVec3 (op o))) := fun o u => by
    rw [← mulVec_mulVec, g2 _ (r.co o).1, Finset.sum_eq_single_of_mem o u fun o' a b => by rw [(r.co o).2, r.weight_dot_eq_of_entry_ne_zero a u b]; simp, (r.co o).2,
      (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).two, ← mulVec_smul, ← mulVec_add, ← mulVec_smul]
    exact congrArg _ (by module)
  obtain ⟨o₁, q⟩ := d.exists_comparable_index σ o
  obtain ⟨_, q'⟩ := (hbMem o).1 ⟨o, u, .inl rfl⟩
  obtain ⟨o', u', complement_mul_add⟩ := (hbMem o₁).2 ⟨_, d.comparison_entry_trans q q' f⟩
  obtain ⟨t1, t2, hEstimate13, hZilberPink⟩ := d.galois_action_on_coords r r₀ c₀ hZero5 u u' (complement_mul_add.imp (· ▸ q) (· ▸ q))
  refine ⟨o', u', ?_⟩
  rw [hMulVecEq o u, hMulVecEq o' u', e2 o u, e2 o' u', galoisMap_smul, map_add, galoisMap_smul, t1, t2, map_inv₀, map_div₀, map_add, map_sub, map_one, map_pow, map_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show σ (p ^ N * z o) ^ 2 = (p ^ N * z o') ^ 2 by
    rw [← map_pow, hSqEq o u, hSqEq o' u', map_add, hZilberPink, map_pow, map_mul, mul_pow, hEstimate13, map_pow, map_natCast, mul_pow]) with q | q
  · exact ⟨1, by simp [q]⟩
  · exact ⟨-1, by simp [q, inv_neg, sub_eq_add_neg]⟩
include hT
theorem HasLocalProductExpansion.exceptionRateNNReal (hProd5 : IntertwiningCompatibility e) {weight17} (z : ∀ a σ, UniformPowerComparison e.P₀ σ a k → e.H₀.wt a ⬝ᵥ weight17 = 0) {b : e.Wˣ} (c : e.frobeniusOnValuationRing b = b) : ∃ (θ : SquareMatrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ),
    SubmoduleModel D p θ ∧ ratMatrixToComplex θ * e.P₀ = e.P₀ * netParams e (torusElement2 e.H₀ u) ∧ (∀ k, e.frobeniusOnValuationRing (u k) = u k) ∧ (∀ w, (p : e.W) ∣ (selectCoordinateBlock u w).1 - (b ^ (w ⬝ᵥ weight17)).1) ∧
      selectCoordinateBlock u (e.H₀.wt k) = 1 ∧ (∀ g ∈ U e.H₀ e.w.V.toSubring {v | ∃ a σ, UniformPowerComparison e.P₀ σ a k ∧ e.H₀.wt a = v}, Commute (netParams e (torusElement2 e.H₀ u)) g) ∧
      (∀ x ∈ D.subspaceSlice T D.y₀, normProduct.translateWitt θ x = x) ∧ ∀ α, normProduct.IsAdmissibleIsogeny D e.r 3 T α → Commute α θ := by
  obtain ⟨θ, u, a1, -, a2, a3, hSpec2⟩ := hProd5 weight17 b 1 c
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hWeightBound25⟩ := t.d.exceptionRateNNReal r hbMem (r.mem_roots_map_of_eval_eq_zero k hsCompat) hT (a2.trans (congrArg _ (complexify_torusMatrix _ _))) z fun w q =>
    Units.ext ((map_select_block _ _ _).symm.trans (by rw [(hSpec2 w).2 q]; exact map_one _))
  exact ⟨θ, u, a1, a2, a3, fun w => pow_one (p : e.W) ▸ (hSpec2 w).1, Units.ext (embedding_injective3 e.toLoc ((map_select_block _ _ _).trans (by rw [b1]; simp))),
    fun g q => complexify_torusMatrix e.H₀ u ▸ b2 g (unipotentSubmonoid_le (fun i a b _ _ => rootElt_mem_U a b (Subring.mem_top _)) q), first_index_card_le_two_pow_T, hWeightBound25 _ _⟩
omit t r hbMem hsCompat hT
theorem heights_from_uniform_assembly (w : boundedFiberWitnesses) (exists_rat_point_near : LocalRingLiftAxioms) (ap : LocalIntegrality2) (selectByKeyOrder : IntegralFixedMatrixDescends) (hProd5 : GaloisEquivThetaRatios) (isFormula_set_eq : ChartStatements) (rk : Sl2SpanTorusExists) : heightsStatementFromUniform := fun D C g selectionMatrix => by
  classical
  have d := term_model_exists D C g
  choose! op m ν hc using fun o (f : g.H₀.wt o ≠ 0) => d.σ.exists_sl2_data f
  choose h hh using fun o => exists_coweight_vector d.σ (ν o)
  obtain ⟨c₁, h₁⟩ := huSpec3 exists_rat_point_near (fun (J : Finset _) π => IsCompatibleDerivation g.H.L π ∧ ∀ i, g.H.wt i ≠ 0 → π *ᵥ basisVec3 i = if i ∈ J then basisVec3 i else 0)
    (fun J π π' a b => sub_eq_zero.1 (IsCompatibleDerivation.exists_fourth_root_of_vanishing g.hH.1 (fun y => (a.1 y).sub_left (b.1 y)) fun i f => by rw [sub_mulVec, a.2 i f, b.2 i f, sub_self]))
    fun J π σ a => ⟨a.1.map σ, fun i f => by
      have : S σ (basisVec3 i) = basisVec3 i := funext fun j => show σ (basisVec3 i j) = _ by by_cases e : j = i <;> simp [e]
      rw [← this, ← galoisMap_mulVec, a.2 i f, apply_ite (S σ), map_zero]⟩
  obtain ⟨c₂, -, h₂⟩ := ap D C g selectionMatrix
  obtain ⟨c₃, -, h₃⟩ := hProd5 D C g selectionMatrix
  obtain ⟨ν₁, c₄, h₄⟩ := exists_two_pow_dot_ne_one (weightDifference g.H₀ ν)
  obtain ⟨cSigma, -, h₅, -⟩ := d.σ.exists_factorial_bound2
  refine ⟨c₁ + c₂ + c₃ + c₄ + cSigma + 8, by omega, fun p _ e u l F intervalProjection i f coordForm => ?_⟩
  obtain ⟨a1, a2⟩ := h₂ p e u (by omega)
  have nm : IntertwiningCompatibility e := h₃ p e u (by omega)
  subst u
  have t : HasLocalProductExpansion e := ⟨w, d, a1⟩
  replace d := t.d
  replace h₄ := fun a b => h₄ a b _ p e.v.hp.1 (by omega) (prime_cast_residue_eq_zero w e.toLoc)
  have fr := (frame_iff_frame_matrix (s := e.toTaggedSlotIndex)).1 intervalProjection.fr.1
  have q := d.compatible_projection_of_frame fr intervalProjection.fr.2.2
  obtain ⟨V, exists_shift⟩ := q.exists_shift
  obtain ⟨k, a₀⟩ := q.row i
  have f₀ := q.weight_ne_zero_of_entry_ne_zero a₀ f
  obtain ⟨s, r, hsCompat, hbMem⟩ := d.relfinrank_bounds_of_orbit_card (fun o f => (isFormula_set_eq D _ _ _ _ selectionMatrix d o f).2) ⟨d.σ, hc, hh, by simp, by simp⟩ f₀
  obtain ⟨⟨σ₁, hAdmissible⟩, W, hWidthBound, hTwoMulDistLe, ternaryWeights⟩ := isFormula_set_eq D _ _ _ _ selectionMatrix d k f₀
  obtain ⟨k₁, r₁⟩ := d.exists_comparable_index σ₁ k
  have f₁ := (d.sj σ₁).weight_ne_zero_of_entry r₁ f₀
  obtain ⟨T, hTSpec, hT⟩ := rk D _ _ _ _ s op m ν h k₁ d r f₁ (fun z => hAdmissible (by rw [d.galois_image_basis_eq_smul r₁ f₀, map_smul, z, smul_zero])) fun a =>
    (hbMem a).trans ⟨fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans u (d.comparison_entry_symm r₁ f₀) f₁⟩, fun ⟨_, u⟩ => ⟨_, d.comparison_entry_trans u r₁ f₀⟩⟩
  obtain ⟨π, cd, hPiMem, hPiApply, hPiSpec⟩ := consequence_of_common_and_shared (killingMatrix_det_ne_zero e.hH.1) (W := W.map (netParams e F).mulVecLin) (by
    rintro x _ ⟨y, u, rfl⟩
    obtain ⟨x, rfl⟩ := fr.mulVec_surjective x
    exact ⟨_, hWidthBound x y u, fr.lm x y⟩)
  obtain ⟨π, rfl⟩ := h₁ p e.toLoc (by omega) (Finset.univ.filter fun j => π *ᵥ basisVec3 j = basisVec3 j) π ⟨cd, fun j u => by
    split_ifs with a
    · exact (Finset.mem_filter.1 a).2
    have b := hPiApply _ (hPiMem (basisVec3 j))
    conv_lhs at b => rw [cd.mapVector e.hH.1 u, mulVec_smul]
    exact by_contra fun z => a (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [cd.mapVector e.hH.1 u, smul_left_injective ℂ z (b.trans (one_smul _ _).symm), one_smul]⟩)⟩
  have hEntryMap : ∀ j a, toComplex2 e.toLoc ((π *ᵥ Pi.single j 1) a) = (π.map (toComplex2 e.toLoc) *ᵥ basisVec3 j) a := fun j a => by simp
  have hPi : RestIndex e.H π i := ⟨matrixMap_injective ((complexify_mul2 _ _).trans (ext_iff_mulVec.2 fun x => (mulVec_mulVec _ _ _).symm.trans (hPiApply _ (hPiMem x)))),
    fun y => matrixMap_injective (by
      rw [complexify_mul2, complexify_mul2, show netParams e (ad e.H.L e.W y) = ad e.H.L ℂ (toComplex2 e.toLoc ∘ y) from Matrix.ext fun a b =>
        show toComplex2 e.toLoc _ = _ by simp [ad, Matrix.sum_apply]]
      exact (cd _).eq), funext fun a => embedding_injective3 e.toLoc (by
        rw [hEntryMap, hPiApply _ ((Submodule.smul_mem_iff _ a₀).1 ⟨_, hTwoMulDistLe, (mulVec_mulVec _ _ _).trans (q.mapVector a₀ f)⟩)]
        by_cases b : a = i <;> simp [b])⟩
  obtain ⟨unitU, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (exists_rat_point_near.2 p e.toLoc (by omega)).2.2
  obtain ⟨two, hTwoVal⟩ := (residue_ne_zero_iff_isUnit (2 : e.W)).1 (by
    simpa [map_ofNat] using int_cast_ne_zero_of_lt_prime e.v.hp.1 (prime_cast_residue_eq_zero w e.toLoc) two_ne_zero (by omega))
  have frameZeroSet : ∀ (j : ℤ), residue e.W (two ^ j).1 = 2 ^ j ∧ e.frobeniusOnValuationRing (two ^ j).1 = (two ^ j).1 := fun j =>
    ⟨by rw [← map_ofNat (residue e.W) 2, ← hTwoVal]; exact (congrArg Units.val (map_zpow (Units.map (residue e.W : e.W →* ResidueField e.W)) two j)).trans
          (Units.val_zpow_eq_zpow_val _ _),
      congrArg Units.val ((map_zpow (Units.map (e.frobeniusOnValuationRing : e.W →* e.W)) two j).trans (congrArg (· ^ j) (Units.ext (by simp [hTwoVal, map_ofNat]))))⟩
  obtain ⟨y, hYMem21, g, g1, ζ, ε, theta_mem_projective_cone, y2, e1, e2⟩ := t.galois_permutes_roots_up_to_sign r hbMem hsCompat exists_rat_point_near (by omega) (fun o u => (h₅ (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u))).trans_lt (by omega))
    (fun o => if o = k then unitU else two ^ (e.H₀.wt o ⬝ᵥ ν₁)) (fun o => if o = k then -1 else 1) (fun o u => by
      split_ifs
      · exact ⟨by simpa using hOneLeZ2, fun z => ((dvd_of_hat_eq_zero 4 fun a => by have := Int.le_of_dvd four_pos a; omega).map (residue e.W)).ne_zero (by
          simp [zpow_ofNat, z])⟩
      have : weightDifference e.H₀ ν (o, op o, ∅, 1) = (4 : ℤ) • e.H₀.wt o := by rw [weightDifference, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o u)).neg2, Finset.sum_empty]; module
      exact ⟨by simpa using (frameZeroSet _).2, fun z => h₄ _ (this ▸ smul_ne_zero four_ne_zero (r.mem_roots_map_of_eval_eq_zero o u)) (by
        rw [← z, (frameZeroSet _).1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]; exact congrArg _ (this ▸ smul_dotProduct _ _ _))⟩) a2
  obtain ⟨θ₁, u₁, -, b1, b2, first_index_card_le_two_pow_T, hWeightBound25, hSpec3, -⟩ := t.exceptionRateNNReal r hbMem hsCompat hT nm (weight17 := (2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) (fun a σ u => by
    obtain ⟨o, v, b⟩ := (hbMem a).2 ⟨σ, u⟩
    have : e.H₀.wt o ⬝ᵥ ((2 : ℤ) • ν₁ - ∑ o ∈ s, (e.H₀.wt o ⬝ᵥ ν₁) • ν o) = 0 := by
      rw [dotProduct_sub, dotProduct_sum, Finset.sum_eq_single_of_mem o v fun o' a b => by rw [dotProduct_smul, r.weight_dot_eq_of_entry_ne_zero v a b.symm, smul_zero],
        dotProduct_smul, dotProduct_smul, (r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o v)).two, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    rcases b with rfl | rfl
    exacts [this, by rw [(r.coordStepRel_spec o (r.mem_roots_map_of_eval_eq_zero o v)).neg2, neg_dotProduct, this, neg_zero]]) (b := two) (by simp [hTwoVal, map_ofNat])
  obtain ⟨s1, s2, hSpec4⟩ := sector_and_auxiliary_inputs w e.toLoc r hsCompat (by omega) h₄ (ε := ε) (ζ := ζ) b2 (fun v => ((residue_eq_iff_dvd_sub w e.toLoc).2 (first_index_card_le_two_pow_T v)).trans (frameZeroSet _).1) hWeightBound25 dvd_of_hat_eq_zero
    (fun o u b => by simpa [b, (frameZeroSet _).1] using e1 o u) (by simpa using e1 k hsCompat)
  have γ := (exists_factorial_bound2 d.σ).1
  obtain ⟨g', g2, gg⟩ := SecondAuxIndex.exists_inv_mem γ.toTaggedIndex g1
  have le : U e.H₀ e.w.V.toSubring {v | ∃ a σ, UniformPowerComparison e.P₀ σ a k ∧ e.H₀.wt a = v} ≤ G e.H₀ ⊤ e.w.V.toSubring :=
    unipotentSubmonoid_le fun i a _ _ c => rootElt_mem_G a (AddSubgroup.mem_top _) c
  have lm := d.rational_period_map.mul (bracket_morphism_iff_ad.2 (γ.mem_lieAut_of_mem_G (le g1)).2)
  have pp : e.P₀ * g * (g' * e.P₀⁻¹) = 1 := SecondAuxIndex.mul_inv_pair d.r gg
  have hMulOne := mul_eq_one_comm.1 pp
  have hZero5 := fun σ => embed2 r lm pp (fun o => Units.map (toComplex2 e.toLoc : e.W →* ℂ) (ζ o)) fun o u => by simpa using e2 σ o u
  rw [show diagonal _ = netParams e (torusElement2 e.H₀ fun j => ∏ o ∈ s, ζ o ^ ν o j) by
    rw [complexify_torusMatrix, torusElement2]; simp only [map_prod, map_zpow, select_block_prod_pow]] at hZero5
  have ra' : ∀ σ : IsIntegralAutomorph, (e.P₀ * g * netParams e (torusElement2 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹)).map σ =
      e.P₀ * g * netParams e (torusElement2 e.H₀ (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j)) * (g' * e.P₀⁻¹) := fun σ => by
    rw [← SecondAuxIndex.torusElement_mul, complexify_mul2, ← mul_assoc (_ * g), mul_assoc _ g, ← (hSpec3 g g1).eq, ← mul_assoc e.P₀, ← b1, mul_assoc (ratMatrixToComplex θ₁), mul_assoc (ratMatrixToComplex θ₁),
      mul_assoc (ratMatrixToComplex θ₁), Matrix.map_mul, hZero5, show (ratMatrixToComplex θ₁).map σ = ratMatrixToComplex θ₁ from Matrix.ext fun i j => map_ratCast σ (θ₁ i j)]
  generalize (u₁ * fun j => ∏ o ∈ s, ζ o ^ ν o j) = u at *
  have c := t.partitionEntropy (A := e.w.V.toSubring) (embed_mem_valuation_ring e.toLoc)
  have hTwoUnit : IsUnit (2 : e.w.V.toSubring) := map_ofNat e.ι 2 ▸ (hTwoVal ▸ two.isUnit).map e.ι
  have en : ∀ u i j, (e.P₀ * g * netParams e (torusElement2 e.H₀ u) * (g' * e.P₀⁻¹)) i j ∈ e.w.V.toSubring := fun u =>
    mul_apply_mem (mul_apply_mem (mul_apply_mem c.1 (G_entries_mem hTwoUnit (le g1))) fun _ _ => embed_mem_valuation_ring e.toLoc _) (mul_apply_mem (G_entries_mem hTwoUnit (le g2)) c.2)
  obtain ⟨θ', t1, t2, hEstimate13⟩ := selectByKeyOrder D p e.w _ _ y hYMem21 e.v.hp.1 (bracket_morphism_iff_ad.1 ((lm.mul (bracket_morphism_iff_ad.2 (complexify_torusMatrix e.H₀ u ▸ SecondAuxIndex.torusElement_isHomogeneous _))).mul (lm.inv2 pp))) (by
    rw [mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulOne, one_mul, ← mul_assoc (netParams e _), ← complexify_mul2, SecondAuxIndex.torusElement_mul_inv,
      show netParams e (1 : SquareMatrix D.n e.W) = 1 from map_one (toComplex2 e.toLoc).mapMatrix, one_mul, pp]) ra' (by
    rw [theta_mem_projective_cone, mulVec_mulVec _ e.P₀, ← mulVec_mulVec _ _ (g' * _), mulVec_mulVec _ (g' * _), hMulOne, one_mulVec, ← mulVec_mulVec, complexify_torusMatrix,
      torus_fixes_cartan (d.inv_mulVec_mem_zeroWeight (M.mem_degreeBlock e.hundred_le_lam.1.2.2))]) fun i j => ⟨en u i j, en u⁻¹ i j⟩
  obtain ⟨g₀, hg0Mem, hg0Spec⟩ := q.exists_intertwined_element (unipotentSubmonoid_le (fun i a b _ _ => rootElt_mem_U a b (Subring.mem_top _)) g2)
  have hConj : g₀ * netParams e F = netParams e F * (e.P₀ * (g' * e.P₀⁻¹)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg0Spec, Matrix.mul_assoc, Matrix.mul_assoc, d.r, Matrix.mul_one]
  have hIntertwine : ∀ u, netParams e F * e.P₀ * netParams e (torusElement2 e.H₀ u) = netParams e (torusElement2 e.H fun k => selectCoordinateBlock u (V k)) * (netParams e F * e.P₀) := fun u => by
    rw [complexify_torusMatrix, complexify_torusMatrix, exists_shift.torusElement2]
    exact congrArg (torusElement2 e.H · * _) (funext fun k => Units.ext (map_select_block _ _ _).symm)
  obtain ⟨i', m', ν', ci⟩ := e.hH.1.exists_sl2_data f
  clear h₁ h₂ h₃ h₄ a1 a2 e1 e2 hZero5 ra' en c b1 b2 first_index_card_le_two_pow_T hWeightBound25 hSpec3 frameZeroSet hc hh
  refine ⟨T, θ', fun j => (selectCoordinateBlock u (e.H.wt j ᵥ* V)).1, π, y, ⟨hYMem21, mem_real_span_iff_rho_add_central.2 fun φ => ?_⟩, g₀, hg0Mem, hTSpec, hPi, ⟨t2, hEstimate13, frame_iff_frame_matrix.2 (fr.powAct ((exists_factorial_bound2 e.hH.1).1.mem_lieAut_of_mem_G hg0Mem)
    (bracket_morphism_iff_ad.1 (lm.mul (d.rational_period_map.inv2 d.r))) (by rw [mul_assoc, ← mul_assoc _ e.P₀, d.ignoreExtra, one_mul, pp]) (by simp only [theta_mem_projective_cone, ← mulVec_mulVec]) hConj), ?_,
      fun a b ne => ?_, fun a z => by simp [z, SecondAuxIndex.selectCoordinateBlock_zero], fun a => ?_⟩, ⟨i, hPi, by simpa only [← exists_shift i k a₀] using hSpec4⟩, fun ν₂ b hNu hB => ?_⟩
  · convert mem_rationalSpan_iff_forall_functional.1 (hT ▸ y2) (φ.comp (reLm.restrictScalars ℚ)) using 1
    exact funext fun j => by simp [permutationTags]
  · rw [hConj, t1, Matrix.mul_assoc, mul_assoc, mul_assoc (_ * g), ← mul_assoc (g' * _), hMulOne, one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hIntertwine]
    simp only [torusElement2, select_block_comp, Matrix.mul_assoc]
  · obtain ⟨a', x1⟩ := q.row a
    obtain ⟨b', scaled_C_zero_add_beta_le_C_zero_aux⟩ := q.row b
    simpa only [← exists_shift _ _ x1, ← exists_shift _ _ scaled_C_zero_add_beta_le_C_zero_aux] using s2 a' b' fun z => ne (q.weight_eq_of_nonzero_entries x1 scaled_C_zero_add_beta_le_C_zero_aux z)
  · obtain ⟨b, x1⟩ := e.hH.1.reflection_preserves_weights ci ⟨a, rfl⟩
    refine ⟨b, ?_, Fin.ext (Int.natCast_inj.1 ?_)⟩
    · beta_reduce
      rw [s1, x1, reflection_apply2, sub_vecMul, smul_vecMul, ← exists_shift i k a₀, ← dotProduct_mulVec, q.cast_val_of_dvd exists_shift a₀ ci (r.coordStepRel_spec k f₀)]
    · rw [← e.hH.2.2, ← e.hH.2.2, x1, dot_reflection_swap, coordForm, mul_zero, sub_zero]
  obtain ⟨weight17, rfl, x1, -⟩ := q.lift exists_shift ν₂
  obtain ⟨θ, v, v1, v2, v3, hSpec, -, hValBound, v6, hTheta⟩ := t.exceptionRateNNReal r hbMem hsCompat hT nm (weight17 := weight17) (fun a σ u => by
    have x0 := (exists_shift.weight_dot_eq_of_entry_ne_zero a₀ weight17).trans hNu.1
    rcases ternaryWeights σ with ⟨o, z, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ | scaled_C_zero_add_beta_le_C_zero_aux
    · obtain rfl := d.comparison_target_unique u (d.poly_indep_of_linear_indep cubic_constant_bound_le_n) f₀
      exact scaled_C_zero_add_beta_le_C_zero_aux.elim (fun scaled_C_zero_add_beta_le_C_zero_aux => scaled_C_zero_add_beta_le_C_zero_aux ▸ x0) fun scaled_C_zero_add_beta_le_C_zero_aux => by rw [SecondAuxIndex.dotProduct_neg_of_add_eq_zero scaled_C_zero_add_beta_le_C_zero_aux, x0, neg_zero]
    by_cases! o : ∃ j, (netParams e F * e.P₀) j a ≠ 0
    · obtain ⟨j, o⟩ := o
      refine (exists_shift.weight_dot_eq_of_entry_ne_zero o weight17).trans (hNu.2 j (funext fun b => embedding_injective3 e.toLoc ((hEntryMap j b).trans ((congrFun (hPiSpec _ ?_) b).trans (map_zero _).symm))))
      rintro _ ⟨z, cubic_constant_bound_le_n, rfl⟩
      have := fr.lm (S σ (e.P₀ *ᵥ basisVec3 k)) z
      rw [scaled_C_zero_add_beta_le_C_zero_aux z cubic_constant_bound_le_n, mulVec_zero, d.galois_image_basis_eq_smul u f₀, mulVec_smul, mulVec_mulVec, q.mapVector o (q.weight_ne_zero_of_entry o ((d.sj σ).weight_ne_zero_of_entry u f₀)), smul_smul, map_smul,
        LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (mul_ne_zero u o)
    · exact x1 a (funext fun j => by simpa using o j)) hB
  refine ⟨θ, _, torusElement_mem_of_fixed (u := fun k => selectCoordinateBlock v (V k)) fun k => select_block_fixed v3 _, v1, ?_, fun a a' => ?_, ratCast_matrix_injective ?_, v6, hTheta⟩
  · rw [← Matrix.mul_one (_ * ratMatrixToComplex θ), ← d.r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ratMatrixToComplex θ), v2, ← Matrix.mul_assoc, hIntertwine, complexify_mul2, Matrix.mul_assoc,
      Matrix.mul_assoc, d.r, Matrix.mul_one]
  · rw [torusElement2, WeightedLieData.scale2, diagonal_sub, diagonal_apply, pow_one, Ideal.mem_span_singleton]
    split_ifs
    exacts [by rw [select_block_comp, dotProduct_mulVec]; exact hSpec _, dvd_zero _]
  · have scaled_C_zero_add_beta_le_C_zero_aux : ratMatrixToComplex θ = e.P₀ * netParams e (torusElement2 e.H₀ v) * e.P₀⁻¹ := by rw [← v2, mul_assoc, d.r, mul_one]
    have cubic_constant_bound_le_n : Commute (netParams e (torusElement2 e.H₀ v)) (netParams e (torusElement2 e.H₀ u)) := by
      change _ * _ = _ * _
      rw [← complexify_mul2, ← complexify_mul2, SecondAuxIndex.torusElement_mul, SecondAuxIndex.torusElement_mul, mul_comm]
    have hEq := (((hValBound g g1).mul_right cubic_constant_bound_le_n).mul_right (hValBound g' g2)).eq
    rw [rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, t1, scaled_C_zero_add_beta_le_C_zero_aux]
    linear_combination (norm := noncomm_ring) e.P₀ * hEq * e.P₀⁻¹            + e.P₀ * netParams e (torusElement2 e.H₀ v) * d.ignoreExtra * g * netParams e (torusElement2 e.H₀ u) * g' * e.P₀⁻¹ -
      e.P₀ * g * netParams e (torusElement2 e.H₀ u) * g' * d.ignoreExtra * netParams e (torusElement2 e.H₀ v) * e.P₀⁻¹

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
