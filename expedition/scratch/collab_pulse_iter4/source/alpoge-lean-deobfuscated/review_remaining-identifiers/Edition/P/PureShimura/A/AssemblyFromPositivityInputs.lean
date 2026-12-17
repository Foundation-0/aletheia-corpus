/- Reading edition
Combines several named inputs, including a large-prime lifting statement, with the torus
parametrization result to derive a further assembled statement.
-/

import P.PureShimura.M.MatrixPowersAndConductorBounds
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.R.ReductionStepAssembly
import P.PureShimura.H.HeightBoundStatementInterfaces
import P.PureShimura.F.FrobeniusDataFromAnalyticInputs
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.Db
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.Witness PureShimura2.LatticeModel.TriBits PureShimura2.LatticeModel.K Filter
open PureShimura2.LatticeModel.A hiding coe_add_le_add2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {C : D.ThetaFamilyData} {n p d : ℕ} {α : SquareMatrix D.n ℚ}
section
variable [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e} {b : SquareMatrix e.s.N e.K} {γ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
end
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : LatticeModel.IsogenyRelationAxioms)
include ty nat hgZero2 fb idealUnit output red in
theorem assembly_from_positivity_inputs (hFirstInput7 : CoprimeTorsionKernelCriterion) (inner_frame_apply_eq_matrix_sum : AuxiliaryGeneratorsAreAutomorphisms) (rat : ExpansionTermSymmetries) (pos : wittFamilyParametrizationStmt) : adKernelInvariantStmt := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c, cp, h2⟩ := inner_frame_apply_eq_matrix_sum D C g s
  obtain ⟨ratConst, -, h3⟩ := rat D C g s
  obtain ⟨posConst, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + ratConst + posConst, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (base_rel_of_expansion E bs).1).1 _ _ _ _ (base_rel_of_expansion E bs).2
  rw [inv_one, Matrix.one_mul, productCoeff_zero_iff_frame] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := hFirstInput7 D p fact_prime P.y f.1 t hd
  have gi := adelic_map_pow (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (mem_gen_of_admissible hk)).2
  replace hk := admissible_pow hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := branchSelector (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := branchSelector (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : translateWitt θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (matrixCentralizer t)) = _ from
      (L.ad_rat_cast_real _).symm, L.ad_mul_vec_antisymm, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (matrixCentralizer t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.ad_map_ringHom _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.exists_rightInverse_intertwining (L.killing_det_ne_zero D.mem) e.hH.1.killingMatrix2 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have hCommute : S * P.E * ratMatrixToComplex θ = ratMatrixToComplex θ * (S * P.E) := commute_of_mem_adjoin3 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (ratMatrixToComplex θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * ratMatrixToComplex θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show ratMatrixToComplex θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : ratMatrixToComplex θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hCommute, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : LatticeModel.Eq (⟨P.y, P.a, P.E * ratMatrixToComplex θ * S * P.E⟩ : CoordinateFamily e) (P.rightMulA (auxWidth p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * ratMatrixToComplex θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← hCommute, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := chartPoint_exists_witness u
    trans_eq3 (cartan_embedding (Q := ⟨P.y, P.a, P.E * ratMatrixToComplex θ * S * P.E⟩) (related_of_eq w) (related_of_eq w :) k (hRNonneg3.refl2 (inChart_of_onChart o))) q)
  have z := E.height_degree_relation st.2.2 (eq_of_heightBound (conductor_bound_left_mul u _) q) (Witness.survives_mul2 u j') (.refl2 E.v (E.K ⊤) (bounded_descent_of_flatness u.1) _)
  rw [map_one, mul_one] at z
  have cm : complexMatrixEmbedding e j * complexMatrixEmbedding e j' = complexMatrixEmbedding e j' * complexMatrixEmbedding e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (commute_of_mem_adjoin3 (diagonalRatCastHom p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (mem_auxGenerators_of_mem_admissible pp.1.1)).1.2 (alpha_coroot p (matrixCentralizer t))
      rwa [fx, show ad D.L (HasBoundedProjectiveCoords p) (alpha_coroot p (matrixCentralizer t)) = _ from (B.ad_map_ringHom (diagonalRatCastHom p) _).symm] at this))]
  rw [key, key, (hu.map (complexMatrixEmbedding e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.isAut_unipotent_real e.W.subtype pp.1.2.1).1.1.1.map (complexMatrixEmbedding e))).eq_iff.symm
end PureShimura2.TangentSymplecticCorrespondence.Db
