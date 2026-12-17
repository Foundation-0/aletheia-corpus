/- Reading edition
Studies the symplectic Lie algebra via the standard symplectic pairing and symmetric
rank-two elements, constructs an integral basis with structure constants, and shows it
stays injective and spanning over any ring or modulus.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.SpecialSubvarieties.H.HermitianLiftsFromTraceForms
import P.SpecialSubvarieties.C.ComplexStructureRigidity
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod coefficientNorm2 GramDeterminantBounds LocalUniformization)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem ext_of_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  matrix_ext_of_dot_mul_vec fun _ v => congrArg _ (h v)
def logDeriv2 : (SymplecticIndex g → R) →ₗ[R] (SymplecticIndex g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem form_apply (u v : SymplecticIndex g → R) : logDeriv2 u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem pairing_antisymm2 (u v : SymplecticIndex g → R) : logDeriv2 u v = -logDeriv2 v u := by
  rw [form_apply, form_apply, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem form_symplecticMatrix_mulVec (u v : SymplecticIndex g → R) : logDeriv2 u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [form_apply, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem iff_form_skew {A : MatrixFamily g R} : IsInfinitesimallySymplectic A ↔ ∀ u v, logDeriv2 (A *ᵥ u) v = -logDeriv2 u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = logDeriv2 (A *ᵥ u) v + logDeriv2 u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, form_apply, form_apply]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => matrix_ext_of_dot_mul_vec fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def symplecticLieAlgebra : Submodule R (MatrixFamily g R) where
  carrier := {A | IsInfinitesimallySymplectic A}
  add_mem' := fun {A B} (a : IsInfinitesimallySymplectic A) (b : IsInfinitesimallySymplectic B) => show IsInfinitesimallySymplectic (A + B) by
    unfold IsInfinitesimallySymplectic at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show IsInfinitesimallySymplectic 0 by simp [IsInfinitesimallySymplectic]
  smul_mem' := fun c A (a : IsInfinitesimallySymplectic A) => show IsInfinitesimallySymplectic (c • A) by
    unfold IsInfinitesimallySymplectic at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem commutator_mem4 {A B : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) (b : IsInfinitesimallySymplectic B) : IsInfinitesimallySymplectic (A * B - B * A) := by
  unfold IsInfinitesimallySymplectic at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem symplecticMatrix : IsInfinitesimallySymplectic (J (Fin g) R) := by rw [IsInfinitesimallySymplectic, J_transpose, neg_mul, neg_add_cancel]
theorem isInfinitesimallySymplectic_map {S : Type} [CommRing S] (f : R →+* S) {A : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem vecMulVec_mulVec_eq_smul (u v w : SymplecticIndex g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def exists_lattice_matrix_factorization (u v : SymplecticIndex g → R) : MatrixFamily g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem symProd_mulVec (u v z : SymplecticIndex g → R) : exists_lattice_matrix_factorization u v *ᵥ z = logDeriv2 v z • u + logDeriv2 u z • v := by
  rw [exists_lattice_matrix_factorization, ← mulVec_mulVec, add_mulVec, vecMulVec_mulVec_eq_smul, vecMulVec_mulVec_eq_smul, form_apply, form_apply]
theorem sym_comm (u v : SymplecticIndex g → R) : exists_lattice_matrix_factorization u v = exists_lattice_matrix_factorization v u := by rw [exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, add_comm]
theorem symProd_isInfinitesimallySymplectic (u v : SymplecticIndex g → R) : IsInfinitesimallySymplectic (exists_lattice_matrix_factorization u v) := iff_form_skew.2 fun a b => by
  simp only [symProd_mulVec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [pairing_antisymm2 a u, pairing_antisymm2 a v]; ring
theorem bracket_symProd_eq_add {A : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) (u v : SymplecticIndex g → R) : A * exists_lattice_matrix_factorization u v - exists_lattice_matrix_factorization u v * A = exists_lattice_matrix_factorization (A *ᵥ u) v + exists_lattice_matrix_factorization u (A *ᵥ v) :=
  ext_of_mulVec fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, symProd_mulVec, mulVec_add, mulVec_smul, iff_form_skew.1 a]
    module
theorem symProd_sandwich_eq_smul (u : SymplecticIndex g → R) (A : MatrixFamily g R) : exists_lattice_matrix_factorization u u * A * exists_lattice_matrix_factorization u u = (2 * logDeriv2 u (A *ᵥ u)) • exists_lattice_matrix_factorization u u := ext_of_mulVec fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, symProd_mulVec, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem sub_left2 (u u' v : SymplecticIndex g → R) : exists_lattice_matrix_factorization (u - u') v = exists_lattice_matrix_factorization u v - exists_lattice_matrix_factorization u' v := ext_of_mulVec fun z => by
  simp only [sub_mulVec, symProd_mulVec, map_sub, LinearMap.sub_apply]; module
theorem symProd_smul_left (c : R) (u v : SymplecticIndex g → R) : exists_lattice_matrix_factorization (c • u) v = c • exists_lattice_matrix_factorization u v := ext_of_mulVec fun z => by
  simp only [smul_mulVec, symProd_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def taggedConsistencyRows (b : Fin n → MatrixFamily g ℤ) : Vec2 n R →ₗ[R] MatrixFamily g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → MatrixFamily g ℤ}
theorem latticeMap_apply (x : Vec2 n R) : taggedConsistencyRows R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem basisCombination_map {S : Type} [CommRing S] (f : R →+* S) (x : Vec2 n R) : (taggedConsistencyRows R b x).map f = taggedConsistencyRows S b (f ∘ x) := by
  ext p q; simp [latticeMap_apply, Matrix.sum_apply]
end
structure AuxVar2 (L : LieLattice2 n) (b : Fin n → MatrixFamily g ℤ) : Prop where
  inj : Function.Injective (taggedConsistencyRows ℤ b)
  sp : ∀ i, IsInfinitesimallySymplectic (b i)
  hSurj13 : ∀ A, IsInfinitesimallySymplectic A → ∃ a, taggedConsistencyRows ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem localShiftPoint (g : ℕ) : ∃ (n : ℕ) (L : LieLattice2 n) (b : Fin n → MatrixFamily g ℤ), AuxVar2 L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (MatrixFamily g ℤ)) (symplecticLieAlgebra g ℤ)
  let b : Fin n → MatrixFamily g ℤ := fun i => (B i).1
  have e : ∀ a, taggedConsistencyRows ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (taggedConsistencyRows ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have hSurj13 : ∀ A, IsInfinitesimallySymplectic A → ∃ a, taggedConsistencyRows ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => hSurj13 (b i * b j - b j * b i) (commutator_mem4 (B i).2 (B j).2)
  have z : ∀ x, taggedConsistencyRows ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, taggedConsistencyRows ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * taggedConsistencyRows ℤ b x - taggedConsistencyRows ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => ext_of_mulVec fun x => inj ?_⟩, b, inj, fun i => (B i).2, hSurj13, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : LieLattice2 n} {b : Fin n → MatrixFamily g ℤ} (h : AuxVar2 L b)
include h
section
variable {R : Type} [CommRing R]
theorem AuxVar2.monoElt (x y : Vec2 n R) : taggedConsistencyRows R b (ad L R x *ᵥ y) = taggedConsistencyRows R b x * taggedConsistencyRows R b y - taggedConsistencyRows R b y * taggedConsistencyRows R b x :=
  HermitianTransfer.B.monoElt _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem AuxVar2.repMatrix (x : Vec2 n R) : IsInfinitesimallySymplectic (taggedConsistencyRows R b x) :=
  latticeMap_apply (b := b) x ▸ (symplecticLieAlgebra g R).sum_mem fun i _ => (symplecticLieAlgebra g R).smul_mem (x i) (isInfinitesimallySymplectic_map (Int.castRingHom R) (h.sp i))
end
theorem AuxVar2.basisCombination_injective_zmod {N : ℕ} (p : 0 < N) : Function.Injective (taggedConsistencyRows (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, taggedConsistencyRows ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((basisCombination_map (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : taggedConsistencyRows ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.hSurj13 (of B) (by
    have := h.repMatrix a
    rw [e', IsInfinitesimallySymplectic, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem AuxVar2.basisCombination_injective : Function.Injective (taggedConsistencyRows R b) := by
  have a : LinearIndependent ℤ fun i (p : SymplecticIndex g × SymplecticIndex g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [latticeMap_apply, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [latticeMap_apply, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem AuxVar2.exists_coords_of_symplectic {A : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) : ∃ x, taggedConsistencyRows R b x = A := by
  have e : ∀ S : MatrixFamily g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (taggedConsistencyRows R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.hSurj13 (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [IsInfinitesimallySymplectic, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : MatrixFamily g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have hJMap : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : MatrixFamily g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← basisCombination_map, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, hJMap, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold IsInfinitesimallySymplectic at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem form_self_eq_zero (u : SymplecticIndex g → R) : logDeriv2 u u = 0 := CharZero.eq_neg_self_iff.1 (pairing_antisymm2 u u)
omit [CharZero R] in
theorem exists_pairing_eq_one {w : SymplecticIndex g → R} (h : w ≠ 0) : ∃ z, logDeriv2 w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [form_symplecticMatrix_mulVec, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem eq_zero_of_symProd_eq_zero {r w : SymplecticIndex g → R} (h : w ≠ 0) (e : exists_lattice_matrix_factorization r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := exists_pairing_eq_one h
  have a := symProd_mulVec r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (logDeriv2 · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem eq_zero_of_commute_rankOne {A : MatrixFamily g R} (a : IsInfinitesimallySymplectic A) (h : ∀ u, u ≠ 0 → A * exists_lattice_matrix_factorization u u - exists_lattice_matrix_factorization u u * A = 0) : A = 0 := ext_of_mulVec fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [bracket_symProd_eq_add a, sym_comm u, ← two_smul R] at this
  rw [eq_zero_of_symProd_eq_zero z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem castRat_basisCombination {b : Fin n → MatrixFamily g ℤ} (a : Vec2 n ℤ) : intToRat (taggedConsistencyRows ℤ b a) = taggedConsistencyRows ℚ b (matrixCentralizer a) := basisCombination_map (Int.castRingHom ℚ) a
theorem toReal_basisCombination {b : Fin n → MatrixFamily g ℤ} (a : Vec2 n ℚ) : toR (taggedConsistencyRows ℚ b a) = taggedConsistencyRows ℝ b (countable_algebraicClosure_rat a) := basisCombination_map (Rat.castHom ℝ) a
theorem intToRat_injective : Function.Injective (intToRat : MatrixFamily g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem ratToReal_injective : Function.Injective (toR : MatrixFamily g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem of_cast {B : MatrixFamily g ℤ} (h : IsInfinitesimallySymplectic (intToRat B)) : IsInfinitesimallySymplectic B := intToRat_injective (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem basisCombination_single {b : Fin n → MatrixFamily g ℤ} (i : Fin n) : taggedConsistencyRows ℚ b (Pi.single i 1) = intToRat (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem castReal_castRat_eq_castInt {R : Type} [Field R] [CharZero R] (B : MatrixFamily g ℤ) : (intToRat B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure termModel (D : Datum2) (b : Fin D.n → MatrixFamily g ℤ) (π : CoordinateFamily g → Vec2 D.n ℝ) : Prop extends AuxVar2 D.L b where
  bij : Set.BijOn π (siegelProof g) D.X
  hcLe2 : ∀ τ ∈ siegelProof g, hcLe2 τ = (2 : ℝ) • taggedConsistencyRows ℝ b (π τ)
theorem exists_basis_of_siegelModel {D : Datum2} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {π} (h : IsSiegelModel D ρ π) : ∃ b, ρ = taggedConsistencyRows ℚ b ∧ termModel D b π := by
  obtain ⟨h1, h2, h3, h4, h5, hProp⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [matrixCentralizer, e]⟩
  obtain rfl : ρ = taggedConsistencyRows ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, basisCombination_single]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := matrixCentralizer x) (a₂ := matrixCentralizer y) (by
    rw [← castRat_basisCombination, ← castRat_basisCombination, e])) i), fun i => of_cast ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => intToRat_injective ?_⟩, h5,
    fun τ t => (hProp τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, castReal_castRat_eq_castInt]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (isInfinitesimallySymplectic_map (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, intToRat_injective ((castRat_basisCombination c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, ← Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (castRat_basisCombination (b := b) fun k => D.L.c i k j).symm
    rw [ad_eq_ad_linear, adLinear, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem exists_representation_and_projection (l1 : coefficientNorm2) (locUnif : LocalUniformization) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) : SiegelModelExists := fun g => by
  obtain ⟨n, L, b, h⟩ := localShiftPoint g
  have p0 : ∀ τ, ∃ x, τ ∈ siegelProof g → hcLe2 τ = (2 : ℝ) • taggedConsistencyRows ℝ b x := fun τ => by
    by_cases t : τ ∈ siegelProof g
    · obtain ⟨x, hx⟩ := h.exists_coords_of_symplectic ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : HermitianTransfer.PeriodRepresentation L (π τ₀) g 0 := ⟨fun i => intToRat (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.basisCombination_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => isInfinitesimallySymplectic_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, latticeMap_apply]; simp only [castReal_castRat_eq_castInt])⟩
  have io : ∀ x, c.coordinateEmbedding2 x = (2 : ℝ) • taggedConsistencyRows ℝ b x := fun x => by
    rw [double_eq_add, central_linear_apply, Fin.sum_univ_zero, add_zero, rho_linear_apply, latticeMap_apply]; simp only [c, castReal_castRat_eq_castInt]
  have hTauRel : ∀ τ ∈ siegelProof g, c.Corresponds τ (π τ) := fun τ t => corresponds_of_matrix_eq c l1 t ((hπ τ t).trans (io _).symm)
  have o := hTauRel _ t₀
  have m : π τ₀ ∈ periodPoints2 L := open HermitianTransfer.HermitianLiftConstruction in
    ⟨ResidueVector c (spliceInputs_sq_eq_neg_one l1 o), .of_dotProduct_mulVec_pos (polynomial_matrix_degree_bounds killing_matrix_transpose (ad_skew_killing _)) fun y hy => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, ← trace_neg, ← mul_neg]
      refine trace_mul_pos (neg_traceForm_mul_reflection_posDef l1 locUnif o) ?_ fun e => hy (h.basisCombination_injective ((eq_zero_of_commute_rankOne (h.repMatrix y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := ad_skew_traceForm c y
        have b := ad_mul_reflection_eq c (spliceInputs_sq_eq_neg_one l1 o) y
        change _ = _ * -ad L ℝ (exceptionRateNNReal L _ *ᵥ y)
        generalize ad L ℝ (exceptionRateNNReal L _ *ᵥ y) = E at *
        generalize exceptionRateNNReal L _ = θ at *
        linear_combination (norm := noncomm_ring) traceForm2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.exists_coords_of_symplectic (symProd_isInfinitesimallySymplectic u u)
        rw [← hx, ← h.monoElt, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, taggedConsistencyRows ℚ b, π, h.basisCombination_injective, fun A => ⟨h.exists_coords_of_symplectic, fun ⟨x, e⟩ => e ▸ h.repMatrix x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (castRat_basisCombination c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.monoElt,
    ⟨fun τ t => HermitianTransfer.HermitianLiftConstruction.mem_hermitianDomain_of_corresponds pt m (hTauRel τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [basisCombination_single, toR, castReal_castRat_eq_castInt]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.hSurj13 B (of_cast (e ▸ h.repMatrix a))
    exact ⟨c, h.basisCombination_injective (e.trans (castRat_basisCombination c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, affine_representation_injective c ((hTauRel τ o.1.1).2.symm.trans o.2)⟩

end PureShimura2.LinearGroup.ResidueSubspaceFamily
