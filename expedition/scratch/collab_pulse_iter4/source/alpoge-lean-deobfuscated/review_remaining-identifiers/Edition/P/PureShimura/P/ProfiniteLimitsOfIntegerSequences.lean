/- Reading edition
Builds a rational algebra receiving integer sequences modulo eventually divisible ones,
and shows congruence-coherent matrix and vector sequences correspond to well-behaved
limits compatible with products, differences and rational embeddings.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.L.LatticeActionImages
import P.Siegel.I.IntegralSymplecticMatrixLifting

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L
variable {n m k N : ℕ}

open TensorProduct in
theorem compare_of_coordinate_dependence (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure SequenceQuotientData where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem sequenceQuotientData_nonempty : Nonempty SequenceQuotientData := by
  obtain ⟨A, _, _, f, h⟩ := compare_of_coordinate_dependence (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def firstCoordsSubmodule : Type := sequenceQuotientData_nonempty.some.A
instance : CommRing firstCoordsSubmodule := sequenceQuotientData_nonempty.some.r
instance : Algebra ℚ firstCoordsSubmodule := sequenceQuotientData_nonempty.some.a
def hat : (ℕ → ℤ) →+* firstCoordsSubmodule := sequenceQuotientData_nonempty.some.h
theorem hOneLeZ2 (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (sequenceQuotientData_nonempty.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem dvd_of_hat_eq_zero (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (sequenceQuotientData_nonempty.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial firstCoordsSubmodule := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from dvd_of_hat_eq_zero 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem hat_const (a : ℤ) : hat (fun _ => a) = algebraMap ℚ firstCoordsSubmodule a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev weights5 (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev queryKey (A : weights5 m n ℤ) : weights5 m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : weights5 m n ℤ}
theorem congr_iff_reduce_eq2 : sameValueAt N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem congr_refl2 : sameValueAt N A A := congr_iff_reduce_eq2.2 rfl
theorem sameValueAt_symm (h : sameValueAt N A B) : sameValueAt N B A := congr_iff_reduce_eq2.2 (congr_iff_reduce_eq2.1 h).symm
theorem sameValueAt_trans (h : sameValueAt N A B) (h' : sameValueAt N B C) : sameValueAt N A C := congr_iff_reduce_eq2.2 ((congr_iff_reduce_eq2.1 h).trans (congr_iff_reduce_eq2.1 h'))
theorem sameValueAt_mul2 {A' B' : weights5 n k ℤ} (h : sameValueAt N A B) (h' : sameValueAt N A' B') : sameValueAt N (A * A') (B * B') := congr_iff_reduce_eq2.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, congr_iff_reduce_eq2.1 h, congr_iff_reduce_eq2.1 h'])
theorem sameValueAt_of_dvd {N' : ℕ} (d : N ∣ N') (h : sameValueAt N' A B) : sameValueAt N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem dvd_mulVec_sub (h : sameValueAt N A B) (a : Vec2 n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def IsCoherentSeq (u : ℕ → weights5 m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N')
def smooth_hypersurfaces_result (u : ℕ → weights5 m n ℤ) : weights5 m n firstCoordsSubmodule := (Matrix.of fun i j N => u N i j).map hat
def hWitness (x : ℕ → Vec2 n ℤ) : Vec2 n firstCoordsSubmodule := hat ∘ fun i N => x N i
def ratMatrixToAlgebra : weights5 m n ℚ →ₗ[ℚ] weights5 m n firstCoordsSubmodule := (Algebra.linearMap ℚ firstCoordsSubmodule).mapMatrix
def auxWidth : Vec2 n ℚ →ₗ[ℚ] Vec2 n firstCoordsSubmodule := (Algebra.linearMap ℚ firstCoordsSubmodule).compLeft (Fin n)
variable {u v : ℕ → weights5 m n ℤ}
theorem IsCoherentSeq.const (A : weights5 m n ℤ) : IsCoherentSeq fun _ => A := fun _ _ _ _ => congr_refl2
theorem IsCoherentSeq.mul {w : ℕ → weights5 n k ℤ} (a : IsCoherentSeq u) (b : IsCoherentSeq w) : IsCoherentSeq fun N => u N * w N :=
  fun N N' p d => sameValueAt_mul2 (a N N' p d) (b N N' p d)
theorem IsCoherentSeq.sub2 (a : IsCoherentSeq u) (b : IsCoherentSeq v) : IsCoherentSeq fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem limMatrix_mul (u : ℕ → weights5 m n ℤ) (w : ℕ → weights5 n k ℤ) : smooth_hypersurfaces_result (fun N => u N * w N) = smooth_hypersurfaces_result u * smooth_hypersurfaces_result w := by
  rw [smooth_hypersurfaces_result, smooth_hypersurfaces_result, smooth_hypersurfaces_result, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem limMatrix_sub (u v : ℕ → weights5 m n ℤ) : smooth_hypersurfaces_result (fun N => u N - v N) = smooth_hypersurfaces_result u - smooth_hypersurfaces_result v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem preservesLie_complexify (A : weights5 m n ℤ) : smooth_hypersurfaces_result (fun _ => A) = ratMatrixToAlgebra (queryKey A) := Matrix.ext fun i j => hat_const (A i j)
theorem limMatrix_eq_of_congr (h : ∀ N, 0 < N → sameValueAt N (u N) (v N)) : smooth_hypersurfaces_result u = smooth_hypersurfaces_result v :=
  sub_eq_zero.1 ((limMatrix_sub u v).symm.trans (Matrix.ext fun i j => hOneLeZ2 _ fun N p => h N p i j))
theorem congr_iff_limMatrix_eq (a : IsCoherentSeq u) (b : IsCoherentSeq v) : (∀ N, 0 < N → sameValueAt N (u N) (v N)) ↔ smooth_hypersurfaces_result u = smooth_hypersurfaces_result v :=
  ⟨limMatrix_eq_of_congr, fun h N p i j => dvd_of_hat_eq_zero (fun N => (u N - v N) i j) (fun N N' p d => a.sub2 b N N' p d i j)
    (congrFun₂ ((limMatrix_sub u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem limVec_mulVec (u : ℕ → weights5 m n ℤ) (x : ℕ → Vec2 n ℤ) : hWitness (fun N => u N *ᵥ x N) = smooth_hypersurfaces_result u *ᵥ hWitness x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem limVec_const (a : Vec2 n ℤ) : hWitness (fun _ => a) = auxWidth (matrixCentralizer a) := funext fun i => hat_const (a i)
theorem limVec_eq_of_congr {x y : ℕ → Vec2 n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : hWitness x = hWitness y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (hOneLeZ2 _ fun N p => h N p i))
theorem congr_mulVec_iff_limMatrix (c : IsCoherentSeq u) {a : Vec2 n ℤ} {b : Vec2 m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ smooth_hypersurfaces_result u *ᵥ auxWidth (matrixCentralizer a) = auxWidth (matrixCentralizer b) := by
  rw [← limVec_const, ← limVec_const, ← limVec_mulVec]
  exact ⟨limVec_eq_of_congr, fun h N p i => dvd_of_hat_eq_zero (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using dvd_mulVec_sub (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem cast_zero4 : matrixCentralizer (0 : Vec2 n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem intCastVec_injective : Function.Injective (matrixCentralizer : Vec2 n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem int_cast_mulVec_rat (A : weights5 m n ℤ) (a : Vec2 n ℤ) : matrixCentralizer (A *ᵥ a) = queryKey A *ᵥ matrixCentralizer a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem dvd_mulVec_iff_limMatrix_zero (c : IsCoherentSeq u) {a : Vec2 n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ smooth_hypersurfaces_result u *ᵥ auxWidth (matrixCentralizer a) = 0 := by
  have := congr_mulVec_iff_limMatrix c (a := a) (b := 0)
  simpa only [sub_zero, cast_zero4, map_zero] using this
theorem ratEmbed_mul (α : weights5 m n ℚ) (β : weights5 n k ℚ) : ratMatrixToAlgebra (α * β) = ratMatrixToAlgebra α * ratMatrixToAlgebra β := Matrix.map_mul (f := algebraMap ℚ firstCoordsSubmodule)
theorem ratEmbed_one : ratMatrixToAlgebra (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ firstCoordsSubmodule)) (map_one (algebraMap ℚ firstCoordsSubmodule))
theorem limMatrix_const_one : smooth_hypersurfaces_result (fun _ => (1 : SquareMatrix n ℤ)) = 1 := by rw [preservesLie_complexify, queryKey, Matrix.map_one _ Int.cast_zero Int.cast_one, ratEmbed_one]
theorem ratEmbed_mulVec (α : weights5 m n ℚ) (x : Vec2 n ℚ) : ratMatrixToAlgebra α *ᵥ auxWidth x = auxWidth (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ firstCoordsSubmodule).map_mulVec α x i).symm
theorem ratVecEmbed_injective : Function.Injective (auxWidth : Vec2 n ℚ → Vec2 n firstCoordsSubmodule) :=
  fun _ _ h => funext fun i => (algebraMap ℚ firstCoordsSubmodule).injective (congrFun h i)
theorem injective_restrict : Function.Injective (ratMatrixToAlgebra : weights5 m n ℚ → weights5 m n firstCoordsSubmodule) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ firstCoordsSubmodule).injective (congrFun₂ h i j)
theorem ratVecEmbed_single (j : Fin n) : auxWidth (matrixCentralizer (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [auxWidth, matrixCentralizer, h]
theorem integral_of_monic_relation (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ firstCoordsSubmodule q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, hat_const, hat_const, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := dvd_of_hat_eq_zero _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem exists_int_of_limMatrix_eq_rat (c : IsCoherentSeq u) {β : weights5 m n ℚ} (h : smooth_hypersurfaces_result u = ratMatrixToAlgebra β) : ∃ B, β = queryKey B := by
  choose B e using fun i j => integral_of_monic_relation (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem exists_int_of_limMatrix_mulVec (c : IsCoherentSeq u) {a : Vec2 n ℤ} {b : Vec2 m ℚ} (h : smooth_hypersurfaces_result u *ᵥ auxWidth (matrixCentralizer a) = auxWidth b) : ∃ B, b = matrixCentralizer B := by
  rw [← limVec_const, ← limVec_mulVec] at h
  choose B e using fun i => integral_of_monic_relation (fun N => (u N *ᵥ a) i) (fun N N' p d => dvd_mulVec_sub (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem evaluation_eq_and_mem_of_height_bounds {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem exists_common_denominator_vec (x : Vec2 n ℚ) (x' : Vec2 m ℚ) : ∃ (d : ℕ) (A : Vec2 n ℤ) (A' : Vec2 m ℤ), 0 < d ∧ matrixCentralizer A = (d : ℚ) • x ∧
    matrixCentralizer A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := Siegel2.CongruenceAndGaloisLifting.exists_denom_bound (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem exists_common_denominator_matrix (α β : weights5 m n ℚ) : ∃ (d : ℕ) (A B : weights5 m n ℤ), 0 < d ∧ queryKey A = (d : ℚ) • α ∧ queryKey B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := Siegel2.CongruenceAndGaloisLifting.exists_denom_bound (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end PureShimura2.LinearGroup
