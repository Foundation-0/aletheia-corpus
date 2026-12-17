/- Reading edition
Extends rational subspaces to the sequence quotient algebra via dual functionals, and
translates congruence conditions on coherent integer sequences into equalities of limit
matrices preserving subspaces, brackets and Killing forms.
-/

import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.LinearGroup
open Matrix Module PureShimura2.L
variable {n m : ℕ} {U U' V : RationalSubspace n}

def hStab2 (U : RationalSubspace n) : Submodule firstCoordsSubmodule (Vec2 n firstCoordsSubmodule) where
  carrier := {y | ∀ φ : firstCoordsSubmodule →ₗ[ℚ] ℚ, φ ∘ y ∈ U}
  zero_mem' φ := (congrArg (· ∈ U) (funext fun _ => φ.map_zero)).mpr U.zero_mem
  add_mem' a b φ := (congrArg (· ∈ U) (funext fun _ => φ.map_add _ _)).mpr (U.add_mem (a φ) (b φ))
  smul_mem' c _ h φ := h (φ ∘ₗ LinearMap.mulLeft ℚ c)
theorem exists_rat_retraction : ∃ φ : firstCoordsSubmodule →ₗ[ℚ] ℚ, ∀ q, φ (algebraMap ℚ firstCoordsSubmodule q) = q :=
  ((Algebra.linearMap ℚ firstCoordsSubmodule).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ firstCoordsSubmodule).injective)).imp
    fun _ h q => LinearMap.congr_fun h q
theorem dual_comp_ratEmbed (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (x : Vec2 n ℚ) : φ ∘ auxWidth x = φ 1 • x := funext fun i => by
  show φ (algebraMap ℚ firstCoordsSubmodule (x i)) = φ 1 * x i
  rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul, mul_comm]
theorem dual_comp_ratEmbed_mulVec (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) (α : weights5 m n ℚ) (y : Vec2 n firstCoordsSubmodule) : φ ∘ (ratMatrixToAlgebra α *ᵥ y) = α *ᵥ (φ ∘ y) := funext fun i => by
  show φ (∑ j, algebraMap ℚ firstCoordsSubmodule (α i j) * y j) = ∑ j, α i j * φ (y j)
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]
theorem sector_and_auxiliary_inputs {y z : Vec2 n firstCoordsSubmodule} (h : ∀ φ : firstCoordsSubmodule →ₗ[ℚ] ℚ, φ ∘ y = φ ∘ z) : y = z := funext fun i =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by rw [map_sub, sub_eq_zero]; exact congrFun (h φ) i)
theorem ratEmbed_mem_baseChange_iff {x : Vec2 n ℚ} : auxWidth x ∈ hStab2 U ↔ x ∈ U :=
  ⟨fun h => let ⟨φ, e⟩ := exists_rat_retraction; (congrArg (· ∈ U) (funext fun i => e (x i))).mp (h φ), fun h φ => dual_comp_ratEmbed φ x ▸ U.smul_mem _ h⟩
theorem baseChange_mono (h : U ≤ V) : hStab2 U ≤ hStab2 V := fun _ a φ => h (a φ)
theorem mem_baseChange_top (y : Vec2 n firstCoordsSubmodule) : y ∈ hStab2 ⊤ := fun _ => trivial
theorem eq_zero_of_mem_baseChange_bot {y : Vec2 n firstCoordsSubmodule} (h : y ∈ hStab2 ⊥) : y = 0 := sector_and_auxiliary_inputs fun φ => (h φ).trans (funext fun _ => φ.map_zero.symm)
theorem mem_baseChange_inf {y : Vec2 n firstCoordsSubmodule} (a : y ∈ hStab2 U) (b : y ∈ hStab2 V) : y ∈ hStab2 (U ⊓ V) := fun φ => ⟨a φ, b φ⟩
theorem ratEmbed_mulVec_mem_baseChange {α : weights5 m n ℚ} {W : RationalSubspace m} (h : ∀ x ∈ U, α *ᵥ x ∈ W) {y : Vec2 n firstCoordsSubmodule} (a : y ∈ hStab2 U) : ratMatrixToAlgebra α *ᵥ y ∈ hStab2 W :=
  fun φ => dual_comp_ratEmbed_mulVec φ α y ▸ h _ (a φ)
theorem mulVec_dual_eq_zero {α : weights5 m n ℚ} {y : Vec2 n firstCoordsSubmodule} (h : ratMatrixToAlgebra α *ᵥ y = 0) (φ : firstCoordsSubmodule →ₗ[ℚ] ℚ) : α *ᵥ (φ ∘ y) = 0 := by
  rw [← dual_comp_ratEmbed_mulVec, h]; exact funext fun _ => φ.map_zero
theorem proj (U : RationalSubspace n) : ∃ P : SquareMatrix n ℚ, (∀ x, P *ᵥ x ∈ U) ∧ ∀ x ∈ U, P *ᵥ x = x := by
  obtain ⟨f, h⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (U.subtype ∘ₗ f), fun x => ?_, fun x a => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(f x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, a⟩)]
theorem baseChange_le_of_generators {W : Submodule firstCoordsSubmodule (Vec2 n firstCoordsSubmodule)} (h : ∀ x ∈ U, auxWidth x ∈ W) : hStab2 U ≤ W := fun y a => by
  obtain ⟨P, p, q⟩ := proj U
  have e : ratMatrixToAlgebra P *ᵥ y = y := sector_and_auxiliary_inputs fun φ => (dual_comp_ratEmbed_mulVec φ P y).trans (q _ (a φ))
  rw [← e, pi_eq_sum_univ' y, mulVec_sum]
  refine sum_mem fun j _ => ?_
  rw [mulVec_smul, ← ratVecEmbed_single, ratEmbed_mulVec]
  exact W.smul_mem _ (h _ (p _))
theorem natCast_smul_mem_iff {M : Type} [AddCommGroup M] [Module ℚ M] {W : Submodule ℚ M} {d : ℕ} (p : 0 < d) {x : M} :
    (d : ℚ) • x ∈ W ↔ x ∈ W := W.smul_mem_iff (Nat.cast_ne_zero.2 p.ne')
theorem hStepLe3 {W : RationalSubspace n} (h : ∀ a, matrixCentralizer a ∈ U → matrixCentralizer a ∈ W) : U ≤ W := fun x a => by
  obtain ⟨d, A, _, p, e, -⟩ := exists_common_denominator_vec x x
  exact (natCast_smul_mem_iff p).1 (e ▸ h A (e ▸ U.smul_mem _ a))
theorem val_prod_le_add {g : weights5 m n firstCoordsSubmodule} {W : Submodule firstCoordsSubmodule (Vec2 m firstCoordsSubmodule)} (h : ∀ x ∈ U, g *ᵥ auxWidth x ∈ W) : ∀ y ∈ hStab2 U, g *ᵥ y ∈ W :=
  baseChange_le_of_generators (W := W.comap g.mulVecLin) h
theorem mul_le' {g : weights5 m n firstCoordsSubmodule} {W : Submodule firstCoordsSubmodule (Vec2 m firstCoordsSubmodule)} (h : ∀ a, matrixCentralizer a ∈ U → g *ᵥ auxWidth (matrixCentralizer a) ∈ W) :
    ∀ y ∈ hStab2 U, g *ᵥ y ∈ W := val_prod_le_add (hStepLe3 (W := ((W.comap g.mulVecLin).restrictScalars ℚ).comap auxWidth) h)
theorem exists_int_complement_projector (U : RationalSubspace n) : ∃ (d : ℕ) (Q : SquareMatrix n ℤ), 0 < d ∧ (∀ x ∈ U, queryKey Q *ᵥ x = 0) ∧ ∀ x, (d : ℚ) • x - queryKey Q *ᵥ x ∈ U := by
  obtain ⟨P, p, q⟩ := proj U
  obtain ⟨d, Q, _, a, e, -⟩ := exists_common_denominator_matrix (1 - P) 1
  refine ⟨d, Q, a, fun x b => ?_, fun x => ?_⟩ <;> rw [e, smul_mulVec, sub_mulVec, one_mulVec]
  · rw [q x b, sub_self, smul_zero]
  · rw [← smul_sub, sub_sub_cancel]; exact U.smul_mem _ (p x)
theorem limVec_mem_baseChange {b : ℕ → Vec2 n ℤ} (h : ∀ N, matrixCentralizer (b N) ∈ U) : hWitness b ∈ hStab2 U := fun φ => by
  obtain ⟨d, Q, p, q, r⟩ := exists_int_complement_projector U
  have e : (fun N => Q *ᵥ b N) = fun _ => 0 := funext fun N => intCastVec_injective (by rw [int_cast_mulVec_rat, q _ (h N), cast_zero4])
  have := r (φ ∘ hWitness b)
  rwa [mulVec_dual_eq_zero (by rw [← preservesLie_complexify, ← limVec_mulVec, e, limVec_const, cast_zero4, map_zero]), sub_zero, natCast_smul_mem_iff p] at this

variable {u u' : ℕ → SquareMatrix n ℤ} {v : ℕ → SquareMatrix m ℤ}
theorem mapsSubspace_iff_baseChange (c : IsCoherentSeq u) : IsModularlyIntertwined u U U' ↔ ∀ y ∈ hStab2 U, smooth_hypersurfaces_result u *ᵥ y ∈ hStab2 U' := by
  refine ⟨fun h => mul_le' fun a b => ?_, fun h N p a b => ?_⟩
  · have : ∀ N : ℕ, ∃ z, matrixCentralizer z ∈ U' ∧ (0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - z) i) := fun N => by
      by_cases p : 0 < N
      exacts [(h N p a b).imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨0, by rw [cast_zero4]; exact U'.zero_mem, fun e => absurd e p⟩]
    choose z e e' using this
    rw [← limVec_const, ← limVec_mulVec, limVec_eq_of_congr e']
    exact limVec_mem_baseChange e
  · obtain ⟨d, Q, p', q, r⟩ := exists_int_complement_projector U'
    have t := Nat.mul_pos p' p
    have := (dvd_mulVec_iff_limMatrix_zero ((IsCoherentSeq.const Q).mul c) (a := a)).2 (by
      rw [limMatrix_mul, preservesLie_complexify, ← mulVec_mulVec]; exact eq_zero_of_mem_baseChange_bot (ratEmbed_mulVec_mem_baseChange q (h _ (ratEmbed_mem_baseChange_iff.2 b)))) _ t
    choose z e using this
    refine ⟨u (d * N) *ᵥ a - (N : ℤ) • z, (natCast_smul_mem_iff p').1 ((congrArg (· ∈ U') (funext fun i => ?_)).mp (r (matrixCentralizer (u (d * N) *ᵥ a)))),
      fun i => ?_⟩
    · rw [← int_cast_mulVec_rat, mulVec_mulVec]
      simp only [matrixCentralizer, Pi.sub_apply, Pi.smul_apply, e, smul_eq_mul]
      push_cast; ring
    · rw [← sub_add]
      exact dvd_add (dvd_mulVec_sub (c N _ t (Dvd.intro_left _ rfl)) a i) (Dvd.intro _ rfl)
theorem mapsSubspace_of_ratVectors (c : IsCoherentSeq u) (h : ∀ x ∈ U, smooth_hypersurfaces_result u *ᵥ auxWidth x ∈ hStab2 U') : IsModularlyIntertwined u U U' := (mapsSubspace_iff_baseChange c).2 (val_prod_le_add h)
theorem transports_iff_limMatrix (c : IsCoherentSeq u) {a a' : Vec2 n ℚ} : shareChannel u a a' ↔ smooth_hypersurfaces_result u *ᵥ auxWidth a = auxWidth a' :=
  ⟨fun ⟨d, A, A', p, e, e', h⟩ => by rwa [congr_mulVec_iff_limMatrix c, e, e', map_smul, map_smul, mulVec_smul, evaluation_eq_and_mem_of_height_bounds p] at h, fun h => by
    obtain ⟨d, A, A', p, e, e'⟩ := exists_common_denominator_vec a a'
    exact ⟨d, A, A', p, e, e', by rwa [congr_mulVec_iff_limMatrix c, e, e', map_smul, map_smul, mulVec_smul, evaluation_eq_and_mem_of_height_bounds p]⟩⟩
theorem intCongr_iff_limMatrix_intertwines (c : IsCoherentSeq u) (c' : IsCoherentSeq v) {A B : weights5 m n ℤ} :
    (∀ N, 0 < N → sameValueAt N (v N * A) (B * u N)) ↔ smooth_hypersurfaces_result v * ratMatrixToAlgebra (queryKey A) = ratMatrixToAlgebra (queryKey B) * smooth_hypersurfaces_result u :=
  (congr_iff_limMatrix_eq (c'.mul (.const A)) ((IsCoherentSeq.const B).mul c)).trans (by rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify, preservesLie_complexify])
theorem ratCongr_iff_limMatrix_intertwines (c : IsCoherentSeq u) (c' : IsCoherentSeq v) {α β : weights5 m n ℚ} : IsRationallyIntertwined u v α β ↔ smooth_hypersurfaces_result v * ratMatrixToAlgebra α = ratMatrixToAlgebra β * smooth_hypersurfaces_result u :=
  ⟨fun ⟨d, A, B, p, e, e', h⟩ => by
    rwa [intCongr_iff_limMatrix_intertwines c c', queryKey, queryKey, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, evaluation_eq_and_mem_of_height_bounds p] at h, fun h => by
    obtain ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_matrix α β
    exact ⟨d, A, B, p, e, e', by rwa [intCongr_iff_limMatrix_intertwines c c', e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, evaluation_eq_and_mem_of_height_bounds p]⟩⟩
theorem intertwinerOn_iff_baseChange (c : IsCoherentSeq u) (c' : IsCoherentSeq v) {α β : weights5 m n ℚ} :
    congruentIntertwinerOn u v U α β ↔ ∀ y ∈ hStab2 U, smooth_hypersurfaces_result v *ᵥ ratMatrixToAlgebra α *ᵥ y = ratMatrixToAlgebra β *ᵥ smooth_hypersurfaces_result u *ᵥ y := by
  have k : ∀ (d : ℕ) (A B : weights5 m n ℤ), 0 < d → queryKey A = (d : ℚ) • α → queryKey B = (d : ℚ) • β → ∀ y,
      smooth_hypersurfaces_result (fun N => v N * A - B * u N) *ᵥ y = 0 ↔ smooth_hypersurfaces_result v *ᵥ ratMatrixToAlgebra α *ᵥ y = ratMatrixToAlgebra β *ᵥ smooth_hypersurfaces_result u *ᵥ y := fun d A B p e e' y => by
    rw [limMatrix_sub, limMatrix_mul, limMatrix_mul, preservesLie_complexify, preservesLie_complexify, e, e', map_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul, sub_mulVec,
      sub_eq_zero, smul_mulVec, smul_mulVec, evaluation_eq_and_mem_of_height_bounds p, mulVec_mulVec, mulVec_mulVec]
  have w := fun A B : weights5 m n ℤ => (c'.mul (.const A)).sub2 ((IsCoherentSeq.const B).mul c)
  refine ⟨fun ⟨d, A, B, p, e, e', h⟩ y a => (k d A B p e e' y).1
    (mul_le' (W := ⊥) (fun z b => (dvd_mulVec_iff_limMatrix_zero (w A B)).1 fun N q => h N q z b) y a), fun h => ?_⟩
  obtain ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_matrix α β
  exact ⟨d, A, B, p, e, e', fun N q z b => (dvd_mulVec_iff_limMatrix_zero (w A B)).2 ((k d A B p e e' _).2 (h _ (ratEmbed_mem_baseChange_iff.2 b))) N q⟩

theorem mem_of_invertible_mulVec_mem {w w' : SquareMatrix n firstCoordsSubmodule} (e : w * w' = 1) {W : Submodule firstCoordsSubmodule (Vec2 n firstCoordsSubmodule)} (h : ∀ y ∈ W, w *ᵥ y ∈ W) {y : Vec2 n firstCoordsSubmodule}
    (a : w *ᵥ y ∈ W) : y ∈ W := by
  have := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W w.mulVecLin h) fun z => by
    obtain ⟨z, rfl⟩ := W.mkQ_surjective z
    exact ⟨W.mkQ (w' *ᵥ z), congrArg W.mkQ (show w *ᵥ w' *ᵥ z = z by rw [mulVec_mulVec, e, one_mulVec])⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (this (((Submodule.Quotient.mk_eq_zero W).2 a).trans (map_zero _).symm))
theorem eq_of_comp_equiv_symm_eq {g g' : SquareMatrix n firstCoordsSubmodule} (e : g * g' = 1) (h : ∀ y ∈ hStab2 U, g *ᵥ y ∈ hStab2 U') (r : finrank ℚ U' ≤ finrank ℚ U) :
    (∀ y ∈ hStab2 U', g' *ᵥ y ∈ hStab2 U) ∧ finrank ℚ U ≤ finrank ℚ U' := by
  obtain ⟨f, i⟩ := finrank_le_iff_exists_linearMap.1 r
  obtain ⟨T, t⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofInjective (U.subtype ∘ₗ f) (U.injective_subtype.comp i))
  have a : ∀ (S : Vec2 n ℚ →ₗ[ℚ] Vec2 n ℚ) x, LinearMap.toMatrix' S *ᵥ x = S x := fun S x => by rw [← toLin'_apply, toLin'_toMatrix']
  have b : ∀ x ∈ U', LinearMap.toMatrix' T.toLinearMap *ᵥ x ∈ U := fun x c => by
    rw [a]; exact (congrArg (· ∈ U) (t ⟨x, c⟩)).mp (f ⟨x, c⟩).2
  have k : ∀ y, ratMatrixToAlgebra (LinearMap.toMatrix' T.toLinearMap) *ᵥ y ∈ hStab2 U → g' *ᵥ y ∈ hStab2 U := fun y c =>
    mem_of_invertible_mulVec_mem (w := ratMatrixToAlgebra (LinearMap.toMatrix' T.toLinearMap) * g) (w' := g' * ratMatrixToAlgebra (LinearMap.toMatrix' T.symm.toLinearMap))
      (by rw [mul_assoc, ← mul_assoc g, e, one_mul, ← ratEmbed_mul, ← LinearMap.toMatrix'_comp, T.comp_symm, LinearMap.toMatrix'_id, ratEmbed_one])
      (fun z d => by rw [← mulVec_mulVec]; exact ratEmbed_mulVec_mem_baseChange b (h z d)) (by rwa [mulVec_mulVec, mul_assoc, e, mul_one])
  refine ⟨fun y c => k y (ratEmbed_mulVec_mem_baseChange b c), (T.symm.finrank_map_eq U).symm.trans_le (Submodule.finrank_mono ?_)⟩
  rintro _ ⟨x, c, rfl⟩
  have := h _ (k (auxWidth (T.symm x)) (by rw [ratEmbed_mulVec, a, ratEmbed_mem_baseChange_iff]; simpa using c))
  rwa [mulVec_mulVec, e, one_mulVec, ratEmbed_mem_baseChange_iff] at this
theorem finrank_le_of_mapsTo {g g' : SquareMatrix n firstCoordsSubmodule} (e : g * g' = 1) (h : ∀ y ∈ hStab2 U, g *ᵥ y ∈ hStab2 U') : finrank ℚ U ≤ finrank ℚ U' :=
  (le_total _ _).elim id fun r => (eq_of_comp_equiv_symm_eq e h r).2

theorem adjoint_map_ringHom {R S : Type} [CommRing R] [CommRing S] (L : LieLattice2 n) (φ : R →+* S) (x : Vec2 n R) :
    (ad L R x).map φ = ad L S (φ ∘ x) := by ext i j; simp [ad, Matrix.sum_apply]
theorem adjoint_ratEmbed (L : LieLattice2 n) (x : Vec2 n ℚ) : ad L firstCoordsSubmodule (auxWidth x) = ratMatrixToAlgebra (ad L ℚ x) := (adjoint_map_ringHom L (algebraMap ℚ firstCoordsSubmodule) x).symm
theorem limMatrix_adjoint (L : LieLattice2 n) (x : ℕ → Vec2 n ℤ) : smooth_hypersurfaces_result (fun N => ad L ℤ (x N)) = ad L firstCoordsSubmodule (hWitness x) := by
  rw [hWitness, ← adjoint_map_ringHom, smooth_hypersurfaces_result]; congr 1; ext i j N
  simp only [ad, of_apply, Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, smul_eq_mul]; rfl
theorem killingMatrix_ratEmbed (L : LieLattice2 n) : killingMatrix2 L firstCoordsSubmodule = ratMatrixToAlgebra (killingMatrix2 L ℚ) := Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ firstCoordsSubmodule) _).symm
theorem homogeneous_trans {L : LieLattice2 n} {L' : LieLattice2 m} {g : weights5 m n firstCoordsSubmodule}
    (h : ∀ a, g * ad L firstCoordsSubmodule (auxWidth (matrixCentralizer a)) = ad L' firstCoordsSubmodule (g *ᵥ auxWidth (matrixCentralizer a)) * g) (x : Vec2 n firstCoordsSubmodule) : g * ad L firstCoordsSubmodule x = ad L' firstCoordsSubmodule (g *ᵥ x) * g := by
  have e := fun i => h (Pi.single i 1)
  simp only [ratVecEmbed_single, ad_eq_ad_linear] at e
  rw [ad_eq_ad_linear, ad_eq_ad_linear, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
namespace LocalCompatibility2
variable {D : Datum2} {u u' : ℕ → SquareMatrix D.n ℤ} (w : LocalCompatibility2 D u u')
include w
theorem symm : LocalCompatibility2 D u' u := ⟨fun N N' p d => (w.action_entry_compatible N N' p d).symm, fun N p a => (w.monoElt N p a).symm, fun N p => (w.inv N p).symm⟩
theorem c : IsCoherentSeq u := fun N N' p d => (w.action_entry_compatible N N' p d).1
theorem i : smooth_hypersurfaces_result u * smooth_hypersurfaces_result u' = 1 := by rw [← limMatrix_mul, ← limMatrix_const_one]; exact limMatrix_eq_of_congr fun N p => (w.inv N p).2
theorem nonsing_inv_mul_eq_one (y : Vec2 D.n firstCoordsSubmodule) : smooth_hypersurfaces_result u *ᵥ smooth_hypersurfaces_result u' *ᵥ y = y := by rw [mulVec_mulVec, w.i, one_mulVec]
theorem h : harm D.L (smooth_hypersurfaces_result u) := homogeneous_trans fun a => by
  rw [← limVec_const, ← limVec_mulVec, ← limMatrix_adjoint, ← limMatrix_adjoint, ← limMatrix_mul, ← limMatrix_mul]; exact limMatrix_eq_of_congr fun N p => (w.monoElt N p a).1
theorem k (y z : Vec2 D.n firstCoordsSubmodule) : bounded_generated_field_properties D (smooth_hypersurfaces_result u *ᵥ y) (smooth_hypersurfaces_result u *ᵥ z) = bounded_generated_field_properties D y z := by
  rw [bounded_generated_field_properties, bounded_generated_field_properties, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, w.h.killingMatrix2 w.i]
end LocalCompatibility2

end PureShimura2.LinearGroup
