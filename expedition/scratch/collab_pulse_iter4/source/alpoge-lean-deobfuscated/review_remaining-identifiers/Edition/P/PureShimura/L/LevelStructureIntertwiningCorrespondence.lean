/- Reading edition
Relates integer matrices intertwining a symplectic basis modulo N with congruence
conditions, and builds Galois correspondences between Siegel points with compatible level
structures, including identity, inverse and composition rules.
-/

import P.PureShimura.R.RationalComplexStructuresAndLieAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod coefficientNorm2 GramDeterminantBounds LocalUniformization ArithmeticComputability GaloisCompositionAndLevelFourAction ConjugateExistenceAtEveryLevel)
open Siegel2.CongruenceAndGaloisLifting (gatherAt matrix_congr_iff_exists_smul matrix_congr_refl matrix_congr_symm matrix_congr_trans matrix_congr_of_dvd congrMod_mul symplectic_val_mul_inv symplectic_inv_mul_val)
variable {g n N : ℕ} {L : LieLattice2 n}
def AuxiliaryBounds {R : Type} [CommRing R] (b : Fin n → MatrixFamily g ℤ) (w : MatrixFamily g R) (u : SquareMatrix n R) : Prop :=
  ∀ x, w * taggedConsistencyRows R b x = taggedConsistencyRows R b (u *ᵥ x) * w
def frameZeroSet (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem sameValueAt_iff_reduce_eq2 {A B : SquareMatrix n ℤ} : sameValueAt N A B ↔ frameZeroSet N A = frameZeroSet N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → MatrixFamily g ℤ}
section
variable {R : Type} [CommRing R] {w w' : MatrixFamily g R} {u u' : SquareMatrix n R}
theorem AuxiliaryBounds.one2 : AuxiliaryBounds b (1 : MatrixFamily g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem AuxiliaryBounds.mul (a' : AuxiliaryBounds b w' u') (a : AuxiliaryBounds b w u) : AuxiliaryBounds b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem evaluation_eq_and_mem_of_height_bounds (i : w * w' = 1) {A B : MatrixFamily g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem AuxiliaryBounds.model_hom_ext_of_projection (j : Function.Injective (taggedConsistencyRows R b)) (i : w * w' = 1) (a : AuxiliaryBounds b w u) (a' : AuxiliaryBounds b w u') : u = u' :=
  ext_of_mulVec fun x => j (evaluation_eq_and_mem_of_height_bounds i ((a x).symm.trans (a' x)))
theorem AuxiliaryBounds.monoElt (h : AuxVar2 L b) (j : Function.Injective (taggedConsistencyRows R b)) (i : w * w' = 1) (a : AuxiliaryBounds b w u) (x : Vec2 n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := ext_of_mulVec fun z => j (evaluation_eq_and_mem_of_height_bounds i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.monoElt, h.monoElt, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem AuxiliaryBounds.map {S : Type} [CommRing S] (f : R →+* S) (a : AuxiliaryBounds b w u) : AuxiliaryBounds b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ taggedConsistencyRows S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ taggedConsistencyRows S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, basisCombination_map] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem AuxiliaryBounds.reduce2 {w : MatrixFamily g ℤ} {u : SquareMatrix n ℤ} (a : AuxiliaryBounds b w u) (N : ℕ) : AuxiliaryBounds b (gatherAt N w) (frameZeroSet N u) := a.map (Int.castRingHom (ZMod N))
theorem intertwines_mod_iff_congr {w : MatrixFamily g ℤ} {u : SquareMatrix n ℤ} :
    AuxiliaryBounds b (gatherAt N w) (frameZeroSet N u) ↔ ∀ a, CongruentMod N (w * taggedConsistencyRows ℤ b a) (taggedConsistencyRows ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, gatherAt N (taggedConsistencyRows ℤ b a) = taggedConsistencyRows (ZMod N) b (Int.castRingHom _ ∘ a) := basisCombination_map _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = frameZeroSet N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [matrix_congr_iff_exists_smul, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem intertwines_mod_iff_rational_congr {w : MatrixFamily g ℤ} {u : SquareMatrix n ℤ} : AuxiliaryBounds b (gatherAt N w) (frameZeroSet N u) ↔
    ∀ a A B, intToRat A = taggedConsistencyRows ℚ b (matrixCentralizer a) → intToRat B = taggedConsistencyRows ℚ b (matrixCentralizer (u *ᵥ a)) → CongruentMod N (w * A) (B * w) :=
  intertwines_mod_iff_congr.trans ⟨fun h a A B p q => by rw [intToRat_injective (p.trans (castRat_basisCombination a).symm), intToRat_injective (q.trans (castRat_basisCombination _).symm)]; exact h a,
    fun h a => h a _ _ (castRat_basisCombination a) (castRat_basisCombination _)⟩
theorem AuxVar2.orbit_eq_exp_image (h : AuxVar2 L b) (w : MatrixFamily g ℤ) (k : ℤ) :
    ∃ u : SquareMatrix n ℤ, ∀ a, taggedConsistencyRows ℤ b (u *ᵥ a) * w = w * taggedConsistencyRows ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, IsInfinitesimallySymplectic A → IsInfinitesimallySymplectic (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold IsInfinitesimallySymplectic at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.hSurj13 _ ((symplecticLieAlgebra g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show taggedConsistencyRows ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem AuxVar2.exists_field_construction (h : AuxVar2 L b) (β : SubFamily g) : ∃ u, AuxiliaryBounds b β.1 u := (h.orbit_eq_exp_image β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def IsLevelTwist (σ : ℂ ≃+* ℂ) (τ τ' : CoordinateFamily g) (w : ℕ → MatrixFamily g ℤ) : Prop := ∃ τ₁ v, ∃ β : SubFamily g, Siegel2.GaloisCompatibleData σ τ τ₁ v ∧ τ' = Siegel2.act2 β.1 τ₁ ∧
  ∀ N, 0 < N → gatherAt N (w N) = gatherAt N (β.1 * v N)
section
variable (routing_lower_bound : GramDeterminantBounds) (c0 : ArithmeticComputability) (hComp11 : GaloisCompositionAndLevelFourAction) (hSizeBound9 : ConjugateExistenceAtEveryLevel) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : CoordinateFamily g} {w w' : ℕ → MatrixFamily g ℤ}
theorem IsLevelTwist.action_entry_compatible (h : IsLevelTwist σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : gatherAt N (w N) = gatherAt N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd d (matrix_congr_iff_exists_smul.2 (e N' p))), map_mul, map_mul, matrix_congr_iff_exists_smul.1 (m.action_entry_compatible N N' p d)]
theorem IsLevelTwist.convolveMatrix (h : IsLevelTwist σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, gatherAt N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • gatherAt N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : gatherAt N (w N)ᵀ = gatherAt N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← matrix_congr_iff_exists_smul.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include hSizeBound9 in
theorem IsLevelTwist.exists_lift_mod (h : IsLevelTwist σ τ τ' w) (p : 0 < N) {x : CoordinateFamily g} (t : x ∈ siegelProof g) : ∃ x' v, IsLevelTwist σ x x' v ∧ gatherAt N (v N) = gatherAt N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := hSizeBound9 g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, matrix_congr_iff_exists_smul.1 q]⟩
include routing_lower_bound
theorem IsLevelTwist.mem_hom_iff_intertwines (h : IsLevelTwist σ τ τ' w) : τ ∈ siegelProof g ∧ τ' ∈ siegelProof g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms routing_lower_bound β m.tgt⟩
theorem IsLevelTwist.of_dist_le2 (m : Siegel2.GaloisCompatibleData σ τ τ' w) : IsLevelTwist σ τ τ' w :=
  ⟨τ', w, 1, m, (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_one_apply routing_lower_bound τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include hComp11 in
theorem correspondence_refl_iff (t : τ ∈ siegelProof g) : IsLevelTwist (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : SubFamily g, τ' = Siegel2.act2 β.1 τ ∧ ∀ N, 0 < N → gatherAt N (w N) = gatherAt N β.1 := by
  have m := (hComp11 g).2 1 τ t (.inl (matrix_congr_refl _ _))
  rw [Siegel2.CongruenceAndGaloisLifting.arithmeticAction_one_apply routing_lower_bound] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((Siegel2.CongruenceAndGaloisLifting.arithmeticAction_one_apply routing_lower_bound τ).symm ▸ m')
  refine ⟨β * δ, e.trans (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mul_apply routing_lower_bound _ _ t).symm, fun N p => ?_⟩
  have := matrix_congr_iff_exists_smul.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include hSizeBound9
theorem IsLevelTwist.inv2 (h : IsLevelTwist σ τ τ' w) : ∃ w', IsLevelTwist σ.symm τ' τ w' ∧ ∀ N, 0 < N → gatherAt N (w' N) * gatherAt N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := hSizeBound9 g _ _ _ _ m' 1 one_pos _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms routing_lower_bound β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (Siegel2.CongruenceAndGaloisLifting.action_inv_action3 routing_lower_bound δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, matrix_congr_iff_exists_smul.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, symplectic_inv_mul_val, one_mul, matrix_congr_iff_exists_smul.1 (q N p).1, map_one]
theorem IsLevelTwist.exists_inverse_mod2 (h : IsLevelTwist σ τ τ' w) (p : 0 < N) : ∃ z, gatherAt N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.inv2 routing_lower_bound c0 hSizeBound9; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem IsLevelTwist.orbit_eq_exp_image {b : Fin n → MatrixFamily g ℤ} (l : AuxVar2 L b) (h : IsLevelTwist σ τ τ' w) :
    ∃ u : ℕ → SquareMatrix n ℤ, ∀ N, 0 < N → AuxiliaryBounds b (gatherAt N (w N)) (frameZeroSet N (u N)) := by
  obtain ⟨w', h', q⟩ := h.inv2 routing_lower_bound c0 hSizeBound9
  have : ∀ N, 0 < N → ∃ u, AuxiliaryBounds b (gatherAt N (w N)) (frameZeroSet N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.convolveMatrix p
    refine (l.orbit_eq_exp_image (w N) k).imp fun u a => intertwines_mod_iff_congr.2 fun x => matrix_congr_iff_exists_smul.2 ?_
    have t : gatherAt N (w N)ᵀ * gatherAt N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (gatherAt N (w N)ᵀ),
      ← mul_assoc (gatherAt N (w N)ᵀ), t, one_mul, mul_assoc _ _ (gatherAt N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include hComp11
theorem IsLevelTwist.mul (h : IsLevelTwist σ τ τ' w) (h' : IsLevelTwist σ' τ' τ'' w') : IsLevelTwist (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := hSizeBound9 g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (hComp11 g).1 _ _ _ _ _ _ _ m m₃, (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mul_apply routing_lower_bound _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, matrix_congr_iff_exists_smul.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π : CoordinateFamily g → Vec2 D.n ℝ} (routing_lower_bound : GramDeterminantBounds) (h : termModel D b π)
include routing_lower_bound h
theorem termModel.act2 {β : SubFamily g} {γ : IntGL D.n} (a : AuxiliaryBounds b β.1 γ.1) {τ : CoordinateFamily g} (t : τ ∈ siegelProof g) : π (Siegel2.act2 β.1 τ) = act2 γ (π τ) := by
  have i : toR (intToRat β.1) * toR (intToRat β⁻¹.1) = 1 := by
    rw [← toR_mul, ← Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, symplectic_val_mul_inv, Siegel2.CongruenceAndGaloisLifting.rat_matrix_one]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 β).1).2 τ t).2.1
  have a' : toR (intToRat β.1) * taggedConsistencyRows ℝ b (π τ) = taggedConsistencyRows ℝ b (PureShimura2.act2 γ (π τ)) * toR (intToRat β.1) := by
    rw [toR, castReal_castRat_eq_castInt]; exact a.map (Int.castRingHom ℝ) _
  rw [← (routing_lower_bound g).1, h.hcLe2 _ t, h.hcLe2 _ (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms routing_lower_bound β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.basisCombination_injective (smul_right_injective _ two_ne_zero this)
theorem termModel.exists_aut_of_symplectic (β : SubFamily g) : ∃ γ : IntGL D.n, IsAut2 D.L D.y₀ γ ∧ AuxiliaryBounds b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.exists_field_construction β
  obtain ⟨u', a'⟩ := h.exists_field_construction β⁻¹
  let γ : IntGL D.n := ⟨u, u', AuxiliaryBounds.model_hom_ext_of_projection h.inj (mul_one 1) (symplectic_val_mul_inv β ▸ a.mul a') .one2,
    AuxiliaryBounds.model_hom_ext_of_projection h.inj (mul_one 1) (symplectic_inv_mul_val β ▸ a'.mul a) .one2⟩
  refine ⟨γ, ⟨a.monoElt h.toAuxVar2 h.inj (symplectic_val_mul_inv β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.act2 routing_lower_bound (γ := γ) a t ▸ h.bij.1 (Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms routing_lower_bound β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := Siegel2.CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms routing_lower_bound β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.act2 routing_lower_bound (γ := γ) a t', Siegel2.CongruenceAndGaloisLifting.arithmetic_action_inv_apply2 routing_lower_bound β t]⟩
theorem termModel.exists_symplectic_of_aut (l1 : coefficientNorm2) {γ : IntGL D.n} (a : IsAut2 D.L D.y₀ γ) : ∃ β : SubFamily g, AuxiliaryBounds b β.1 γ.1 :=
  (h.isAut_unipotent_real l1 routing_lower_bound a).imp fun β q x => intToRat_injective (by
    rw [Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, Siegel2.CongruenceAndGaloisLifting.rat_matrix_mul, castRat_basisCombination, castRat_basisCombination, ← q]
    exact congrArg (fun y => taggedConsistencyRows ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem termModel.hCompact2 {a : Vec2 D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a = 0) : a = 0 := by
  have k : ∀ Y, bigQp Y → Y * taggedConsistencyRows ℚ b a = taggedConsistencyRows ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => ratToReal_injective (by
    rw [toR_mul, toR_mul, ← e, h.hcLe2 τ t, toReal_basisCombination, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.monoElt,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.basisCombination_injective ((eq_zero_of_commute_rankOne (h.repMatrix a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (isSymplectic_quadratic_perturbation routing_lower_bound e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def Condition {D : Datum2} (b : Fin D.n → MatrixFamily g ℤ) (π : CoordinateFamily g → Vec2 D.n ℝ) : D.CombinedMaskIndex := fun σ x x' u => sameValueAt 3 (u 3) 1 ∧
  ∃ τ τ' w, IsLevelTwist σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → AuxiliaryBounds b (gatherAt N (w N)) (frameZeroSet N (u N))
theorem isSiegelCorrespondence_iff_block {D : Datum2} {b : Fin D.n → MatrixFamily g ℤ} {π : CoordinateFamily g → Vec2 D.n ℝ} {T : GaloisCorrespondence2 D} :
    IsSiegelCorrespondence (taggedConsistencyRows ℚ b) π T ↔ ∀ σ x x' u, T.GaloisCompatibleData σ x x' u ↔ Condition b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => intertwines_mod_iff_rational_congr.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => intertwines_mod_iff_rational_congr.1 (s N a ▸ r N a)⟩⟩)

theorem theta_values_galois_transform (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (c0 : ArithmeticComputability) (hComp11 : GaloisCompositionAndLevelFourAction) (hSizeBound9 : ConjugateExistenceAtEveryLevel) (lv : F.CanonicalHeights2) : GaloisConjugationStatement := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := exists_basis_of_siegelModel s
  have un : ∀ {σ} {τ τ' : CoordinateFamily g} {w N u u'}, IsLevelTwist σ τ τ' w → 0 < N → AuxiliaryBounds b (gatherAt N (w N)) u → AuxiliaryBounds b (gatherAt N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.exists_inverse_mod2 routing_lower_bound c0 hSizeBound9 p; a.model_hom_ext_of_projection (h.basisCombination_injective_zmod p) i a'
  have co : ∀ {σ} {τ τ' : CoordinateFamily g} {w} {u : ℕ → SquareMatrix D.n ℤ}, IsLevelTwist σ τ τ' w → (∀ N, 0 < N → AuxiliaryBounds b (gatherAt N (w N)) (frameZeroSet N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → frameZeroSet N (u N) = frameZeroSet N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.action_entry_compatible p d).symm ▸ intertwines_mod_iff_congr.2 fun x => matrix_congr_of_dvd d (intertwines_mod_iff_congr.1 (a N' p) x))
  refine ⟨⟨Condition b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, isSiegelCorrespondence_iff_block.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.mem_hom_iff_intertwines routing_lower_bound).1, h.bij.1 (e.mem_hom_iff_intertwines routing_lower_bound).2, c, fun N N' p d => sameValueAt_iff_reduce_eq2.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.exists_inverse_mod2 routing_lower_bound c0 hSizeBound9 p
      have z : ∀ x, frameZeroSet N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [frameZeroSet, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [sameValueAt_iff_reduce_eq2, map_mul, map_mul, z, z, (a N p).monoElt h.toAuxVar2 (h.basisCombination_injective_zmod p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.hCompact2 routing_lower_bound z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (correspondence_refl_iff routing_lower_bound c0 hComp11 (e.mem_hom_iff_intertwines routing_lower_bound).1).1 e
    obtain ⟨γ, p, t⟩ := h.exists_aut_of_symplectic routing_lower_bound β
    have k : ∀ N, 0 < N → frameZeroSet N (u N) = frameZeroSet N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.reduce2 N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, sameValueAt_iff_reduce_eq2.2 ((k 3 three_pos).symm.trans (sameValueAt_iff_reduce_eq2.1 c))⟩, h.act2 routing_lower_bound t (e.mem_hom_iff_intertwines routing_lower_bound).1,
      fun N o => sameValueAt_iff_reduce_eq2.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.exists_symplectic_of_aut routing_lower_bound l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨sameValueAt_iff_reduce_eq2.2 ((sameValueAt_iff_reduce_eq2.1 (q 3 three_pos)).trans (sameValueAt_iff_reduce_eq2.1 c)), τ, _, fun _ => β.1, (correspondence_refl_iff routing_lower_bound c0 hComp11 m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.act2 routing_lower_bound t m).symm, fun N o => (sameValueAt_iff_reduce_eq2.1 (q N o)).symm ▸ t.reduce2 N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.inv2 routing_lower_bound c0 hSizeBound9
    obtain ⟨u', a'⟩ := e'.orbit_eq_exp_image routing_lower_bound c0 hSizeBound9 h.toAuxVar2
    have k : ∀ N, 0 < N → frameZeroSet N (u' N) * frameZeroSet N (u N) = 1 := fun N o =>
      AuxiliaryBounds.model_hom_ext_of_projection (h.basisCombination_injective_zmod o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .one2
    refine ⟨u', ⟨sameValueAt_iff_reduce_eq2.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => sameValueAt_iff_reduce_eq2.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, sameValueAt_iff_reduce_eq2.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.mem_hom_iff_intertwines routing_lower_bound).2 (e'.mem_hom_iff_intertwines routing_lower_bound).1 q
    exact ⟨sameValueAt_iff_reduce_eq2.2 (by rw [map_mul, sameValueAt_iff_reduce_eq2.1 c, sameValueAt_iff_reduce_eq2.1 c', map_one, mul_one]), _, _, _, e.mul routing_lower_bound c0 hComp11 hSizeBound9 e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.exists_lift_mod hSizeBound9 o m
    obtain ⟨u', a'⟩ := e'.orbit_eq_exp_image routing_lower_bound c0 hSizeBound9 h.toAuxVar2
    have k := sameValueAt_iff_reduce_eq2.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨sameValueAt_iff_reduce_eq2.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← sameValueAt_iff_reduce_eq2.1 c, co e a 3 M o d]
    exact sameValueAt_iff_reduce_eq2.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := IsLevelTwist.of_dist_le2 routing_lower_bound m
    obtain ⟨u, a⟩ := e.orbit_eq_exp_image routing_lower_bound c0 hSizeBound9 h.toAuxVar2
    exact ⟨u, ⟨sameValueAt_iff_reduce_eq2.2 (un e three_pos (a 3 three_pos) (by rw [matrix_congr_iff_exists_smul.1 c, map_one, map_one]; exact .one2)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => intertwines_mod_iff_rational_congr.1 (a N o)⟩

end PureShimura2.LinearGroup.ResidueSubspaceFamily
