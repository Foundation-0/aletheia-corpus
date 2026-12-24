/- Reading edition
Relates rational intertwiners to level-three congruence elements, controls fixed vectors
and bounded box spans, and propagates height-dominated families with exponents polynomial
in the bound.
-/

import P.PureShimura.D.DescendedHeightWitnessEmbedding

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SameWeightHeightLe
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.GaloisTransferData Submodule
open scaleFactor5.SpanProjection (IsAdCompatible basePoint_mem restrictedStabilizer hxBound3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions approxClosure)
open N.A (cartanInnerProduct IsZeroWeightSupported cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm mk_eq_of_eventuallyEq)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration
section
variable {n W : ℕ} {D H : Datum2} {l : SquareMatrix D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : Vec2 D.n ℝ} {q : ℚ}
  {y : Vec2 H.n ℝ} {γ : IntGL D.n} {γ' : IntGL H.n}
abbrev height_mul2 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) : Matrix (Fin a) (Fin b) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem intCast_mul4 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (B : Matrix (Fin b) (Fin c) ℤ) : height_mul2 (A * B) = height_mul2 A * height_mul2 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
theorem intCast_injective3 {a b : ℕ} : Function.Injective (height_mul2 : Matrix (Fin a) (Fin b) ℤ → _) := map_injective Int.cast_injective
theorem exists_int_matrix_of_integral {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : hasBoundedDenominator 1 A) : ∃ B, height_mul2 B = A := let ⟨q, _, l, k⟩ := h
  ⟨of fun i j => (A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 ((by omega : q = 1) ▸ k i j))⟩
theorem congr_iff_limMatrix_eq {n M : ℕ} {A : SquareMatrix n ℤ} : sameValueAt M A 1 ↔ ∃ B, height_mul2 A = 1 + (M : ℚ) • height_mul2 B := ⟨fun h => by
    choose B e using h
    exact ⟨of B, Matrix.ext fun i j => by simp [sub_eq_iff_eq_add'.1 (e i j), one_apply]⟩,
  fun ⟨B, e⟩ i j => ⟨B i j, Int.cast_injective (α := ℚ) (by simpa [one_apply, sub_eq_iff_eq_add'] using congrFun₂ e i j)⟩⟩
theorem exists_congruence_elem_of_eq {g g' s : SquareMatrix D.n ℚ} {M : ℕ} (i : D.Hom D g) (e : g * g' = 1) (d' : hasBoundedDenominator 1 g') (d : hasBoundedDenominator 1 s) (k : g = 1 + (M : ℚ) • s) :
    ∃ γ ∈ D.level2 M, queryKey γ = g := by
  obtain ⟨⟨B, rfl⟩, S, rfl⟩ := exists_int_matrix_of_integral d', exists_int_matrix_of_integral d
  obtain ⟨A, rfl⟩ : ∃ A, height_mul2 A = g := ⟨1 + of fun i j => M * S i j, k ▸ Matrix.ext fun i j => by simp [one_apply]⟩
  have j : D.EquivariantBasisChanges D (height_mul2 A) := ⟨scaleParameter.2 (.of_mul_eq_one _ e), rfl, i⟩
  replace e : A * B = 1 := intCast_injective3 ((intCast_mul4 _ _).trans (e.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have z : ∀ x, height_mul2 (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := fun x => Matrix.ext fun i j => by simp [ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨⟨A, B, e, mul_eq_one_comm.1 e⟩, ((canonical_heights_holds3 D M).1 _).2 ⟨⟨fun x => intCast_injective3 ?_, ?_⟩, congr_iff_limMatrix_eq.2 ⟨S, k⟩⟩, rfl⟩
  · rw [intCast_mul4, intCast_mul4, z, z, i.1]; exact congrArg (ad D.L ℚ · * _) (funext fun i => by simp [matrixCentralizer, mulVec, dotProduct])
  exact (congrArg (·.mulVec '' D.X) (Top.KernelBound.realCast_intToRat A)).symm.trans ((Set.image_subset_iff.2 i.2).antisymm (basis_change_bijective_surjective j).2)
theorem mem_congruence_eq_one_add {M : ℕ} (m : γ ∈ D.level2 M) : D.EquivariantBasisChanges D (queryKey γ) ∧ ∃ B, queryKey γ = 1 + (M : ℚ) • height_mul2 B :=
  let a := ((canonical_heights_holds3 D M).1 γ).1 m; ⟨(canonical_heights_holds3 D M).2 γ a.1, congr_iff_limMatrix_eq.1 a.2⟩
theorem mul_inv_cast (γ : IntGL n) : queryKey γ * queryKey γ⁻¹ = 1 ∧ queryKey γ⁻¹ * queryKey γ = 1 := cast_integral_matrix_inv_products γ
theorem inv_intertwine {A : Matrix (Fin D.n) (Fin H.n) ℚ} (e : queryKey γ * A = A * queryKey γ') : queryKey γ⁻¹ * A = A * queryKey γ'⁻¹ := by
  rw [← Matrix.mul_one (_ * A), ← (mul_inv_cast γ').1, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, ← e, ← Matrix.mul_assoc, (mul_inv_cast γ).2,
    Matrix.one_mul]
theorem mul_intertwine2 {A : Matrix (Fin D.n) (Fin H.n) ℚ} {δ δ'} (e : queryKey γ * A = A * queryKey γ') (f : queryKey δ * A = A * queryKey δ') :
    queryKey (γ * δ) * A = A * queryKey (γ' * δ') := by
  rw [show queryKey (γ * δ) = queryKey γ * queryKey δ from cast_integral_matrix_mul _ _, show queryKey (γ' * δ') = queryKey γ' * queryKey δ' from cast_integral_matrix_mul _ _, Matrix.mul_assoc, f,
    ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem cast_mulVec_intertwine {a b : ℕ} {A : SquareMatrix a ℚ} {B : SquareMatrix b ℚ} {C : Matrix (Fin a) (Fin b) ℚ} (e : A * C = C * B) (u) :
    realMatrix A *ᵥ realMatrix C *ᵥ u = realMatrix C *ᵥ realMatrix B *ᵥ u := by rw [mulVec_mulVec, mulVec_mulVec, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul, e]
theorem arithmetic_action_of_mem (γ : IntGL n) (u) : act2 γ u = realMatrix (queryKey γ) *ᵥ u := congrArg (· *ᵥ u) (cast_intMatrix γ).symm
variable (D l) in
def transport2 : Submodule ℝ (Vec2 D.n ℝ) where
  carrier := {z | realMatrix l *ᵥ z = z ∧ ∀ a, realMatrix l *ᵥ a = a → ⁅a, z⁆ = 0}
  add_mem' u v := ⟨by rw [mulVec_add, u.1, v.1], fun a e => by rw [lie_add, u.2 a e, v.2 a e, add_zero]⟩
  zero_mem' := ⟨mulVec_zero _, fun a _ => lie_zero a⟩
  smul_mem' _ _ u := ⟨by rw [mulVec_smul, u.1], fun a e => by rw [lie_smul, u.2 a e, smul_zero]⟩
theorem finite_order_congruent_four_eq_id (m : γ ∈ D.level2 3) (e : queryKey γ * l = l * queryKey γ) {x} (h : x ∈ IsTrivialOn D (realSquareMatrix l)) {z} (a : z ∈ integralLattice3 D.n) (b : z ∈ transport2 D l) :
    realMatrix (queryKey γ) *ᵥ z = z := by
  obtain ⟨i, B, k⟩ := mem_congruence_eq_one_add m
  have r := (rational_aut_has_family_property i).1
  have C := height_bound_of_offdiag h.1
  have g : ∀ z ∈ transport2 D l, realMatrix (queryKey γ) *ᵥ z ∈ transport2 D l := fun z b => ⟨by rw [← cast_mulVec_intertwine e, b.1], fun a f => by
    rw [← one_mulVec a, ← realMatrix_one, ← (mul_inv_cast γ).1, ratMatrixToReal_mul, ← mulVec_mulVec]
    exact (lie_bracket_preserved r _ _).symm.trans (by rw [b.2 _ (by rw [← cast_mulVec_intertwine (inv_intertwine e), f]), mulVec_zero])⟩
  have q : ∀ u, ∀ z ∈ transport2 D l, 𝐐[D, x] (realMatrix (queryKey γ) *ᵥ u) (realMatrix (queryKey γ) *ᵥ z) = 𝐐[D, x] u z := fun u z b => by
    rw [localForm_eq_neg_killing_of_commute ((g z b).2 x h.2), localForm_eq_neg_killing_of_commute (b.2 x h.2)]; exact congrArg _ (killing_pairing_aut_invariant r u z)
  induction o : ⌊𝐐[D, x] z z⌋₊ using Nat.strong_induction_on generalizing z with | _ o ih =>
  obtain ⟨w, hWidthBound, periodVector3⟩ : ∃ w ∈ integralLattice3 D.n, realMatrix (queryKey γ) *ᵥ z - z = (3 : ℝ) • w := ⟨_, int_matrix_mulVec_mem_lattice B a, by
    rw [k, cast_add7, realMatrix_one, cast_smul6, Top.KernelBound.realCast_intToRat, add_mulVec, one_mulVec, add_sub_cancel_left, smul_mulVec]; simp⟩
  have hWMem : w ∈ transport2 D l := (smul_mem_iff _ three_ne_zero).1 (periodVector3 ▸ sub_mem (g z b) b)
  by_contra d
  have p := C.cartanForm_pos (x := z) fun o => d (by rw [o, mulVec_zero])
  have s := C.norm_sub_le3 (realMatrix (queryKey γ) *ᵥ z) z
  obtain ⟨j, t⟩ := killing_pairing_int_on_lattice a a
  rw [periodVector3, cartanForm_smul, q z z b] at s
  have := q z w hWMem
  rw [ih _ (o ▸ (Nat.floor_lt (C.nonneg8 w)).2 (by
    rw [natCast_floor_eq_intCast_floor p.le, localForm_eq_neg_killing_of_commute (b.2 x h.2), t, ← Int.cast_neg, Int.floor_intCast, Int.cast_neg, ← t,
      ← localForm_eq_neg_killing_of_commute (b.2 x h.2)]; linarith)) hWidthBound hWMem rfl, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, periodVector3] at this
  exact d (sub_eq_zero.1 (by rw [periodVector3, C.eq_zero_of_self_eq_zero (x := w) (by simpa using this), smul_zero]))
def scaledOrbitSet (D : Datum2) (l : SquareMatrix D.n ℚ) (W : ℕ) : Set (Vec2 D.n ℝ) := {z | z ∈ integralLattice3 D.n ∧ z ∈ transport2 D l ∧ -killingBilin D z z ≤ W}
theorem span_bounded_mono {W' : ℕ} (w : W ≤ W') : span ℝ (scaledOrbitSet D l W) ≤ span ℝ (scaledOrbitSet D l W') :=
  span_mono fun _ a => ⟨a.1, a.2.1, a.2.2.trans (Nat.cast_le.2 w)⟩
variable (n W D H l φ ψ c q) in
structure BoundedEmbeddingData : Prop where
  L : EmbeddingData D H l φ ψ c q
  o : withinBounds n W D
  o' : withinBounds n W H
  d1 : hasBoundedDenominator 1 φ
  sat : ∀ B : SquareMatrix H.n ℚ, hasBoundedDenominator 1 (φ * B) → hasBoundedDenominator 1 B
  dp : hasBoundedDenominator W ψ
  dl : hasBoundedDenominator W l
  hWidthBound : q ≤ W
  periodVector3 : 1 ≤ W * q
  z : c ∈ span ℝ (scaledOrbitSet D l W)
namespace BoundedEmbeddingData
variable (I : BoundedEmbeddingData n W D H l φ ψ c q)
include I
theorem mono {W' : ℕ} (w : W ≤ W') : BoundedEmbeddingData n W' D H l φ ψ c q := ⟨I.L, I.o.mono w, I.o'.mono w, I.d1, I.sat, denomBound_mono I.dp w, denomBound_mono I.dl w,
  I.hWidthBound.trans (Nat.cast_le.2 w), I.periodVector3.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w) I.L.q0.le), span_bounded_mono w I.z⟩
theorem galois_level_statement_of_inputs (m : γ ∈ D.level2 3) (e : queryKey γ * l = l * queryKey γ) : realMatrix (queryKey γ) *ᵥ c = c :=
  (span_le (p := LinearMap.eqLocus (realMatrix (queryKey γ)).mulVecLin .id)).2 (fun _ a => finite_order_congruent_four_eq_id m e (I.L.mem_hom_iff_intertwines basePoint_mem) a.1 a.2.1) I.z
theorem upper_companion (m : γ ∈ D.level2 3) (e : queryKey γ * l = l * queryKey γ) : ∃ γ' ∈ H.level2 3, queryKey γ * φ = φ * queryKey γ' := by
  have Y := I.L
  have j := growthRate.1 Y.S.hom.2.1
  have fx : ∀ γ ∈ D.level2 3, queryKey γ * l = l * queryKey γ → ∀ x ∈ IsTrivialOn D (realSquareMatrix l), realMatrix (queryKey γ) *ᵥ x ∈ IsTrivialOn D (realSquareMatrix l) := fun γ m e x a =>
    ⟨(mem_congruence_eq_one_add m).1.2.2.2 x a.1, (cast_mulVec_intertwine e x).symm.trans (congrArg _ a.2)⟩
  have k : ∀ γ ∈ D.level2 3, queryKey γ * l = l * queryKey γ → queryKey γ * φ = φ * (ψ * queryKey γ * φ) := fun γ m e => hqMem3 fun u => by
    obtain ⟨b, f⟩ := Y.all (A := queryKey γ) (fun x a x' a' => Y.selectCoordinateBlock (fx γ m e x a) (fx γ m e x' a')) u
    simp only [← mulVec_mulVec, ← f, mulVecLin_apply]
    rw [mulVec_mulVec b ψ, Y.paired_row_product_of_base_input, one_mulVec]
  have hGamma := k γ m e
  have k2 := k _ (inv_mem m) (inv_intertwine e)
  obtain ⟨i, B, b⟩ := mem_congruence_eq_one_add m
  have s : ψ * queryKey γ * φ = 1 + ((3 : ℕ) : ℚ) • (ψ * height_mul2 B * φ) := by
    rw [b, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Y.paired_row_product_of_base_input, Matrix.mul_smul, Matrix.smul_mul]
  refine (exists_congruence_elem_of_eq (g := ψ * queryKey γ * φ) ⟨fun x => evaluation_eq_and_mem_of_height_bounds j ?_, fun y a => ?_⟩ (evaluation_eq_and_mem_of_height_bounds j (by
    rw [← Matrix.mul_assoc, ← hGamma, Matrix.mul_assoc, ← k2, ← Matrix.mul_assoc, (mul_inv_cast γ).1, Matrix.one_mul, Matrix.mul_one]))
    (I.sat _ (k2 ▸ denomBound_mul (denomBound_intCast _) I.d1)) (I.sat _ ?_) s).imp fun _ => And.imp_right fun a => hGamma.trans (congrArg _ a.symm)
  · rw [← Matrix.mul_assoc, ← hGamma, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, i.2.2.1, Matrix.mul_assoc, hGamma,
      ← Matrix.mul_assoc φ (ad _ _ _), (Y.S.hom.2.2 _).1, mulVec_mulVec, mulVec_mulVec, ← hGamma, Matrix.mul_assoc _ φ, ← hGamma]
  · obtain ⟨y', p, f⟩ := Y.exists_preimage_of_fixed (fx γ m e _ (Y.mem_hom_iff_intertwines a)).1 (fx γ m e _ (Y.mem_hom_iff_intertwines a)).2
    rw [mulVec_add, I.galois_level_statement_of_inputs m e, add_left_inj, cast_mulVec_intertwine hGamma] at f
    exact ((Y.trace_duality_and_real_span _).symm.trans ((congrArg _ f).trans (Y.trace_duality_and_real_span _)) ▸ p :)
  rw [s, b, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_right_inj, Matrix.smul_mul, Matrix.mul_smul] at hGamma
  exact smul_right_injective _ (by norm_num) hGamma ▸ denomBound_mul (denomBound_intCast B) I.d1
theorem exists_box_span_pushforward (m : y ∈ H.X) {k : ℕ} {S} (s : S ⊆ BoxRow H y (W ^ k)) (h : y ∈ span ℝ S) : ∃ S' ⊆ BoxRow D (realMatrix φ *ᵥ y + c) (W ^ (k + 1) : ℕ),
    realMatrix φ *ᵥ y + c ∈ span ℝ S' ∧ ((∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ = 0) → ∀ a ∈ S', ∀ b ∈ S', ⁅a, b⁆ = 0) := by
  rw [Nat.cast_pow]
  refine ⟨(realMatrix φ).mulVecLin '' S ∪ scaledOrbitSet D l W, Set.union_subset (Set.image_subset_iff.2 fun u a => pow_succ' (W : ℝ) k ▸ I.L.up I.d1 I.hWidthBound (s a) m)
    fun z a => ⟨a.1, (localForm_eq_neg_killing_of_commute (a.2.1.2 _ (I.L.mem_hom_iff_intertwines m).2)).trans_le (a.2.2.trans ((le_pow_succ I.o.eq_zero_of_zsmul_eq_zero k).trans_eq (pow_one _)))⟩,
    add_mem (span_mono Set.subset_union_left (apply_mem_span_image_of_mem_span _ h)) (span_mono Set.subset_union_right I.z), fun k => ?_⟩
  rintro _ (⟨a, p, rfl⟩ | p) _ (⟨b, r, rfl⟩ | r)
  exacts [(I.L.real_ad_intertwine a b).symm.trans (by rw [k a p b r, mulVec_zero]), r.2.1.2 _ (I.L.conditional_main a), lie_eq_zero_comm (p.2.1.2 _ (I.L.conditional_main b)), r.2.1.2 _ p.2.1.1]
end BoundedEmbeddingData
theorem height_bound_of_coordinate_selection (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q, BoundedEmbeddingData n W D H l φ ψ c q → ∀ y ∈ H.X,
    (SubFamily H W y → SubFamily D (W ^ k) (realMatrix φ *ᵥ y + c)) ∧ (SubFamily D W (realMatrix φ *ᵥ y + c) → SubFamily H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := exists_fixed_commuting_spanning_set w z n
  obtain ⟨c2, b⟩ := subfamily_of_commuting_span w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := a H W y (queryKey 1) I.o' s (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans I.o.2.2.2))
      ((arithmetic_action_of_mem 1 y).symm.trans ((congrArg (· *ᵥ y) cast_integral_matrix_one).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, hSPrimeProp⟩ := I.exists_box_span_pushforward (k := c1 + 2) m (s1.trans (boxRow_mono (pow_le_pow_of_le6 I.o.eq_zero_of_zsmul_eq_zero (by omega)))) mulVec_eq_zero_of_det_ne_zero
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.mem_hom_iff_intertwines m).1 t1 (hSPrimeProp fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, mulVec_eq_zero_of_det_ne_zero⟩ := a D W _ l I.o s I.L.i I.dl (I.L.mem_hom_iff_intertwines m).2
  obtain ⟨k, hkCond, e⟩ := I.L.down2 I.dp I.periodVector3 m
  refine b H _ y ((k • (realMatrix ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ hkCond).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • realMatrix ψ *ᵥ u, k • realMatrix ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.hWeight4 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.trace_duality_and_real_span, I.L.mulVec_offset_eq_zero, add_zero] using
    apply_mem_span_image_of_mem_span (k • (realMatrix ψ).mulVecLin) mulVec_eq_zero_of_det_ne_zero
end
variable {D H : Datum2} {n W : ℕ} {T r : ℝ}
theorem quadratic_dist_le_of_approx (l : D.n ≤ n) (t : 2 ≤ T) {p a b} (m : a ∈ D.X) (m' : b ∈ D.X) (u : approxClosure D r p a) (v : approxClosure D r p b) (z : r ^ 2 ≤ 1) :
    𝐐[D, b] (a - b) (a - b) ≤ T ^ (n * 3 + 7) * r ^ 2 := by
  have k := succ_le_pow2 l t
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have f : ∀ a ∈ D.X, approxClosure D r p a → ∀ v, 𝐐[D, p] v v ≤ 5 * T ^ n * 𝐐[D, a] v v := fun a m u v => (composeLeft (height_bound_of_offdiag m) p v).trans
    (mul_le_mul_of_nonneg_right (by
      have := (height_bound_of_offdiag m).norm_add_le6 (p - a) a
      rw [sub_add_cancel, mk_eq_of_eventuallyEq a (p - a)] at this
      linarith [u.2, hodge_self_le_dim (mem_periods_of_mem_domain m)]) ((height_bound_of_offdiag m).nonneg8 v))
  have g1 := (f b m' v b).trans (mul_le_mul_of_nonneg_left ((hodge_self_le_dim (mem_periods_of_mem_domain m')).trans (natCast_le_pow2 l t)) (by positivity))
  have g2 := (f a m u (p - a)).trans (mul_le_mul_of_nonneg_left ((mk_eq_of_eventuallyEq _ _ _).trans_le u.2) (by positivity))
  have hComp10 := (composeLeft (height_bound_of_offdiag u.1) b (p - a)).trans (mul_le_mul (by nlinarith : _ ≤ 11 * (T ^ n * T ^ n)) g2 ((height_bound_of_offdiag u.1).nonneg8 _) (by positivity))
  have hComp11 := (height_bound_of_offdiag m').norm_sub_le3 (p - b) (p - a)
  have hRSqLeScaled := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) (by linarith : 1 ≤ T ^ n)) (sq_nonneg r)
  have hTwoPowMulLe := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two t 7) (by positivity : 0 ≤ (T ^ n) ^ 3 * r ^ 2)
  rw [sub_sub_sub_cancel_left, mk_eq_of_eventuallyEq b (p - b)] at hComp11
  rw [pow_add, pow_mul]
  linarith [v.2, sq_nonneg r]
theorem pow_add_le_pow (t : 2 ≤ W) {a b c i : ℕ} (p : a ≤ W ^ (i + 1)) (q : b ≤ W ^ (i + 1)) (u : c ≤ W ^ (i + 1)) (k : ℕ) :
    (a + b + c + 2) ^ k ≤ W ^ ((i + 3) * k) := by
  have : 2 ≤ W ^ (i + 1) := t.trans (Nat.le_self_pow i.succ_ne_zero W)
  have := Nat.mul_le_mul_left (W ^ (i + 1)) (Nat.mul_le_mul t t)
  exact pow_mul W _ k ▸ Nat.pow_le_pow_left (by rw [pow_succ, pow_succ, mul_assoc]; omega) k
theorem pow_le_pow_bound (t : 2 ≤ W) {a b : ℕ} (p : a ≤ W) (q : b ≤ W) (k : ℕ) : (a + b + 2) ^ k ≤ W ^ (3 * k) :=
  pow_add_le_pow (i := 0) (c := 0) t (p.trans_eq (pow_one W).symm) (q.trans_eq (pow_one W).symm) (Nat.zero_le _) k
theorem exists_reduced_point2 (h : nearbyBoundedFixedPoint) (n : ℕ) : ∃ k, ∀ W D l y, withinBounds n W D → D.EquivariantBasisChanges D l → hasBoundedDenominator W l → y ∈ IsTrivialOn D (realSquareMatrix l) →
    ∃ x ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D (W ^ (k + 1)) x := let ⟨c, h⟩ := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, spreadGain_mono a.2.1
    ((pow_le_pow_bound o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem exists_spread_gain_point (h : nearbyBoundedFixedPoint) (n : ℕ) : ∃ k, ∀ W D, withinBounds n W D → ∃ x, IsReduced2 D (W ^ (k + 1)) x := (exists_reduced_point2 h n).imp fun _ h W D o =>
  (h W D (queryKey 1) _ o (mem_congruence_eq_one_add (M := 3) (one_mem _)).1 (denomBound_mono (denomBound_intCast _) (one_le_two.trans o.2.2.2))
    ⟨basePoint_mem, by rw [cast_intMatrix, cast_integral_matrix_one, one_mulVec]⟩).imp fun _ a => a.2
theorem stepIndex (w : boundedBasisAndDisplacement) (h : nearbyBoundedFixedPoint) (z : SmallPointGapAndCounting) (n : ℕ) : ∃ k, ∀ W D H l φ ψ c q Γ, BoundedEmbeddingData n W D H l φ ψ c q → GradingRep D Γ W →
    ∃ Γ', GradingRep H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ := by
  obtain ⟨c0, s⟩ := hbStep w n
  obtain ⟨c1, h⟩ := exists_spread_gain_point h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨auxBound, w⟩ := w n
  obtain ⟨b, hScaledNLeSucc, hTripleSumLeB⟩ : ∃ b, (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * auxBound + (1 + (n * 3 + 7)) ≤ b := ⟨_, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, hy⟩ := h W H I.o'
  have hWidthBound := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono hWidthBound
  replace v : GradingRep D Γ _ := ⟨v.1, v.2.1, v.2.2.trans hWidthBound⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v hy
  have t := I.o.eq_zero_of_zsmul_eq_zero
  replace hWidthBound := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (IntGL H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, queryKey γ * φ = φ * queryKey γ' ∧ queryKey γ * l = l * queryKey γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', mul_intertwine2 e e', mul_intertwine2 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [queryKey], by simp [queryKey]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, inv_intertwine e, inv_intertwine f⟩ }
  have t1 : ∀ δ : H.level2 3, IsReduced2 H W (realMatrix (queryKey δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! spreadGain_transport (N := 1) (mem_congruence_eq_one_add (inv_mem δ.2)).1 (inv_eq_right_inv (mul_inv_cast δ.1).2 ▸ denomBound_intCast _) hy
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 hComp10 _ hComp11 using fun δ : H.level2 3 => s2 l _ I.L.i (denomBound_mono I.dl hWidthBound) (I.L.mem_hom_iff_intertwines (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, hSubspace, -⟩ := I.exists_box_span_pushforward (t1 δ).1 subset_rfl (span_boxRow_of_reduction B trivial)
    exact squareThickening I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).eq_zero_of_zsmul_eq_zero (I.L.mem_hom_iff_intertwines (t1 δ).1).1 (span_mono u1 hSubspace) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (pow_le_pow_of_le6 t hScaledNLeSucc)))
  have j : Function.Injective fun a : H.level2 3 ⧸ Γ'.subgroupOf (H.level2 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : queryKey ((γ δ')⁻¹ * γ δ) = queryKey (γ δ')⁻¹ * queryKey (γ δ) := cast_integral_matrix_mul _ _
    have e1 : queryKey ((γ δ')⁻¹ * γ δ) * l = l * queryKey ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← hComp10, e, ← mul_one (p δ').1, ← (mul_inv_cast (γ δ')).1, ← mul_assoc (p δ').1, hComp10, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (mul_inv_cast _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.upper_companion (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have hOneLtWPow : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have k2 := quadratic_dist_le_of_approx I.o.1 t ((congruence_has_family_property (v.1 (g1 δ))).2 _ (I.L.mem_hom_iff_intertwines (t1 δ).1).1) ((congruence_has_family_property (v.1 (g1 δ'))).2 _ (I.L.mem_hom_iff_intertwines (t1 δ').1).1)
      (e ▸ hComp11 δ) (hComp11 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 hOneLtWPow.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), cast_integral_matrix_mul, ← mulVec_mulVec, ← mulVec_sub, hodge_form_aut_invariant (congruence_has_family_property (v.1 (g1 δ'))).1, ← cast_intMatrix,
      show realSquareMatrix _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (cast_mulVec_intertwine e2 _) (I.galois_level_statement_of_inputs (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.form_pullback_eq, I.L.trace_duality_and_real_span, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at k2
    rw [domainSeparation, domainPairMatrix_eq_quadForm, arithmetic_action_of_mem, mulVec_mulVec, ← ratMatrixToReal_mul, show queryKey _ * queryKey δ'.1⁻¹ = queryKey γ' * queryKey δ.1⁻¹ from (cast_integral_matrix_mul _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (cast_integral_matrix_mul _ _)), ratMatrixToReal_mul, ← mulVec_mulVec] at k
    have z0 := (height_bound_of_offdiag (t1 δ').1).nonneg8 (realMatrix (queryKey γ') *ᵥ realMatrix (queryKey δ.1⁻¹) *ᵥ y - realMatrix (queryKey δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k k2 z0
    have hAMulWPowSqLe : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.periodVector3 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left k2 (by positivity)))
    have := (mul_le_pow_add5 t (by exact_mod_cast pow_le_pow_bound I.o.2.2.2 le_rfl le_rfl auxBound : (W + W + 2 : ℝ) ^ auxBound ≤ _) hAMulWPowSqLe (by positivity)).trans
      (pow_le_pow_of_le6 (j := b + 1) t (hTripleSumLeB.trans b.le_succ))
    have hMulWPowSqLe := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at hMulWPowSqLe
    exact (hMulWPowSqLe.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.upper_companion (v.1 a) f
    Units.ext (intCast_injective3 (evaluation_eq_and_mem_of_height_bounds (growthRate.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (pow_add_le_pow I.o.2.2.2 hWidthBound hWidthBound le_rfl c2)))⟩, fun _ => .rfl⟩

end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
