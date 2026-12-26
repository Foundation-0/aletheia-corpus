/- Reading edition
Defines l-adic limits of integer matrix sequences along powers of l, proves existence,
stability and multiplicativity, and shows the resulting complex span of logarithm vectors
is a Lie subalgebra independent of field enlargement.
-/

import P.PureShimura.L.LadicLieAlgebraTorsionBoundStatements
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.P.ProfiniteLimitsOfIntegerSequences

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.A
open Matrix Finset Filter Topology PureShimura2.hasTranslationInvariantSize PureShimura2.L
open E (ComplexSubfield)
open Transfer4 (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → SquareMatrix n ℤ} {g g' X : SquareMatrix n ℚ_[l]}
abbrev intToPadic (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev ratCastVec (R : Type) [Field R] [CharZero R] (a : Vec2 n ℚ) : Vec2 n R := fun i => a i
theorem norm_le_of_pow_dvd {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem hrZeroCond : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem hIgnore (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem tendsto_of_congruent {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => norm_le_of_pow_dvd (h k)) hrZeroCond)
def base3 (u : ℕ → SquareMatrix n ℤ) (g : SquareMatrix n ℚ_[l]) : Prop := Tendsto (fun k => intToPadic l (u (l ^ k))) atTop (𝓝 g)
theorem base3.of_congruent (t : base3 u g) (h : ∀ N, 0 < N → sameValueAt N (u N) (u' N)) : base3 u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_of_congruent (fun k => h _ (hIgnore k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem base3.mul (t : base3 u g) (t' : base3 u' g') : base3 (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem base3.modularAction (t : base3 u g) {a : Vec2 n ℤ} {b : ℕ → Vec2 n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => ratCastVec ℚ_[l] (matrixCentralizer (b k))) atTop (𝓝 (g *ᵥ ratCastVec _ (matrixCentralizer a))) := tendsto_pi_nhds.2 fun i =>
  (tendsto_of_congruent (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, matrixCentralizer, ratCastVec])).congr fun _ => (Rat.cast_intCast _).symm
theorem base3.int (t : base3 u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem adicLimit_of_taggedLimit (h : HasTaggedMatrixLimit u g) : base3 u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) hrZeroCond)
theorem base3.tendsto_of_eqv (t : base3 u g) {ψ : ℕ → SquareMatrix n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (Transfer4.queryKey (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := norm_le_of_pow_dvd (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [Transfer4.queryKey, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) hrZeroCond).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → sameValueAt N (u N) (u N'))
include c
theorem action_entry_compatible {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using norm_le_of_pow_dvd (c _ _ (hIgnore k') (pow_dvd_pow l a) i j)
theorem base3.ultralimitFiltration (t : base3 u g) : HasTaggedMatrixLimit u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => action_entry_compatible c a i j⟩)
theorem exists_adicLimit : ∃ g : SquareMatrix n ℚ_[l], base3 u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (action_entry_compatible c a i j)) hrZeroCond)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem norm_mul_entry_le {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have hrZeroCond := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hrZeroCond ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) hrZeroCond))
theorem conj5 {a a' : SquareMatrix n ℚ_[l]} (h : IsMatrixLogarithm g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    IsMatrixLogarithm (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (norm_mul_entry_le (norm_mul_entry_le i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def IsLieLimit {F : Type} [NormedField F] (l : ℕ) (g X : SquareMatrix n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem IsLieLimit.map {F : Type} [NormedField F] (h : IsLieLimit l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : IsLieLimit l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem IsLieLimit.int {g' X' : SquareMatrix m ℚ_[l]} (h : IsLieLimit l g X) (h' : IsLieLimit l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (Vec2 n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : Vec2 n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem IsLieLimit.mulVec_eq_zero_of_fixed (h : IsLieLimit l g X) {a : Vec2 n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show IsLieLimit l (1 : SquareMatrix n ℚ_[l]) 0 by simp [IsLieLimit]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def toFamily2 (l : ℕ) [Fact l.Prime] (U : RationalSubspace n) : Submodule ℚ_[l] (Vec2 n ℚ_[l]) := .span _ (ratCastVec _ '' U)
theorem le_of_forall {U : RationalSubspace n} {W : Submodule ℚ_[l] (Vec2 n ℚ_[l])} (h : ∀ a, matrixCentralizer a ∈ U → ratCastVec _ (matrixCentralizer a) ∈ W) : toFamily2 l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := LinearGroup.exists_common_denominator_vec a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show ratCastVec ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • ratCastVec _ a from funext fun i => by simp [ratCastVec],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem base3.isActiveSlot (t : base3 u g) {U : RationalSubspace n} (h : IsModularlyIntertwined u U U) : ∀ a ∈ toFamily2 l U, g *ᵥ a ∈ toFamily2 l U :=
  le_of_forall (W := (toFamily2 l U).comap g.mulVecLin) fun a m => by
    choose b b1 b2 using fun k => h _ (hIgnore (l := l) k) a m
    exact (toFamily2 l U).closed_of_finiteDimensional.mem_of_tendsto (t.modularAction b2) (.of_forall fun k => Submodule.subset_span ⟨_, b1 k, rfl⟩)
theorem comp_mem_complexSpan (j : ℚ_[l] →+* ℂ) {U : RationalSubspace n} {a : Vec2 n ℚ_[l]} (h : a ∈ toFamily2 l U) : j ∘ a ∈ degreeBlock U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : Vec2 n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem map_ad {R S : Type} [CommRing R] [CommRing S] {L : LieLattice2 n} (φ : R →+* S) (x : Vec2 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem map_comp_mulVec3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : Vec2 n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem comp_ratCastVec (j : ℚ_[l] →+* ℂ) (a : Vec2 n ℚ) : j ∘ ratCastVec _ a = ratCastVec ℂ a := funext fun _ => map_ratCast j _

variable {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) {σ σ' : IsIntegralAutomorph} {g g' X : SquareMatrix D.n ℚ_[l]} {x x' : Vec2 D.n ℚ_[l]} {k k' : ComplexSubfield}
def HasTaggedLimit (σ : IsIntegralAutomorph) (g : SquareMatrix D.n ℚ_[l]) : Prop := ∃ u, C.GaloisCompatibleData σ y y u ∧ base3 u g
def BoundedRepresentation (σ : IsIntegralAutomorph) (g : SquareMatrix D.n ℚ_[l]) (x : Vec2 D.n ℚ_[l]) : Prop := HasTaggedLimit C y σ g ∧ IsMatrixLogarithm g (ad D.L _ x)
variable {C y}
theorem le_iff2 {P : Place2 l} {W : Condition D.n ℂ} : projective_height_properties C k y P ≤ W ↔ ∀ σ g x, Invariant2 k σ → BoundedRepresentation C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.ultralimitFiltration (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, adicLimit_of_taggedLimit t⟩, e⟩⟩
theorem HasTaggedLimit.mul : HasTaggedLimit C y σ g → HasTaggedLimit C y σ' g' → HasTaggedLimit C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem HasTaggedLimit.pow (h : HasTaggedLimit C y σ g) (m : ℕ) : HasTaggedLimit C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem HasTaggedLimit.inv2 : HasTaggedLimit C y σ g → ∃ g', HasTaggedLimit C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := exists_adicLimit (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).of_congruent (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem HasTaggedLimit.smooth_hypersurfaces_result : HasTaggedLimit C y σ g → harm D.L g := fun ⟨u, m, t⟩ x => by
  refine le_of_forall (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ adLinear D.L _)
    (LinearMap.mulRight _ g ∘ₗ adLinear D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (mem_span_iff_functionals.2 fun _ => trivial)
  have e : ∀ a, intToPadic l (ad D.L ℤ a) = ad D.L _ (ratCastVec ℚ_[l] (matrixCentralizer a)) := fun a =>
    (map_ad _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).of_congruent fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (base3.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((adLinear D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.modularAction fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem HasTaggedLimit.perm_apply_eq_of_fixes_torsion (t1 : StabilizerFixesCentralizerModLevel) : HasTaggedLimit C y σ g → ∀ a ∈ D.lieCenter (D.partner y), g *ᵥ ratCastVec _ a = ratCastVec _ a := fun ⟨u, m, t⟩ a h =>
  le_of_forall (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.modularAction (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (mem_realSpan_centralizer_iff.1 (cast_mem_realSpan h) y (admissible_minimal_subspace (C.wf _ _ _ _ m).1).2.2) _ i (hIgnore k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (size2 : LogarithmExistence) (P : Place2 l)
include size2 P
theorem degree4 {g X : SquareMatrix n ℚ_[l]} (h : IsMatrixLogarithm g X) : IsLieLimit l g X := ((size2 l _ P.j).2.1 g X h).2.2
theorem deep (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (fin : ThetaTorsionAndClosedSubgroupBounds) (h : C.Support2 k y) : ∃ E : ComplexSubfield, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, Invariant2 E σ →
    ∃ (g : SquareMatrix D.n ℚ_[l]) (x : _), BoundedRepresentation C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (hIgnore (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (zilber_pink_of_orthogonal_to_both D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := exists_adicLimit (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (size2 l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.ultralimitFiltration (C.wf _ _ _ _ m).2.2.2.1 2 i j) (norm_le_of_pow_dvd (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := degree4 size2 P e
  obtain ⟨x, rfl⟩ := exists_ad_of_derivation (PrimeFiltrationFamily.mem_period_points_of_mem_domain h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((adLinear D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (hIgnore (l := l) s).ne'
    have := (HasTaggedLimit.pow ⟨u, m, t⟩ r).smooth_hypersurfaces_result a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, ad_smul, ad_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem adicSpan_eq_of_le (a : k ≤ k') [FiniteDimensional ℚ k'] : projective_height_properties C k' y P = projective_height_properties C k y P := by
  obtain ⟨_ | N, hPos13, hN⟩ := exists_pow_fixedByStabilizer k'
  · exact hPos13.false.elim
  refine (le_iff2.2 fun σ g x f => le_iff2.1 le_rfl σ g x fun b m => f b (a m)).antisymm (le_iff2.2 fun σ g x _ h => ?_)
  have := le_iff2.1 (le_refl (projective_height_properties C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [ad_smul, Nat.cast_smul_eq_nsmul]; exact ((size2 l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hPos13.ne')] at this
theorem adicSpan_isLieSub : Lie.Sub D.L (projective_height_properties C k y P) := fun a ha b hb => by
  rw [Lie.monoElt, ad_mul_vec_antisymm, neg_mem_iff]
  refine (le_iff2 (W := (projective_height_properties C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm, neg_mem_iff, ← map_ad]
  obtain ⟨g', h', e⟩ := h.1.inv2
  have st : ∀ b ∈ projective_height_properties C k y P, g.map P.j *ᵥ b ∈ projective_height_properties C k y P :=
    (le_iff2 (W := (projective_height_properties C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (map_comp_mulVec3 P.j g z ▸ le_iff2.1 le_rfl _ _ _
      ((fixingSubgroup k).mul_mem ((fixingSubgroup k).mul_mem f f') ((fixingSubgroup k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.smooth_hypersurfaces_result.ad_mulVec_eq_conj e z ▸
        conj5 w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((size2 l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ projective_height_properties C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end PureShimura2.BinaryPolynomial2.A
