/- Reading edition
Controls valuations of Killing matrix determinants, adjugates and traces, studies a
compressed Killing form attached to an idempotent, and assembles these into bounded
representation estimates for the main reduction.
-/

import Mathlib
import P.PureShimura.R.RootSystemBlocksAndLocalBounds
import P.PureShimura.R.RootDecompositionAndKillingFormComparison

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section Arithmetic2
variable {K : Type} [Field K] (v : Val K)

theorem val_natCast_le_one4 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => push_cast; exact (v.add7 _ _).trans (max_le ih (by simp))

theorem val_intCast_le_one2 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · simpa using val_natCast_le_one4 v k
  · simpa using val_natCast_le_one4 v k

theorem val_trace_le {M : ℕ} {r : ℝ} (hr : 0 ≤ r) {A : SquareMatrix M K} (h : RationalPeriodMap v r A) : v.ν A.trace ≤ r := by
  show v.ν (∑ i, A i i) ≤ r
  exact nu_sum_le _ hr fun i _ => h i i

theorem vecBound_single {M : ℕ} (k : Fin M) : logT v 1 (Pi.single k (1 : K)) := by
  intro i
  by_cases h : i = k
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem val_scalar_le_of_scaling {M : ℕ} {x : Vec2 M K} (hx : x ≠ 0) (β : K) {B : ℝ} (h : ∀ σ, 0 ≤ σ → logT v σ x → logT v (B * σ) (β • x)) :
    v.ν β ≤ B := by
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hc; push_neg at hc; exact hx (funext hc)
  have hNonzero : (Finset.univ : Finset (Fin M)).Nonempty := ⟨p, Finset.mem_univ _⟩
  set σ := Finset.univ.sup' hNonzero fun k => v.ν (x k)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' hNonzero fun k => v.ν (x k)
  have hσ : logT v σ x := fun k => Finset.le_sup' (fun k => v.ν (x k)) (Finset.mem_univ k)
  have hSigmaPos : 0 < σ := lt_of_lt_of_le (v.ν.pos hp) (hσ p)
  have := h σ hSigmaPos.le hσ q
  rw [Pi.smul_apply, smul_eq_mul, map_mul, ← hq] at this
  exact le_of_mul_le_mul_right this hSigmaPos

end Arithmetic2

section Geometry2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] (v : Val K)

theorem matBound_ad3 {s : ℝ} (hs : 0 ≤ s) {x : Vec2 n K} (hx : logT v s x) : RationalPeriodMap v s (ad L K x) := by
  intro i j
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact nu_sum_le _ hs fun k _ => by
    rw [map_mul]
    exact (mul_le_mul (hx k) (val_intCast_le_one2 v _) (v.ν.nonneg _) hs).trans (by rw [mul_one])

theorem killing_eq_map_int : killingMatrix2 L K = (Int.castRingHom K).mapMatrix (Matrix.of fun i j => (L.c i * L.c j).trace) := by
  ext i j; simp [killingMatrix2]

theorem val_killing_det_le_one2 : v.ν (killingMatrix2 L K).det ≤ 1 := by
  rw [killing_eq_map_int, ← RingHom.map_det]; exact val_intCast_le_one2 v _

theorem val_killing_adjugate_le_one (i j : Fin n) : v.ν ((killingMatrix2 L K).adjugate i j) ≤ 1 := by
  rw [killing_eq_map_int, ← RingHom.map_adjugate]; exact val_intCast_le_one2 v _

variable {c : ℕ} {b : ℝ}

theorem withinBounds_props (h : withinBounds L v c b) : 1 ≤ b ∧ 0 < v.ν (killingMatrix2 L K).det ∧ (v.ν (killingMatrix2 L K).det)⁻¹ ≤ b ∧
    ∀ m : ℕ, 0 < m → m ≤ 2 * c → (v.ν (m : K))⁻¹ ≤ b := by
  obtain ⟨-, h2⟩ := h
  rw [map_mul] at h2
  have hF := val_natCast_le_one4 v (2 * c).factorial
  have hD := val_killing_det_le_one2 (L := L) v
  have hF0 := v.ν.nonneg ((2 * c).factorial : K)
  have hD0 := v.ν.nonneg (killingMatrix2 L K).det
  have hb : 0 ≤ b := by
    by_contra hb; push_neg at hb
    have : b * (v.ν ((2 * c).factorial : K) * v.ν (killingMatrix2 L K).det) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg hF0 hD0)
    linarith
  have hDetValPos : 0 < v.ν (killingMatrix2 L K).det := by
    rcases hD0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h2; linarith
  refine ⟨?_, hDetValPos, ?_, ?_⟩
  · nlinarith [mul_le_one₀ hF hD0 hD]
  · rw [inv_le_iff_one_le_mul₀ hDetValPos]
    nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.2 hF)) hD0]
  · intro m hm hmLe
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hm hmLe
    have hmp : 0 < v.ν (m : K) := by
      have : v.ν ((2 * c).factorial : K) * v.ν (killingMatrix2 L K).det > 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have hF' : 0 < v.ν ((2 * c).factorial : K) := pos_of_mul_pos_left this hD0
      rw [hk, Nat.cast_mul, map_mul] at hF'
      exact pos_of_mul_pos_left hF' (v.ν.nonneg _)
    rw [hk, Nat.cast_mul, map_mul] at h2
    have hInvBound := val_natCast_le_one4 v k
    rw [inv_le_iff_one_le_mul₀ hmp]
    calc (1 : ℝ) ≤ b * (v.ν (m : K) * v.ν (k : K) * v.ν (killingMatrix2 L K).det) := h2
      _ ≤ b * (v.ν (m : K) * 1 * 1) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply mul_le_mul (mul_le_mul_of_nonneg_left hInvBound (v.ν.nonneg _)) hD hD0 (by positivity)
      _ = b * v.ν (m : K) := by ring

theorem vecBound_of_killing_mulVec (h : withinBounds L v c b) {y : Vec2 n K} {s : ℝ} (hs : 0 ≤ s) (hy : logT v s (killingMatrix2 L K *ᵥ y)) : logT v (b * s) y := by
  obtain ⟨hb, hDetValPos, hyBound, -⟩ := withinBounds_props v h
  have h1 : (killingMatrix2 L K).det • y = (killingMatrix2 L K).adjugate *ᵥ (killingMatrix2 L K *ᵥ y) := by
    rw [mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec3, one_mulVec]
  have h2 : logT v (1 * s) ((killingMatrix2 L K).adjugate *ᵥ (killingMatrix2 L K *ᵥ y)) :=
    RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (fun i j => val_killing_adjugate_le_one v i j) hy zero_le_one hs
  intro l
  have := h2 l
  rw [← h1, one_mul, Pi.smul_apply, smul_eq_mul, map_mul] at this
  have hyCoordLe : v.ν (y l) ≤ s / v.ν (killingMatrix2 L K).det := by rw [le_div_iff₀ hDetValPos]; linarith
  calc v.ν (y l) ≤ s / v.ν (killingMatrix2 L K).det := hyCoordLe
    _ = (v.ν (killingMatrix2 L K).det)⁻¹ * s := by ring
    _ ≤ b * s := mul_le_mul_of_nonneg_right hyBound hs

end Geometry2

section Analysis2
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) (v : Val K)

theorem root_value_integral {c : ℕ} {a : Vec2 n K} (ha : a ∈ T) (hz : residualTerm2 L c a) (j : Fin R.m) : ∃ k : ℤ, R.α j a = k := by
  by_contra hk
  push_neg at hk
  have hEigen : R.z j ∈ Module.End.eigenspace (ad L K a).mulVecLin (R.α j a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, ((R.norm_charpoly_root_le a ha).2 j).1]
  have hEigenSup : R.z j ∈ ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ := by
    have : R.z j ∈ (⊤ : Submodule K (Vec2 n K)) := Submodule.mem_top
    rw [← hz] at this
    have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L a i) ≤
        ⨆ μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c), Module.End.eigenspace (ad L K a).mulVecLin μ :=
      iSup₂_le fun k hk => le_iSup₂_of_le (f := fun μ (_ : μ ∈ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c)) =>
        Module.End.eigenspace (ad L K a).mulVecLin μ) (k : K) ⟨k, hk, rfl⟩ le_rfl
    exact hle this
  have hnot : R.α j a ∉ ((fun k : ℤ => (k : K)) '' Set.Icc (-c : ℤ) c) := by
    rintro ⟨k, -, hk'⟩; exact hk k hk'.symm
  have hd := (Module.End.eigenspaces_iSupIndep (ad L K a).mulVecLin).disjoint_biSup hnot
  have := Submodule.disjoint_def.1 hd _ hEigen hEigenSup
  exact rootVec_ne_zero R j this

theorem ad_eq_sum_roots {s : Vec2 n K} (hs : s ∈ T) : ad L K s = ∑ j, R.α j s • R.π j := by
  refine matrix_ext_mulVec2 fun y => ?_
  rw [ad_torus_eq_sum_proj R hs, Matrix.sum_mulVec]
  simp only [smul_mulVec3]

theorem vecBound_of_integral_weights {c : ℕ} {b : ℝ} (ok : withinBounds L v c b) (hπ : ∀ i, RationalPeriodMap v b (R.π i)) {a : Vec2 n K} (ha : a ∈ T)
    (hz : residualTerm2 L c a) : logT v (b * b) a := by
  obtain ⟨hb, -⟩ := withinBounds_props v ok
  refine vecBound_of_killing_mulVec v ok (by linarith) fun k => ?_
  have e1 : (killingMatrix2 L K *ᵥ a) k = Pi.single k 1 ⬝ᵥ killingMatrix2 L K *ᵥ a := by rw [single_dotProduct, one_mul]
  rw [e1, PureShimura2.L.killing_eq_trace_ad_mul, ad_eq_sum_roots R ha, Finset.mul_sum, Matrix.trace_sum]
  refine nu_sum_le _ (by linarith) fun j _ => ?_
  obtain ⟨m, hm⟩ := root_value_integral R ha hz j
  rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, map_mul, hm]
  have h1 := val_trace_le v (by linarith : (0 : ℝ) ≤ 1 * b)
    (RationalPeriodMap.mul (matBound_ad3 (L := L) v zero_le_one (vecBound_single v k)) (hπ j) zero_le_one (by linarith))
  calc v.ν (m : K) * v.ν (ad L K (Pi.single k 1) * R.π j).trace ≤ 1 * (1 * b) :=
        mul_le_mul (val_intCast_le_one2 v m) h1 (v.ν.nonneg _) zero_le_one
    _ = b := by ring

end Analysis2

section Finiteness3
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K]

def compressedKillingForm (L : LieLattice2 n) (e : SquareMatrix n K) (b : Vec2 n K) : Vec2 n K →ₗ[K] K where
  toFun a := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
  map_add' x y := by simp only [mulVec_add, PureShimura2.L.ad_add, add_mul, Matrix.trace_add]
  map_smul' c x := by
    simp only [mulVec_smul, PureShimura2.L.ad_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]

theorem compressedKilling_apply (e : SquareMatrix n K) (a b : Vec2 n K) :
    compressedKillingForm L e b a = (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := rfl

theorem compressedKilling_symm {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (a b : Vec2 n K) :
    compressedKillingForm L e b a = compressedKillingForm L e a b := by
  have hA := hComm3 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  rw [compressedKilling_apply, compressedKilling_apply, mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]

theorem compressedKilling_proj_left {e : SquareMatrix n K} (he : e * e = e) (a b : Vec2 n K) : compressedKillingForm L e (e *ᵥ b) a = compressedKillingForm L e b a := by
  have h2 : e *ᵥ (e *ᵥ b) = e *ᵥ b := by rw [mulVec_mulVec, he]
  rw [compressedKilling_apply, compressedKilling_apply, h2]

theorem compressedKilling_ad_invariant {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (x y b : Vec2 n K) : compressedKillingForm L e b (ad L K (e *ᵥ x) *ᵥ y) = -compressedKillingForm L e (ad L K (e *ᵥ x) *ᵥ b) y := by
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := hComm3 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (mulVec_comm_of_commute2 hX z).symm
  rw [compressedKilling_apply, compressedKilling_apply, h2, h2, PureShimura2.L.ad_bracket_eq_commutator, PureShimura2.L.ad_bracket_eq_commutator]
  set X := ad L K (e *ᵥ x)
  set Y := ad L K (e *ᵥ y)
  set Z := ad L K (e *ᵥ b)
  have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
    rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
  simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [key]; ring

theorem compressedKilling_orthogonality {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {e : SquareMatrix n K} (he : e * e = e)
    (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    (∀ s ∈ T, compressedKillingForm L e s (R.z i) = 0) ∧ ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.conjIndex2 i → compressedKillingForm L e (R.z j) (R.z i) = 0 := by
  have hCPair := idem_fix_coroot R he hComm3 hT hi
  have hAdCZ : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).1, root_eval_own_coroot]
  have hinv := compressedKilling_ad_invariant (L := L) he hComm3
  have hs := compressedKilling_symm (L := L) he hComm3
  have h0 : ∀ a, compressedKillingForm L e 0 a = 0 := fun a => by rw [hs, map_zero]
  constructor
  · intro s hs'
    have h := hinv (R.c i) (R.z i) s
    rw [hCPair, hAdCZ, (R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).1 s hs', h0, neg_zero, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · intro j hj hj2
    obtain ⟨s, hs', hNonzero⟩ : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.conjIndex2 i) fun s hs => by rw [((R.norm_charpoly_root_le s hs).2 i).2]; linear_combination hc s hs)
    have hInvariant25 := proj_mulVec_mem_torus R hT hs'
    have h := hinv s (R.z i) (R.z j)
    rw [((R.norm_charpoly_root_le _ hInvariant25).2 i).1, ((R.norm_charpoly_root_le _ hInvariant25).2 j).1, root_eval_proj_torus R hComm3 hT hi hs', root_eval_proj_torus R hComm3 hT hj hs', map_smul,
      smul_eq_mul, ← hs (R.α j s • R.z j) (R.z i), map_smul, smul_eq_mul, hs (R.z j) (R.z i)] at h
    have h2 : (R.α i s + R.α j s) * compressedKillingForm L e (R.z j) (R.z i) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left hNonzero

theorem projector_trace_eigen {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) (j : Fin R.m) (M : SquareMatrix n K) :
    ∃ β : K, R.π j *ᵥ (M *ᵥ R.z j) = β • R.z j ∧ (R.π j * M).trace = β := by
  obtain ⟨p, hp⟩ : ∃ p, R.z j p ≠ 0 := by
    by_contra hc; push_neg at hc; exact rootVec_ne_zero R j (funext hc)
  obtain ⟨r, hrd⟩ : ∃ r : Vec2 n K, r = fun q => R.π j p q / R.z j p := ⟨_, rfl⟩
  have hr : ∀ y, R.π j *ᵥ y = (r ⬝ᵥ y) • R.z j := by
    intro y
    obtain ⟨c, hc⟩ := proj_mem_span_root R j y
    have hcp : c = (R.π j *ᵥ y) p / R.z j p := by
      rw [hc, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hp, mul_one]
    rw [hc, hcp]
    congr 1
    simp only [hrd, dotProduct, mulVec, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hπ : R.π j = Matrix.vecMulVec (R.z j) r := by
    refine matrix_ext_mulVec2 fun y => ?_
    rw [hr]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.vecMulVec_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  refine ⟨r ⬝ᵥ (M *ᵥ R.z j), hr _, ?_⟩
  rw [hπ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

theorem projector_commute_idempotent {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T) {e : SquareMatrix n K} (he : e * e = e)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) (y : Vec2 n K) :
    R.π i *ᵥ (e *ᵥ y) = e *ᵥ (R.π i *ᵥ y) := by
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  have hpj : ∀ j, R.π i *ᵥ (e *ᵥ (R.π j *ᵥ y)) = if i = j then e *ᵥ (R.π j *ᵥ y) else 0 := by
    intro j
    obtain ⟨c, hc⟩ := proj_mem_span_root R j y
    rw [hc, mulVec_smul, mulVec_smul]
    rcases idem_rootVec_fixed_or_zero R he hT j with h | h
    · rw [h, proj_mulVec_rootVec]; split_ifs <;> simp
    · rw [h, mulVec_zero]; simp
  rw [hd, mulVec_add, proj_mulVec_torus_eq_zero R i (proj_mulVec_mem_torus R hT (R.dec y).1), zero_add, mulVec_sum]
  simp_rw [hpj]
  simp

end Finiteness3

section LieSection
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)}
  (R : RootDecomposition L T) (v : Val K)

theorem vecBound_mono4 {M : ℕ} {s s' : ℝ} {x : Vec2 M K} (h : logT v s x) (hs : s ≤ s') : logT v s' x := fun i => (h i).trans hs

theorem dotProduct_transpose_swap {M : ℕ} {e' A : SquareMatrix M K} (h : e'ᵀ * A = A * e') (u x : Vec2 M K) :
    (e' *ᵥ u) ⬝ᵥ A *ᵥ x = u ⬝ᵥ A *ᵥ (e' *ᵥ x) := by
  rw [← vecMul_transpose e' u, ← dotProduct_mulVec, mulVec_mulVec, h, ← mulVec_mulVec]

theorem vecBound_of_killing_dual {c : ℕ} {b : ℝ} (hWithin6 : withinBounds L' v c b) {u : Vec2 n' K} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ k, v.ν (u ⬝ᵥ killingMatrix2 L' K *ᵥ Pi.single k 1) ≤ s) : logT v (b * s) u :=
  vecBound_of_killing_mulVec v hWithin6 hs fun k => by
    have e1 : (killingMatrix2 L' K *ᵥ u) k = u ⬝ᵥ killingMatrix2 L' K *ᵥ Pi.single k 1 := by
      rw [PureShimura2.L.killing_symm, single_dotProduct, one_mul]
    rw [e1]; exact h k

theorem bounded_representation_of_data {c : ℕ} {b : ℝ} (hWithin6 : withinBounds L' v c b) (hc : 2 * n ≤ c) {e : SquareMatrix n K} {e' : SquareMatrix n' K}
    {φ : Matrix (Fin n') (Fin n) K} (hp : productCoeff L L' e e' φ) (hBoxRow : R.BoxRow e) (hPeriodE : RationalPeriodMap v b e') (hgd : R.TaggedIndex v φ b) :
    R.BoundedRepresentation v e φ (b ^ 6) := by
  obtain ⟨hb, -, -, hm⟩ := withinBounds_props v hWithin6
  have hNonneg6 : (0 : ℝ) ≤ b := by linarith
  have hbSqNonneg : (0 : ℝ) ≤ b * b := mul_nonneg hNonneg6 hNonneg6
  have hinj := eq_zero_of_fixed_killed hp
  obtain ⟨q, q', hqPos3, hq4, -, -, hqSpec⟩ := killing_forms_proportional R hp hBoxRow
  have hp' := hp
  obtain ⟨⟨he, -, hComm3, -, -⟩, ⟨hPp, hPrimeAux10, -, -, -⟩, hpe, hr, hpa⟩ := hp'
  obtain ⟨hT, hsSpec, -⟩ := hBoxRow
  have hqb : (v.ν (q : K))⁻¹ ≤ b := hm q hqPos3 (by omega)
  have h2b : (v.ν (2 : K))⁻¹ ≤ b := by
    have := hm 2 (by norm_num) (by have := hWithin6.1; omega)
    simpa using this
  have hψ : ∀ w y, φ *ᵥ (ad L K (e *ᵥ w) *ᵥ y) = ad L' K (φ *ᵥ w) *ᵥ (φ *ᵥ y) := fun w y => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hκ : ∀ a w, v.ν ((φ *ᵥ a) ⬝ᵥ killingMatrix2 L' K *ᵥ (φ *ᵥ w)) ≤ b * v.ν (compressedKillingForm L e w a) := by
    intro a w
    have h := hqSpec a w
    have hqNe : (q : K) ≠ 0 := by exact_mod_cast hqPos3.ne'
    have e1 : (φ *ᵥ a) ⬝ᵥ killingMatrix2 L' K *ᵥ (φ *ᵥ w) = (q' : K) * compressedKillingForm L e w a / q := by
      rw [eq_div_iff hqNe, mul_comm, h, compressedKilling_apply]
    rw [e1, map_div₀, map_mul, div_eq_mul_inv]
    calc v.ν (q' : K) * v.ν (compressedKillingForm L e w a) * (v.ν (q : K))⁻¹ ≤ 1 * v.ν (compressedKillingForm L e w a) * b :=
          mul_le_mul (mul_le_mul_of_nonneg_right (val_natCast_le_one4 v q') (v.ν.nonneg _)) hqb (inv_nonneg.2 (v.ν.nonneg _))
            (mul_nonneg zero_le_one (v.ν.nonneg _))
      _ = b * v.ν (compressedKillingForm L e w a) := by ring
  have hku : ∀ u, e' *ᵥ u = u → ∀ k, ∃ w, logT v b (φ *ᵥ w) ∧
      u ⬝ᵥ killingMatrix2 L' K *ᵥ Pi.single k 1 = u ⬝ᵥ killingMatrix2 L' K *ᵥ (φ *ᵥ w) := by
    intro u hu k
    have hmem : e' *ᵥ Pi.single k 1 ∈ LinearMap.range φ.mulVecLin := by rw [hr]; exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    have hw' : φ *ᵥ w = e' *ᵥ Pi.single k 1 := hw
    refine ⟨w, ?_, ?_⟩
    · rw [hw']; exact vecBound_mono4 v (RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion hPeriodE (vecBound_single v k) hNonneg6 zero_le_one) (by rw [mul_one])
    · rw [hw', ← dotProduct_transpose_swap hPrimeAux10, hu]
  have hProjFix : ∀ a, e' *ᵥ (φ *ᵥ a) = φ *ᵥ a := by
    intro a
    have : φ *ᵥ a ∈ LinearMap.range e'.mulVecLin := by rw [← hr]; exact ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := this
    have hy' : e' *ᵥ y = φ *ᵥ a := hy
    rw [← hy', mulVec_mulVec, hPp]
  have hGradeBound : ∀ j y s, 0 ≤ s → logT v s (φ *ᵥ y) → logT v (b * s) (φ *ᵥ (R.π j *ᵥ y)) := hgd
  refine ⟨?_, ?_⟩
  · intro i hi j k
    by_cases hx0 : v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) = 0
    · rw [hx0, mul_zero]; exact pow_nonneg hNonneg6 6
    have hxp : 0 < v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) := lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hx0)
    have hCPair := idem_fix_coroot R he hComm3 hT hi
    have hAdCZ : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).1, root_eval_own_coroot]
    obtain ⟨q0, hqZero, -, -⟩ := trace_nat_bound_of_eigen (ad L K (R.c i) * ad L K (R.c i) * e) 4
      (eigen_nat_le_four_of_cubic _ (coroot_ad_cubic_relation R he hComm3 hT hsSpec hi))
    have hcc : compressedKillingForm L e (R.c i) (R.c i) = q0 := by rw [compressedKilling_apply, hCPair]; exact hqZero
    have hTwoPairing : (2 : K) * compressedKillingForm L e (R.z (R.conjIndex2 i)) (R.z i) = q0 := by
      have h := compressedKilling_ad_invariant (L := L) he hComm3 (R.z i) (R.z (R.conjIndex2 i)) (R.c i)
      have e0 : ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i) = R.c i := rfl
      have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by rw [PureShimura2.L.ad_mul_vec_antisymm, hAdCZ, neg_smul]
      rw [hi, e0, e1, compressedKilling_symm he hComm3 (R.z (R.conjIndex2 i)) ((-2 : K) • R.z i), map_smul, smul_eq_mul] at h
      linear_combination -h + hcc
    have hX : v.ν (compressedKillingForm L e (R.z (R.conjIndex2 i)) (R.z i)) ≤ b := by
      have hTwoNe : (2 : K) ≠ 0 := two_ne_zero
      have : compressedKillingForm L e (R.z (R.conjIndex2 i)) (R.z i) = (q0 : K) / 2 := by rw [eq_div_iff hTwoNe, mul_comm, hTwoPairing]
      rw [this, map_div₀, div_eq_mul_inv]
      calc v.ν (q0 : K) * (v.ν (2 : K))⁻¹ ≤ 1 * b := mul_le_mul (val_natCast_le_one4 v q0) h2b (inv_nonneg.2 (v.ν.nonneg _)) zero_le_one
        _ = b := one_mul b
    have hl : ∀ l, v.ν ((φ *ᵥ R.z i) ⬝ᵥ killingMatrix2 L' K *ᵥ Pi.single l 1) ≤
        b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k)) := by
      intro l
      obtain ⟨w, hw, hWEq16⟩ := hku _ (hProjFix _) l
      rw [hWEq16]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ hNonneg6)
      obtain ⟨μ, hμ⟩ := proj_mem_span_root R (R.conjIndex2 i) (e *ᵥ w)
      have hsum : compressedKillingForm L e w (R.z i) = μ * compressedKillingForm L e (R.z (R.conjIndex2 i)) (R.z i) := by
        rw [← compressedKilling_proj_left he, compressedKilling_symm he hComm3 (R.z i) (e *ᵥ w)]
        have hDecomp : e *ᵥ w = (e *ᵥ w - ∑ j, R.π j *ᵥ (e *ᵥ w)) + ∑ j, R.π j *ᵥ (e *ᵥ w) := by abel
        rw [hDecomp, map_add, map_sum, compressedKilling_symm he hComm3 _ (R.z i), (compressedKilling_orthogonality R he hComm3 hT hi).1 _ (R.dec _).1, zero_add,
          Finset.sum_eq_single (R.conjIndex2 i)]
        · rw [hμ, map_smul, smul_eq_mul, compressedKilling_symm he hComm3 (R.z (R.conjIndex2 i)) (R.z i)]
        · intro j _ hj
          obtain ⟨hCoordAuxiliary, hProjEq⟩ := proj_mem_span_root R j (e *ᵥ w)
          rw [hProjEq, map_smul, smul_eq_mul, compressedKilling_symm he hComm3 (R.z j) (R.z i)]
          rcases idem_rootVec_fixed_or_zero R he hT j with hj' | hj'
          · rw [(compressedKilling_orthogonality R he hComm3 hT hi).2 j hj' hj, mul_zero]
          · rw [compressedKilling_apply, hj', PureShimura2.L.ad_zero]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, map_mul]
      have hNuProdLe : v.ν μ * v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) ≤ b * b := by
        have hy2 : logT v b (φ *ᵥ (e *ᵥ w)) := by rw [mulVec_mulVec, hpe]; exact hw
        have := hGradeBound (R.conjIndex2 i) (e *ᵥ w) b hNonneg6 hy2 k
        rwa [hμ, mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul] at this
      have hμ' : v.ν μ ≤ b * b / v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) := by rw [le_div_iff₀ hxp]; exact hNuProdLe
      calc v.ν μ * v.ν (compressedKillingForm L e (R.z (R.conjIndex2 i)) (R.z i)) ≤ (b * b / v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k)) * b :=
            mul_le_mul hμ' hX (v.ν.nonneg _) (div_nonneg hbSqNonneg hxp.le)
        _ = b * (b * b) / v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) := by ring
    have hu := vecBound_of_killing_dual v hWithin6 (mul_nonneg hNonneg6 (div_nonneg (mul_nonneg hNonneg6 hbSqNonneg) hxp.le)) hl j
    calc v.ν ((φ *ᵥ R.z i) j) * v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k)
        ≤ b * (b * (b * (b * b) / v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k))) * v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k) :=
          mul_le_mul_of_nonneg_right hu hxp.le
      _ = b * (b * (b * (b * b))) * ((v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k))⁻¹ * v.ν ((φ *ᵥ R.z (R.conjIndex2 i)) k)) := by ring
      _ = b ^ 5 := by rw [inv_mul_cancel₀ hxp.ne']; ring
      _ ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
  · intro s hs r hr0 hsBound
    have hInvariant25 := proj_mulVec_mem_torus R hT hs
    have hMulVecIdem : e *ᵥ (e *ᵥ s) = e *ᵥ s := by rw [mulVec_mulVec, he]
    have hrbNonneg : 0 ≤ r * (b * b) := mul_nonneg hr0 hbSqNonneg
    have hk : ∀ k, v.ν ((φ *ᵥ (e *ᵥ s)) ⬝ᵥ killingMatrix2 L' K *ᵥ Pi.single k 1) ≤ b * (r * (b * b)) := by
      intro k
      obtain ⟨w, hw, hWEq16⟩ := hku _ (hProjFix _) k
      rw [hWEq16]
      refine (hκ _ w).trans (mul_le_mul_of_nonneg_left ?_ hNonneg6)
      rw [compressedKilling_apply, hMulVecIdem, ad_eq_sum_roots R hInvariant25, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum]
      refine nu_sum_le _ hrbNonneg fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, map_mul, Matrix.mul_assoc (R.π j)]
      obtain ⟨β, hBetaEq, hBetaSpec⟩ := projector_trace_eigen R j (ad L K (e *ᵥ w) * e)
      rw [hBetaSpec]
      rcases idem_rootVec_fixed_or_zero R he hT j with hj | hj
      · rw [root_eval_proj_torus R hComm3 hT hj hs]
        refine mul_le_mul (hsBound j hj) ?_ (v.ν.nonneg _) hr0
        refine val_scalar_le_of_scaling v (fun h0 => rootVec_ne_zero R j (hinj _ hj h0)) β fun σ hσ hx => ?_
        rw [← mulVec_mulVec, hj] at hBetaEq
        have e2 : β • (φ *ᵥ R.z j) = φ *ᵥ (R.π j *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hBetaEq, mulVec_smul]
        rw [e2]
        have h3 : logT v (b * σ) (φ *ᵥ (ad L K (e *ᵥ w) *ᵥ R.z j)) := by
          rw [hψ]; exact RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (matBound_ad3 v hNonneg6 hw) hx hNonneg6 hσ
        exact vecBound_mono4 v (hGradeBound j _ _ (mul_nonneg hNonneg6 hσ) h3) (le_of_eq (by ring))
      · have hBetaZero : β = 0 := by
          rw [← mulVec_mulVec, hj, mulVec_zero, mulVec_zero] at hBetaEq
          exact (smul_eq_zero.1 hBetaEq.symm).resolve_right (rootVec_ne_zero R j)
        rw [hBetaZero, map_zero, mul_zero]; exact hrbNonneg
    intro k'
    refine ((vecBound_of_killing_dual v hWithin6 (mul_nonneg hNonneg6 hrbNonneg) hk) k').trans ?_
    calc b * (b * (r * (b * b))) = b ^ 4 * r := by ring
      _ ≤ b ^ 6 * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by norm_num)) hr0

end LieSection

theorem main_reduction6 : MainReduction3 := by
  intro n n'
  refine ⟨2 * n + 2, fun c hc => ⟨6, ?_⟩⟩
  intro L L' K _ _ T T' R R' v b e e' ψ hpd
  obtain ⟨⟨ok, hWithin6⟩, ⟨hps, hBoxRow, -⟩, ⟨hbe, hBNe, hπ, -, hgd, -⟩⟩ := hpd
  have hsl' := hBoxRow
  obtain ⟨hT, -, -⟩ := hsl'
  have hPs := hps
  obtain ⟨hHead, -, -, -, -⟩ := hPs
  have hFirstPart := hHead
  obtain ⟨he, -, hComm3, -, -⟩ := hFirstPart
  obtain ⟨hb, -⟩ := withinBounds_props v ok
  have hNonneg6 : (0 : ℝ) ≤ b := by linarith
  refine ⟨bounded_representation_of_data R v hWithin6 (by omega) hps hBoxRow hBNe hgd,
    bounded_representation_of_data R v ok (by omega) ⟨hHead, hHead, he, rfl, fun a => ?_⟩ hBoxRow hbe ?_, ?_⟩
  · exact (hComm3 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])).symm
  · intro j y s hs hy
    show logT v (b * s) (e *ᵥ (R.π j *ᵥ y))
    rw [← projector_commute_idempotent R he hT j y]
    exact RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion (hπ j) hy hNonneg6 hs
  · intro a ha hz
    exact vecBound_mono4 v (vecBound_of_integral_weights R v ok hπ ha hz) (by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 6 by norm_num)])

end PureShimura2.PadicLevelBounds
