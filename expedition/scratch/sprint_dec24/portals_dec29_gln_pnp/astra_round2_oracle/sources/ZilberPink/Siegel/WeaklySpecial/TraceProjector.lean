import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private lemma ratMatrixToReal_mem_realSpan_of_mem {𝔩 : Lie g} {A : Mat g ℚ} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 :=
  Submodule.subset_span ⟨A, h, rfl⟩

private lemma map_J_rat : (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) = J (Fin g) ℝ := by
  unfold Matrix.J
  rw [Matrix.fromBlocks_map]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]

private lemma isSymplecticLie_toR {A : Mat g ℚ} (h : IsSymplecticLie A) : IsSymplecticLie (toR A) := by
  have e := congrArg (Rat.castHom ℝ).mapMatrix h
  rw [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply, transpose_map] at e
  unfold IsSymplecticLie toR
  rw [← map_J_rat]
  exact e

private lemma forall_mem_rs_isSymplecticLie {𝔩 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔩) : ∀ Y ∈ rs 𝔩, IsSymplecticLie Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact isSymplecticLie_toR (h A hA)
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul c x _ hx =>
    unfold IsSymplecticLie at *
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

private lemma cx_commutator_mem_rs {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) :
    ∀ Y ∈ rs 𝔩, cx τ * Y - Y * cx τ ∈ rs 𝔩 := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact h.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ c hx

private lemma cx_mul_mul_cx_mem_rs {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) :
    ∀ Y ∈ rs 𝔩, cx τ * Y * cx τ ∈ rs 𝔩 := by
  intro Y hY
  have hJ : cx τ * cx τ = -1 := ((L1_holds g).1 τ h.1).1
  have e : cx τ * Y * cx τ = -Y - (1 / 2 : ℝ) •
      (cx τ * (cx τ * Y - Y * cx τ) - (cx τ * Y - Y * cx τ) * cx τ) := by
    have e1 : cx τ * (cx τ * Y - Y * cx τ) - (cx τ * Y - Y * cx τ) * cx τ =
        (cx τ * cx τ) * Y - (2 : ℝ) • (cx τ * Y * cx τ) + Y * (cx τ * cx τ) := by
      simp only [mul_sub, sub_mul, mul_assoc, two_smul]
      abel
    rw [e1, hJ, neg_one_mul, mul_neg_one]
    module
  rw [e]
  exact sub_mem (neg_mem hY) (Submodule.smul_mem _ _ (cx_commutator_mem_rs h _ (cx_commutator_mem_rs h Y hY)))

private lemma trace_mul_transpose_mul_pos {n : Type} [Fintype n] [DecidableEq n]
    {P Q Y : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (hY : Y ≠ 0) :
    0 < (Y * P * Yᵀ * Q).trace := by
  obtain ⟨C, hC, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hP.isStrictlyPositive
  obtain ⟨B, hB, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hQ.isStrictlyPositive
  have hX : B * Y * star C ≠ 0 := by
    intro h0
    rw [hC.star.mul_left_eq_zero, hB.mul_right_eq_zero] at h0
    exact hY h0
  have e : (Y * (star C * C) * Yᵀ * (star B * B)).trace =
      ((B * Y * star C) * (B * Y * star C)ᴴ).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, ← star_eq_conjTranspose,
      ← star_eq_conjTranspose, star_star, star_eq_conjTranspose Y,
      conjTranspose_eq_transpose_of_trivial]
    rw [show Y * (star C * C) * Yᵀ * (star B * B) = (Y * star C * C * Yᵀ * star B) * B by
      simp only [mul_assoc], trace_mul_comm]
    simp only [mul_assoc]
  rw [e]
  exact lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg
    (Ne.symm fun h0 => hX (trace_mul_conjTranspose_self_eq_zero_iff.mp h0))

private lemma trace_conj_pos {τ : Pt g} (hτ : τ ∈ siegel g) {Y : Mat g ℝ} (hY : IsSymplecticLie Y)
    (h0 : Y ≠ 0) : 0 < (Y * (cx τ * Y * cx τ)).trace := by
  obtain ⟨hJJ, -, hq, -⟩ := (L1_holds g).1 τ hτ
  have hJ0 : J (Fin g) ℝ * J (Fin g) ℝ = -1 := J_squared _ _
  have hsym : J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ) = Y := by
    rw [eq_neg_of_add_eq_zero_left hY, mul_neg, ← mul_assoc, hJ0]
    simp
  have hqP : qf τ * (-(cx τ * J (Fin g) ℝ)) = 1 := by
    rw [qf, neg_mul_neg, mul_assoc, ← mul_assoc (cx τ), hJJ, neg_one_mul, mul_neg, hJ0, neg_neg]
  have hP : (qf τ)⁻¹ = -(cx τ * J (Fin g) ℝ) := inv_eq_right_inv hqP
  have hPpos := hq.inv
  rw [hP] at hPpos
  have e : Y * (-(cx τ * J (Fin g) ℝ)) * Yᵀ * qf τ =
      Y * (cx τ * (J (Fin g) ℝ * (Yᵀ * J (Fin g) ℝ)) * cx τ) := by
    simp only [qf, mul_neg, neg_mul, neg_neg, mul_assoc]
  rw [hsym] at e
  rw [← e]
  exact trace_mul_transpose_mul_pos hPpos hq h0

private lemma traceForm_nondegenerate_rs {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) :
    ∀ Y ∈ rs 𝔩, (∀ Z ∈ rs 𝔩, (Y * Z).trace = 0) → Y = 0 := by
  intro Y hY hZ
  by_contra h0
  have hpos := trace_conj_pos h.1 (forall_mem_rs_isSymplecticLie h.2.1 Y hY) h0
  rw [hZ _ (cx_mul_mul_cx_mem_rs h Y hY)] at hpos
  exact lt_irrefl _ hpos

private lemma trace_toR (M : Mat g ℚ) : (toR M).trace = (M.trace : ℝ) := by
  simp [toR, trace, Rat.cast_sum]

private lemma nondeg_rat {𝔩 : Lie g} {τ : Pt g} (h : Nor 𝔩 τ) :
    ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0 := by
  intro A hA hB
  have hZ : ∀ Z ∈ rs 𝔩, (toR A * Z).trace = 0 := by
    intro Z hZ
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB', rfl⟩ := hx
      have e : toR A * toR B = toR (A * B) := (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      show (toR A * toR B).trace = 0
      rw [e, trace_toR, hB B hB', Rat.cast_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  have h0 := traceForm_nondegenerate_rs h _ (ratMatrixToReal_mem_realSpan_of_mem hA) hZ
  ext i j
  have := congrFun (congrFun h0 i) j
  simpa [toR] using this

private def tracePairing (𝔩 : Lie g) : 𝔩.toSubmodule →ₗ[ℚ] Module.Dual ℚ 𝔩.toSubmodule :=
  LinearMap.mk₂ ℚ (fun A B : 𝔩.toSubmodule => ((A : Mat g ℚ) * B).trace)
    (fun A A' B => by simp [add_mul, trace_add]) (fun c A B => by simp [trace_smul])
    (fun A B B' => by simp [mul_add, trace_add]) (fun c A B => by simp [trace_smul])

private lemma exists_orthProj {𝔩 : Lie g} (hnd : ∀ A ∈ 𝔩, (∀ B ∈ 𝔩, (A * B).trace = 0) → A = 0)
    (X : Mat g ℚ) : ∃ P ∈ 𝔩, ∀ Y ∈ 𝔩, ((X - P) * Y).trace = 0 := by
  have hinj : Function.Injective (tracePairing 𝔩) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro A hA
    exact Subtype.ext (hnd A A.2 fun B hB => by
      simpa [tracePairing] using LinearMap.congr_fun hA ⟨B, hB⟩)
  have hsurj : Function.Surjective (tracePairing 𝔩) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 hinj
  let f : Module.Dual ℚ 𝔩.toSubmodule :=
    { toFun := fun B => (X * B).trace
      map_add' := fun B B' => by simp [mul_add, trace_add]
      map_smul' := fun c B => by simp [trace_smul] }
  obtain ⟨P, hP⟩ := hsurj f
  refine ⟨P, P.2, fun Y hY => ?_⟩
  have h := LinearMap.congr_fun hP ⟨Y, hY⟩
  simp only [tracePairing, LinearMap.mk₂_apply, f, LinearMap.coe_mk, AddHom.coe_mk] at h
  rw [sub_mul, trace_sub, h, sub_self]

private lemma exists_common_den {ι : Type} [Fintype ι] (P : ι → Mat g ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ k, ∃ B : Mat g ℤ, toQ B = (N : ℚ) • P k := by
  classical
  refine ⟨∏ k, ∏ i, ∏ j, (P k i j).den,
    Finset.prod_pos fun k _ => Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      (P k i j).den_pos, fun k => ?_⟩
  set N := ∏ k, ∏ i, ∏ j, (P k i j).den
  have hd : ∀ i j, (P k i j).den ∣ N := fun i j =>
    (Finset.dvd_prod_of_mem (fun j => (P k i j).den) (Finset.mem_univ j)).trans
      ((Finset.dvd_prod_of_mem (fun i => ∏ j, (P k i j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun k => ∏ i, ∏ j, (P k i j).den) (Finset.mem_univ k)))
  refine ⟨Matrix.of fun i j => ((N / (P k i j).den : ℕ) : ℤ) * (P k i j).num, ?_⟩
  ext i j
  simp only [toQ, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast]
  rw [Nat.cast_div (hd i j) (by exact_mod_cast (P k i j).den_nz)]
  conv_rhs => rw [← Rat.num_div_den (P k i j)]
  ring

private lemma isProj_of_units {𝔩 : Lie g} {N : ℕ} (hN : 0 < N) (B : SymplecticIndex g × SymplecticIndex g → Mat g ℤ)
    (hB : ∀ q, toQ (B q) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩,
      (((N : ℚ) • toQ (single q.1 q.2 1) - toQ (B q)) * Y).trace = 0) :
    IsProj 𝔩 N (fun p q => B q p.1 p.2) := by
  classical
  refine ⟨hN, fun A => ?_⟩
  have happ : toQ (app (fun p q => B q p.1 p.2) A) = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • toQ (B q) := by
    ext i j
    simp [app, toQ, Matrix.sum_apply, mul_comm]
  have hA : toQ A = ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • toQ (single q.1 q.2 1) := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single (i, j)]
    · simp [toQ]
    · rintro q - hq
      have hne : ¬(q.1 = i ∧ q.2 = j) := fun h => hq (Prod.ext h.1 h.2)
      simp [toQ, hne]
    · simp
  refine ⟨happ ▸ sum_mem fun q _ => 𝔩.smul_mem _ (hB q).1, fun Y hY => ?_⟩
  have e : (N : ℚ) • toQ A - toQ (app (fun p q => B q p.1 p.2) A) =
      ∑ q : SymplecticIndex g × SymplecticIndex g, (A q.1 q.2 : ℚ) • ((N : ℚ) • toQ (single q.1 q.2 1) - toQ (B q)) := by
    rw [happ, hA, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, smul_comm]
  rw [e, Finset.sum_mul, trace_sum]
  exact Finset.sum_eq_zero fun q _ => by rw [smul_mul_assoc, trace_smul, (hB q).2 Y hY, smul_zero]

private lemma app_eq_sum {R : Type} [CommRing R] (w : MatrixTensorSquare₂ g R) (Y : Mat g R) :
    app w Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 • Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp [app, Matrix.sum_apply, mul_comm]

private lemma app_single {R : Type} [CommRing R] (w : MatrixTensorSquare₂ g R) (q : SymplecticIndex g × SymplecticIndex g) :
    app w (single q.1 q.2 1) = Matrix.of fun i j => w (i, j) q := by
  ext i j
  simp only [app, of_apply, single_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff.2 fun h => absurd (Prod.ext h.1 h.2).symm hb, mul_zero]
  · simp

private lemma eq_sum_entries {R : Type} [CommRing R] (Y : Mat g R) :
    Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 • single q.1 q.2 (1 : R) := by
  ext i j
  simp [Matrix.sum_apply, single_apply, Fintype.sum_prod_type, ite_and]

private lemma toR_toQ (M : Mat g ℤ) : toR (toQ M) = M.map (Int.cast : ℤ → ℝ) := by
  ext
  simp [toR, toQ]

private lemma toR_mul (M M' : Mat g ℚ) : toR (M * M') = toR M * toR M' :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma app_mem_rs_of_isProj {𝔩 : Lie g} {N : ℕ} {v : MatrixTensorSquare₂ g ℤ} (hv : IsProj 𝔩 N v) (Y : Mat g ℝ) :
    app (v.map (Int.cast : ℤ → ℝ)) Y ∈ rs 𝔩 := by
  rw [app_eq_sum]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  have h := ratMatrixToReal_mem_realSpan_of_mem (hv.2 (single q.1 q.2 1)).1
  rw [toR_toQ, app_single] at h
  convert h using 1
  ext i j
  simp

private lemma app_orth {𝔩 : Lie g} {N : ℕ} {v : MatrixTensorSquare₂ g ℤ} (hv : IsProj 𝔩 N v) (Y : Mat g ℝ) :
    ∀ Z ∈ rs 𝔩, (((N : ℝ) • Y - app (v.map (Int.cast : ℤ → ℝ)) Y) * Z).trace = 0 := by
  intro Z hZ
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨B, hB, rfl⟩ := hx
    show (((N : ℝ) • Y - app (v.map (Int.cast : ℤ → ℝ)) Y) * toR B).trace = 0
    have hDR : ∀ q : SymplecticIndex g × SymplecticIndex g,
        toR ((N : ℚ) • toQ (single q.1 q.2 1) - toQ (app v (single q.1 q.2 1))) =
          (N : ℝ) • single q.1 q.2 1 - Matrix.of fun i j => (v.map (Int.cast : ℤ → ℝ)) (i, j) q := by
      intro q
      rw [app_single]
      ext i j
      simp only [toR, toQ, map_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, of_apply]
      split_ifs <;> simp
    have key : (N : ℝ) • Y - app (v.map (Int.cast : ℤ → ℝ)) Y = ∑ q : SymplecticIndex g × SymplecticIndex g, Y q.1 q.2 •
        toR ((N : ℚ) • toQ (single q.1 q.2 1) - toQ (app v (single q.1 q.2 1))) := by
      rw [app_eq_sum]
      conv_lhs => arg 1; arg 2; rw [eq_sum_entries Y]
      simp only [hDR, Finset.smul_sum, smul_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [smul_comm]
    rw [key, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_mul_assoc, trace_smul, ← toR_mul, trace_toR, (hv.2 (single q.1 q.2 1)).2 B hB]
    simp
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

private lemma trace_ad_mul (A B C : Mat g ℝ) :
    ((A * B - B * A) * C).trace = -(B * (A * C - C * A)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle B C A]
  ring

private lemma trace_bracket_mul (A B C : Mat g ℝ) :
    ((A * B - B * A) * C).trace = (A * (B * C - C * B)).trace := by
  rw [sub_mul, mul_sub, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle A C B]

section Abstract
variable {R : Submodule ℝ (Mat g ℝ)} (hnd : ∀ Y ∈ R, (∀ Z ∈ R, (Y * Z).trace = 0) → Y = 0)
  {N : ℝ} {e : Mat g ℝ → Mat g ℝ} (hmem : ∀ Y, e Y ∈ R)
  (horth : ∀ Y, ∀ Z ∈ R, ((N • Y - e Y) * Z).trace = 0)
include hnd hmem horth

private lemma proj_eq_on (Y : Mat g ℝ) (hY : Y ∈ R) : e Y = N • Y :=
  (sub_eq_zero.mp (hnd _ (R.sub_mem (R.smul_mem N hY) (hmem Y)) (horth Y))).symm

omit hnd in
private lemma proj_selfAdjoint (hN : N ≠ 0) (Y Z : Mat g ℝ) : (e Y * Z).trace = (Y * e Z).trace := by
  have h1 := horth Z (e Y) (hmem Y)
  have h2 := horth Y (e Z) (hmem Z)
  rw [trace_mul_comm] at h1 h2
  rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, sub_eq_zero] at h1 h2
  apply mul_left_cancel₀ hN
  rw [h1, trace_mul_comm Y, h2, trace_mul_comm]

private lemma proj_comm_ad {J : Mat g ℝ} (hJ : ∀ Y ∈ R, J * Y - Y * J ∈ R) (Y : Mat g ℝ) :
    e (J * Y - Y * J) = J * e Y - e Y * J := by
  have hD : e (J * Y - Y * J) - (J * e Y - e Y * J) ∈ R := R.sub_mem (hmem _) (hJ _ (hmem Y))
  refine sub_eq_zero.mp (hnd _ hD fun Z hZ => ?_)
  have a1 := horth (J * Y - Y * J) Z hZ
  have a2 := horth Y _ (hJ Z hZ)
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, smul_eq_mul, sub_eq_zero] at a1 a2
  rw [sub_mul, trace_sub, ← a1, trace_ad_mul J Y Z, trace_ad_mul J (e Y) Z, ← a2]
  ring

private lemma sub_proj_centralises (hN : N ≠ 0) (hbr : ∀ Y ∈ R, ∀ Z ∈ R, Y * Z - Z * Y ∈ R)
    {J : Mat g ℝ} (hJ : ∀ Y ∈ R, J * Y - Y * J ∈ R) :
    ∀ Y ∈ R, (J - N⁻¹ • e J) * Y = Y * (J - N⁻¹ • e J) ∧ ((J - N⁻¹ • e J) * Y).trace = 0 := by
  have hW : J - N⁻¹ • e J = N⁻¹ • (N • J - e J) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have horthW : ∀ Z ∈ R, ((J - N⁻¹ • e J) * Z).trace = 0 := by
    intro Z hZ
    rw [hW, smul_mul_assoc, trace_smul, horth J Z hZ, smul_zero]
  have hA : N⁻¹ • e J ∈ R := R.smul_mem _ (hmem J)
  intro Y hY
  refine ⟨sub_eq_zero.mp (hnd _ ?_ fun Z hZ => ?_), horthW Y hY⟩
  · have : (J - N⁻¹ • e J) * Y - Y * (J - N⁻¹ • e J) =
        (J * Y - Y * J) - (N⁻¹ • e J * Y - Y * (N⁻¹ • e J)) := by
      rw [sub_mul, mul_sub]
      abel
    rw [this]
    exact R.sub_mem (hJ Y hY) (hbr _ hA Y hY)
  · rw [trace_bracket_mul]
    exact horthW _ (hbr Y hY Z hZ)

end Abstract

theorem L5_holds : L5 := by
  intro g 𝔩 τ h
  have hnd := traceForm_nondegenerate_rs h
  have hbr : ∀ Y ∈ rs 𝔩, ∀ Z ∈ rs 𝔩, Y * Z - Z * Y ∈ rs 𝔩 := ((L3_holds g).2.2 𝔩).2.2.1
  have hiff : ∀ N, Den (𝔩 : Set (Mat g ℚ)) N ↔ ∃ v, IsProj 𝔩 N v := by
    intro N
    constructor
    · rintro ⟨hN, hD⟩
      choose B hB using fun q : SymplecticIndex g × SymplecticIndex g => hD (single q.1 q.2 1)
      exact ⟨_, isProj_of_units hN B fun q => ⟨(hB q).1, (hB q).2⟩⟩
    · rintro ⟨v, hN, hv⟩
      exact ⟨hN, fun A => ⟨app v A, hv A⟩⟩
  have hex : ∃ N, Den (𝔩 : Set (Mat g ℚ)) N := by
    choose P hP hPo using fun q : SymplecticIndex g × SymplecticIndex g => exists_orthProj (nondeg_rat h) (single q.1 q.2 1)
    obtain ⟨N, hN, hB⟩ := exists_common_den P
    choose B hB using hB
    refine ⟨N, (hiff N).2 ⟨_, isProj_of_units hN B fun q => ⟨?_, fun Y hY => ?_⟩⟩⟩
    · rw [hB q]
      exact Submodule.smul_mem _ _ (hP q)
    · have e1 : toQ (single q.1 q.2 (1 : ℤ)) = single q.1 q.2 1 := by
        ext i j
        simp only [toQ, map_apply, single_apply]
        split_ifs <;> simp
      rw [hB q, e1, ← smul_sub, smul_mul_assoc, trace_smul, hPo q Y hY, smul_zero]
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨v₀, hv₀⟩ := (hiff N₀).1 hN₀
  have hN₀' : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hv₀.1.ne'
  refine ⟨cx_mul_mul_cx_mem_rs h, hnd, ⟨N₀, hN₀⟩, hiff,
    ⟨(N₀ : ℝ)⁻¹ • app (v₀.map (Int.cast : ℤ → ℝ)) (cx τ),
      Submodule.smul_mem _ _ (app_mem_rs_of_isProj hv₀ _),
      sub_proj_centralises hnd (app_mem_rs_of_isProj hv₀) (app_orth hv₀) hN₀' hbr (cx_commutator_mem_rs h)⟩, ?_⟩
  intro N v hv
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hv.1.ne'
  exact ⟨app_mem_rs_of_isProj hv, proj_eq_on hnd (app_mem_rs_of_isProj hv) (app_orth hv),
    proj_selfAdjoint (app_mem_rs_of_isProj hv) (app_orth hv) hN,
    proj_comm_ad hnd (app_mem_rs_of_isProj hv) (app_orth hv) (cx_commutator_mem_rs h)⟩

end SiegelZilberPink
