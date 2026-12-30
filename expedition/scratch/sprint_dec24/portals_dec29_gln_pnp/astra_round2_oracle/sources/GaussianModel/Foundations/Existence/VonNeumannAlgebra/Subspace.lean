import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PolarDecomposition

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology
variable {N : Type} [Hermitian N] {α : Type*}

@[simp] theorem τ_one : τ (1 : N) = 1 := Hermitian.τ_one
@[simp] theorem tr_one : tr (1 : N) = 1 := by simp [tr_def]
@[simp] theorem nrm_one : ‖(1 : N)‖₂ = 1 := by simp [tracialL2Norm]
theorem nrm_le_norm (x : N) : ‖x‖₂ ≤ ‖x‖ := by simpa using nrm_le x
theorem rank_le_one (x : N) : rank x ≤ 1 := by simpa using rank_le x
instance instNontrivial_gaussianModel : Nontrivial N := ⟨1, 0, fun h => by simpa using congrArg τ h⟩
@[simp] theorem τ_move (g) (x : N) : τ (move g x) = τ x := Hermitian.τ_move g x
@[simp] theorem tr_move (g) (x : N) : tr (move g x) = tr x := by simp [tr_def]
@[simp] theorem nrm_move (g) (x : N) : ‖move g x‖₂ = ‖x‖₂ := nrm_map (τ_move g) x
@[simp] theorem rank_move (g) (x : N) : rank (move g x) = rank x := rank_map (τ_move g) x

@[simp] theorem _root_.GaussianFoundations.Mat.over_one {ι : Type} [DecidableEq ι] {R : Type} [Ring R] : (1 : Mat ι ι).over R = 1 := by
  ext i j
  show ((Finsupp.single i 1 j : ℤ) : R) = _
  simp [Finsupp.single_apply, Matrix.one_apply]

variable [Constants N]

theorem le_iff_proj {ι : Type} [Fintype ι] {A B : (k N).Sub ι} : A ≤ B ↔ proj B * proj A = proj A := by
  classical simpa using Constants.map_le_iff (f := 1) (A := A) (B := B)

variable (N) in
abbrev Sp := (k N).Sub Unit

variable {A B C : Sp N} {x y p : N}

def pr (A : Sp N) : N := proj A () ()

theorem isStarProjection_pr (A : Sp N) : IsStarProjection (pr A) :=
  ⟨by simpa [Matrix.mul_apply, pr, IsIdempotentElem] using congrFun₂ (Constants.isProj A).1.eq () (), congrFun₂ (Constants.isProj A).2.star_eq () ()⟩

theorem le_iff_pr_mul_pr : A ≤ B ↔ pr B * pr A = pr A := by simp [le_iff_proj, ← Matrix.ext_iff, Matrix.mul_apply, pr, Unique.forall_iff]
@[simp, gcongr] theorem projection_le_projection_iff : pr A ≤ pr B ↔ A ≤ B := by rw [le_iff_pr_mul_pr, (isStarProjection_pr A).le_iff_mul_eq_right (isStarProjection_pr B)]
theorem projection_injective : Function.Injective (pr : Sp N → N) := fun _ _ h => (projection_le_projection_iff.1 h.le).antisymm (projection_le_projection_iff.1 h.ge)
@[simp] theorem trace_projection (A : Sp N) : tr (pr A) = rk A := by simp [Constants.rk_eq, pr]
@[simp] theorem trace_pr_eq_rk (A : Sp N) : τ (pr A) = rk A := by simp [τ_eq_tr (isStarProjection_pr A).2]
@[simp] theorem rank_projection (A : Sp N) : rank (pr A) = rk A := by simp [rank_proj (isStarProjection_pr A)]
@[simp] theorem star_projection (A : Sp N) : star (pr A) = pr A := (isStarProjection_pr A).2
@[simp] theorem projection_mul_self₂ (A : Sp N) : pr A * pr A = pr A := (isStarProjection_pr A).1
@[simp] theorem projection_nonneg (A : Sp N) : 0 ≤ pr A := (isStarProjection_pr A).nonneg
@[simp] theorem projection_le_one (A : Sp N) : pr A ≤ 1 := (isStarProjection_pr A).le_one
@[simp] theorem norm_projection_le₃ (A : Sp N) : ‖pr A‖ ≤ 1 := (isStarProjection_pr A).norm_le
@[simp] theorem projection_perm (g) (A : Sp N) : pr (perm g A) = move g (pr A) := by simp [pr, Constants.proj_perm]

theorem exists_pr_eq_of_isStarProjection (h : IsStarProjection p) : ∃ A, pr A = p :=
  (Constants.exists_proj (p := .of fun _ _ : Unit => p) ⟨by ext; simp [Matrix.mul_apply, h.1.eq], by ext; exact h.2⟩).imp fun _ e => by simp [pr, e]

def im (x : N) : Sp N := (exists_pr_eq_of_isStarProjection (isProj_supp x)).choose

theorem projection_im_eq_supp (x : N) : pr (im x) = supp x := (exists_pr_eq_of_isStarProjection (isProj_supp x)).choose_spec
theorem projection_im_of_isStarProjection (h : IsStarProjection p) : pr (im p) = p := by rw [projection_im_eq_supp, supp_proj h]
@[simp] theorem image_projection (A : Sp N) : im (pr A) = A := projection_injective (projection_im_of_isStarProjection (isStarProjection_pr A))
@[simp] theorem rk_im (x : N) : rk (im x) = rank x := by rw [← trace_projection, projection_im_eq_supp, rank]
theorem im_le : im x ≤ A ↔ pr A * x = x := by rw [← projection_le_projection_iff, projection_im_eq_supp, supp_le (isStarProjection_pr A)]
@[simp] theorem projection_im_mul (x : N) : pr (im x) * x = x := im_le.1 le_rfl
theorem im_mul_le (x y : N) : im (x * y) ≤ im x := by simp [im_le, ← mul_assoc]
@[simp] theorem im_zero : im (0 : N) = ⊥ := bot_unique (im_le.2 (by simp))
@[simp] theorem im_one : im (1 : N) = ⊤ := top_unique (le_iff_pr_mul_pr.2 (by simp [projection_im_eq_supp]))
@[simp] theorem im_neg (x : N) : im (-x) = im x := projection_injective (by simp [projection_im_eq_supp])
@[simp] theorem im_mul_star (x : N) : im (x * star x) = im x := projection_injective (by simp [projection_im_eq_supp])
theorem im_smul {a : ℂ} (h : a ≠ 0) (x : N) : im (a • x) = im x := projection_injective (by simp [projection_im_eq_supp, supp_smul h])
@[simp] theorem projection_bot : pr (⊥ : Sp N) = 0 := by rw [← im_zero, projection_im_eq_supp, supp_zero]
@[simp] theorem projection_top : pr (⊤ : Sp N) = 1 := by rw [← im_one, projection_im_eq_supp, supp_one]
@[simp] theorem im_eq_bot : im x = ⊥ ↔ x = 0 := by rw [← rk_eq_zero, rk_im, rank_eq_zero]
theorem im_eq_top : im x = ⊤ ↔ rank x = 1 := ⟨fun h => by simp [← rk_im, h], fun h => eq_of_le_of_rk_le le_top (by simp [h])⟩
theorem im_add_le (x y : N) : im (x + y) ≤ im x ⊔ im y := by rw [im_le, mul_add, im_le.1 le_sup_left, im_le.1 le_sup_right]
theorem im_sub_le (x y : N) : im (x - y) ≤ im x ⊔ im y := by simpa [sub_eq_add_neg] using im_add_le x (-y)
theorem perm_im (g) (x : N) : perm g (im x) = im (move g x) := projection_injective (by simp [projection_im_eq_supp, supp_map (τ_move g)])

theorem im_sum_le {s : Finset α} {x : α → N} (h : ∀ a ∈ s, im (x a) ≤ A) : im (∑ a ∈ s, x a) ≤ A := by
  rw [im_le, Finset.mul_sum, Finset.sum_congr rfl fun a m => im_le.1 (h a m)]

instance : MulAction N (Sp N) where
  smul x A := im (x * pr A)
  one_smul A := show im _ = _ by simp
  mul_smul x y A := show im _ = im (x * pr (im _)) from projection_injective (by simp [projection_im_eq_supp, mul_assoc])

theorem smul_def (x : N) (A : Sp N) : x • A = im (x * pr A) := rfl
theorem smul_im (x y : N) : x • im y = im (x * y) := projection_injective (by simp [smul_def, projection_im_eq_supp])
@[simp] theorem smul_top (x : N) : x • (⊤ : Sp N) = im x := by simp [smul_def]
@[simp] theorem smul_bot (x : N) : x • (⊥ : Sp N) = ⊥ := by simp [smul_def]
@[simp] theorem zero_smul_eq_bot (A : Sp N) : (0 : N) • A = ⊥ := by simp [smul_def]
theorem smul_le_im (x : N) (A : Sp N) : x • A ≤ im x := im_mul_le ..
theorem rk_smul_le (x : N) (A : Sp N) : rk (x • A) ≤ rk A := by simpa [smul_def] using rank_mul_le_right x (pr A)
theorem perm_smul (g) (x : N) (A : Sp N) : perm g (x • A) = move g x • perm g A := by simp [smul_def, perm_im]
theorem scalar_smul {a : ℂ} (h : a ≠ 0) (x : N) (A : Sp N) : (a • x) • A = x • A := by simp [smul_def, im_smul h]
theorem add_smul_le (x y : N) (A : Sp N) : (x + y) • A ≤ x • A ⊔ y • A := by simp only [smul_def, add_mul, im_add_le]

def perp (A : Sp N) : Sp N := im (1 - pr A)

def null (x : N) : Sp N := perp (im (star x))

def pre (x : N) (A : Sp N) : Sp N := null ((1 - pr A) * x)

@[simp] theorem projection_perp (A : Sp N) : pr (perp A) = 1 - pr A := projection_im_of_isStarProjection (isStarProjection_pr A).one_sub
@[simp] theorem perp_perp (A : Sp N) : perp (perp A) = A := projection_injective (by simp)
@[simp] theorem rk_perp (A : Sp N) : rk (perp A) = 1 - rk A := by rw [← trace_projection, projection_perp]; simp
@[simp] theorem perp_le_perp : perp A ≤ perp B ↔ B ≤ A := by rw [← projection_le_projection_iff, projection_perp, projection_perp, sub_le_sub_iff_left, projection_le_projection_iff]
theorem le_perp_comm : A ≤ perp B ↔ B ≤ perp A := by rw [← perp_le_perp, perp_perp]
theorem perp_sup (A B : Sp N) : perp (A ⊔ B) = perp A ⊓ perp B := eq_of_forall_le_iff fun C => by simp only [le_inf_iff, le_perp_comm (A := C), sup_le_iff]
theorem perp_inf (A B : Sp N) : perp (A ⊓ B) = perp A ⊔ perp B := by rw [← perp_perp (_ ⊔ _), perp_sup]; simp
theorem perm_perp (g) (A : Sp N) : perm g (perp A) = perp (perm g A) := projection_injective (by simp)
theorem perm_null (g) (x : N) : perm g (null x) = null (move g x) := by simp [null, perm_perp, perm_im, map_star]
@[simp] theorem null_projection (A : Sp N) : null (pr A) = perp A := by simp [null]
@[simp] theorem rk_null (x : N) : rk (null x) = 1 - rank x := by simp [null]
theorem im_le_null : im y ≤ null x ↔ x * y = 0 := by simp [im_le, null, sub_mul, projection_im_eq_supp, supp_mul_eq_zero]
theorem le_null : A ≤ null x ↔ x * pr A = 0 := by rw [← im_le_null, image_projection]
theorem le_perp : A ≤ perp B ↔ pr B * pr A = 0 := by rw [← le_null, null_projection]
@[simp] theorem mul_projection_null (x : N) : x * pr (null x) = 0 := le_null.1 le_rfl
@[simp] theorem pre_bot (x : N) : pre x ⊥ = null x := by simp [pre]

theorem isCompl_perp (A : Sp N) : IsCompl A (perp A) := by
  have h : A ⊔ perp A = ⊤ := by simpa [perp] using im_add_le (pr A) (1 - pr A)
  exact .of_eq (by simpa [h] using rk_sup_add_inf A (perp A)) h

theorem gc_pre (x : N) : GaloisConnection (x • ·) (pre x) := fun A B => by
  simp only [smul_def, im_le, pre, le_null, sub_mul, one_mul, sub_eq_zero, mul_assoc, eq_comm (a := x * pr A)]

@[gcongr] theorem smul_mono (x : N) (h : A ≤ B) : x • A ≤ x • B := (gc_pre x).monotone_l h
theorem smul_sup (x : N) (A B : Sp N) : x • (A ⊔ B) = x • A ⊔ x • B := (gc_pre x).l_sup
theorem smul_eq_bot : x • A = ⊥ ↔ A ≤ null x := by simpa using gc_pre x A ⊥

theorem rk_smul (x : N) (A : Sp N) : rk (x • A) = exc A (null x) := by
  have h : A ⊔ null (x * pr A) = ⊤ :=
    ((isCompl_perp _).codisjoint.mono_left (by simpa using im_mul_le (pr A) (star x))).eq_top
  have e : A ⊓ null (x * pr A) = A ⊓ null x := eq_of_forall_le_iff fun C => by
    rw [le_inf_iff, le_inf_iff]; exact and_congr_right fun l => by rw [le_null, le_null, mul_assoc, le_iff_pr_mul_pr.1 l]
  have := rk_sup_add_inf A (null (x * pr A))
  simp only [h, e, rk_top, Nat.card_unique, Nat.cast_one, rk_null] at this
  rw [smul_def, rk_im, excess_eq_rank_sub_rank_inf₂]; linarith

theorem excess_eq_rank_projection (A B : Sp N) : exc A B = rank ((1 - pr B) * pr A) := by rw [← rk_im, ← smul_def, rk_smul, ← projection_perp, null_projection, perp_perp]
theorem exc_im_eq_rank (x : N) (B : Sp N) : exc (im x) B = rank ((1 - pr B) * x) := by simp [excess_eq_rank_projection, rank, projection_im_eq_supp]

theorem le_rank_mul (x y : N) : rank x + rank y - 1 ≤ rank (x * y) := by
  rw [← rk_im (x * y), ← smul_im, rk_smul]; linarith [rk_le_rk_add_excess (im y) (null x), rk_im y, rk_null x]

theorem excess_smul_le₂ (x : N) (A B : Sp N) : exc (x • A) (x • B) ≤ exc A B := by
  rw [exc, ← smul_sup, rk_smul, rk_smul, exc, exc, sup_assoc]
  exact le_of_eq_of_le (by rw [exc, ← sup_sup_distrib_right, sup_assoc]; ring) (excess_sup_right_le A B (null x))

theorem dist_smul_le (x : N) (A B : Sp N) : dist (x • A) (x • B) ≤ dist A B := add_le_add (excess_smul_le₂ ..) (excess_smul_le₂ ..)
instance : ContinuousConstSMul N (Sp N) := ⟨fun x => (LipschitzWith.mk_one (dist_smul_le x)).continuous⟩

theorem excess_smul_smul_le (x y : N) (A : Sp N) : exc (x • A) (y • A) ≤ rk ((x - y) • A) := by
  nth_grw 1 [← sub_add_cancel x y, add_smul_le, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂]

theorem dist_im_le (x y : N) : dist (im x) (im y) ≤ 2 * rank (x - y) := by
  simpa [dist_eq_excess_add_excess, two_mul, rank_sub_rev y x] using add_le_add (excess_smul_smul_le x y ⊤) (excess_smul_smul_le y x ⊤)

theorem dist_eq_rank (A B : Sp N) : dist A B = rank (pr A - pr B) := by
  refine le_antisymm ?_ ?_
  · have e := mul_projection_null (pr A - pr B)
    have r := rk_null (pr A - pr B)
    generalize null (pr A - pr B) = C at e r
    rw [sub_mul, sub_eq_zero] at e
    have e' : pr (perp A) * pr C = pr (perp B) * pr C := by simp [sub_mul, e]
    have h {A B : Sp N} (e : pr A * pr C = pr B * pr C) : im (pr A * pr C) ≤ A ⊓ B :=
      le_inf (by grw [im_mul_le, image_projection]) (by grw [e, im_mul_le, image_projection])
    have := (rk_mono ((im_add_le _ _).trans (sup_le_sup (h e) (h e')))).trans (rk_sup_le ..)
    simp only [← add_mul, projection_perp, add_sub_cancel, one_mul, image_projection, ← perp_sup, rk_perp] at this
    rw [dist_eq_rk]; linarith
  · rw [dist_eq_excess_add_excess, excess_eq_rank_projection, excess_eq_rank_projection, ← rank_star (_ * pr B)]
    exact le_of_eq_of_le (congrArg rank (by simp [sub_mul, mul_sub])) (rank_sub_le _ _)

theorem nrm_sq_le_rank (x : N) : ‖x‖₂ ^ 2 ≤ rank x * ‖x‖ ^ 2 := by
  rw [rank, ← nrm_proj (isProj_supp x), ← mul_pow]; exact pow_le_pow_left₀ (by simp) (by simpa using nrm_mul_le' (supp x) x) 2

theorem rk_inf_le_tr (A B : Sp N) : rk (A ⊓ B) ≤ tr (pr A * pr B) := by
  simpa [le_iff_pr_mul_pr.1 (inf_le_left : A ⊓ B ≤ A)] using tr_mul_mono (projection_nonneg A) (projection_le_projection_iff.2 (inf_le_right : A ⊓ B ≤ B))

theorem l2Norm_pr_sub_sq (A B : Sp N) : ‖pr A - pr B‖₂ ^ 2 = rk A + rk B - 2 * tr (pr A * pr B) := by
  simp [nrm_sq, mul_sub, sub_mul, tr_comm (pr B) (pr A)]; ring

theorem l2Norm_pr_sub_sq_le_dist (A B : Sp N) : ‖pr A - pr B‖₂ ^ 2 ≤ dist A B := by
  rw [l2Norm_pr_sub_sq, dist_eq_rk]; linarith [rk_inf_le_tr A B, rk_sup_add_inf A B]

theorem pr_inf_of_commute (h : Commute (pr A) (pr B)) : pr (A ⊓ B) = pr A * pr B := by
  have l : im (pr A * pr B) ≤ A ⊓ B := le_inf (by grw [im_mul_le, image_projection]) (by grw [h.eq, im_mul_le, image_projection])
  rw [← im_le.1 l]; exact star_injective (by simp [mul_assoc, le_iff_pr_mul_pr.1 (inf_le_left : A ⊓ B ≤ A), le_iff_pr_mul_pr.1 (inf_le_right : A ⊓ B ≤ B)])

theorem pr_sup_of_le_perp (h : A ≤ perp B) : pr (A ⊔ B) = pr A + pr B := by
  have e := le_perp.1 h; have e' := le_perp.1 (le_perp_comm.1 h)
  rw [← perp_perp (A ⊔ B), perp_sup, projection_perp, pr_inf_of_commute] <;> simp [commute_iff_eq, mul_sub, sub_mul, e, e'] <;> abel

omit [Constants N] in
theorem rank_of_isUnit (h : IsUnit x) : rank x = 1 := (rank_le_one x).antisymm (by simpa using rank_mul_le_left x ↑h.unit⁻¹)

section
variable (h : rank x = 1)
include h

theorem null_eq_bot : null x = ⊥ := rk_eq_zero.1 (by simp [h])
theorem rk_smul_eq (A : Sp N) : rk (x • A) = rk A := by simp [rk_smul, null_eq_bot h]
theorem excess_smul₃ (A B : Sp N) : exc (x • A) (x • B) = exc A B := by simp only [exc, ← smul_sup, rk_smul_eq h]
theorem dist_smul_eq (A B : Sp N) : dist (x • A) (x • B) = dist A B := by simp only [dist_eq_excess_add_excess, excess_smul₃ h]
theorem smul_le_smul_iff : x • A ≤ x • B ↔ A ≤ B := by rw [← excess_eq_zero₂, excess_smul₃ h, excess_eq_zero₂]
theorem pre_smul (A : Sp N) : pre x (x • A) = A := eq_of_forall_le_iff fun _ => (gc_pre x ..).symm.trans (smul_le_smul_iff h)

theorem smul_pre (A : Sp N) : x • pre x A = A := eq_of_le_of_rk_le ((gc_pre x).l_u_le A) <| by
  grw [rk_smul_eq h, pre, rk_null, rank_mul_le_left, ← projection_perp, rank_projection]; simp

def smulIso : Sp N ≃o Sp N := ⟨⟨(x • ·), pre x, pre_smul h, smul_pre h⟩, smul_le_smul_iff h⟩

theorem smul_inf (A B : Sp N) : x • (A ⊓ B) = x • A ⊓ x • B := (smulIso h).map_inf A B

end

theorem projection_unitary_smul (h : x ∈ unitary N) (A : Sp N) : pr (x • A) = x * pr A * star x := by
  rw [smul_def, ← im_mul_star, star_mul, star_projection, ← mul_assoc, mul_assoc x, projection_mul_self₂]
  exact projection_im_of_isStarProjection ((isStarProjection_pr A).map (Unitary.conjStarAlgAut ℂ N ⟨x, h⟩))

end GaussianFoundations.Existence
