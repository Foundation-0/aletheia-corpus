import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Matrix
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Subspace

noncomputable section
namespace GaussianFoundations.Existence
open Matrix
variable {N : Type} [Hermitian N] {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype κ] in
theorem _root_.GaussianFoundations.Mat.app_eq_mulVec {R : Type} [Ring R] (m : Mat ι κ) (v : ι → R) : m.app v = m.over R *ᵥ v := by
  ext; simp [Mat.app, Mat.over, mulVec, dotProduct, Finsupp.linearCombination_apply, Finsupp.sum_fintype]

omit [Fintype κ] [Fintype μ] in
theorem _root_.GaussianFoundations.Mat.over_mul {R : Type} [Ring R] (m : Mat ι κ) (f : Matrix ι μ R) : m.over R * f = .of fun i j => m.app (f · j) i := by
  simp only [Mat.app_eq_mulVec]; rfl

omit [Fintype κ] [Fintype μ] in
@[simp] theorem _root_.GaussianFoundations.Mat.pull_over_mul {R : Type} [Ring R] (e : κ → ι) (f : Matrix ι μ R) : (Mat.pull e).over R * f = f.submatrix e id := by
  ext; simp [Mat.over_mul]

theorem matrixRangeProjection_move (g) (f : Matrix ι κ N) : matrixRangeProjection (f.map (move g)) = (matrixRangeProjection f).map (move g) := by
  have m {κ : Type} (y : Matrix ι ι N) (f : Matrix ι κ N) : y.map (move g) * f.map (move g) = (y * f).map (move g) := by ext; simp [mul_apply]
  have z {κ : Type} (f : Matrix ι κ N) : f.map (move g) = 0 ↔ f = 0 := by simp [← Matrix.ext_iff]
  refine (matrixRangeProjection_congr fun y => ?_).trans (matrixRangeProjection_proj ⟨by rw [IsIdempotentElem, m, (isProj_matrixRangeProjection f).1], IsHermitian.map (isProj_matrixRangeProjection f).2 _ (map_star _)⟩)
  rw [show y = (y.map (move (N := N) g).symm).map (move g) by ext; simp, m, m, z, z, mul_matrixRangeProjection_eq_zero]

@[simp] theorem mrank_move (g) (f : Matrix ι κ N) : mrank (f.map (move g)) = mrank f := by simp [mrank, matrixRangeProjection_move, mτ_apply]

variable [Constants N] {A B : (k N).Sub ι} {f : Matrix ι κ N} {g : Matrix ι μ N}

@[simp] theorem star_proj (A : (k N).Sub ι) : (proj A)ᴴ = proj A := (Constants.isProj A).2
@[simp] theorem proj_mul_self (A : (k N).Sub ι) : proj A * proj A = proj A := (Constants.isProj A).1
theorem proj_injective : Function.Injective (proj : (k N).Sub ι → _) := fun _ _ h => by simp [le_antisymm_iff, le_iff_proj, h]

theorem proj_image (f : Matrix ι κ N) : proj (image f) = matrixRangeProjection f := by
  obtain ⟨A, e⟩ := Constants.exists_proj (isProj_matrixRangeProjection f)
  have h : IsLeast {A | proj A * f = f} A := ⟨by simp [e], fun B h => by rwa [le_iff_proj, e, mul_matrixRangeProjection_eq]⟩
  rwa [image, (Classical.epsilon_spec ⟨A, h⟩).unique h]

theorem image_le : image f ≤ A ↔ proj A * f = f := by rw [le_iff_proj, proj_image, mul_matrixRangeProjection_eq]
@[simp] theorem image_proj (A : (k N).Sub ι) : image (proj A) = A := proj_injective (by rw [proj_image, matrixRangeProjection_proj (Constants.isProj A)])
@[simp] theorem image_matrixRangeProjection (f : Matrix ι κ N) : image (matrixRangeProjection f) = image f := by rw [← proj_image, image_proj]
@[simp] theorem proj_image_mul (f : Matrix ι κ N) : proj (image f) * f = f := image_le.1 le_rfl
@[simp] theorem rk_image (f : Matrix ι κ N) : rk (image f) = mrank f := by simp [Constants.rk_eq, proj_image, mrank, mτ_apply, tr_def]
@[simp] theorem mrank_proj_eq (A : (k N).Sub ι) : mrank (proj A) = rk A := by rw [← rk_image, image_proj]
theorem image_mul_le (f : Matrix ι κ N) (g : Matrix κ μ N) : image (f * g) ≤ image f := by simp [image_le, ← Matrix.mul_assoc]
theorem image_le_image (h : ∀ y : Matrix ι ι N, y * g = 0 → y * f = 0) : image f ≤ image g := by rw [image_le, proj_image, matrixRangeProjection_mul_of h]
@[simp] theorem image_eq_bot : image f = ⊥ ↔ f = 0 := by rw [← rk_eq_zero, rk_image, mrank_eq_zero]
@[simp] theorem image_zero : image (0 : Matrix ι κ N) = ⊥ := by simp
@[simp] theorem image_one [DecidableEq ι] : image (1 : Matrix ι ι N) = ⊤ := by simpa using image_mul_le (1 : Matrix ι ι N) (proj ⊤)
@[simp] theorem proj_bot : proj (⊥ : (k N).Sub ι) = 0 := image_eq_bot.1 (image_proj _)
@[simp] theorem proj_top [DecidableEq ι] : proj (⊤ : (k N).Sub ι) = 1 := by simpa using proj_image_mul (1 : Matrix ι ι N)
@[simp] theorem image_neg (f : Matrix ι κ N) : image (-f) = image f := eq_of_forall_ge_iff (by simp [image_le])
theorem image_smul {a : ℂ} (h : a ≠ 0) (f : Matrix ι κ N) : image (a • f) = image f := eq_of_forall_ge_iff (by simp [image_le, h])
theorem image_smul_le (a : ℂ) (f : Matrix ι κ N) : image (a • f) ≤ image f := by simp [image_le]

theorem image_add_le (f g : Matrix ι κ N) : image (f + g) ≤ image f ⊔ image g := by
  rw [image_le, Matrix.mul_add, image_le.1 le_sup_left, image_le.1 le_sup_right]

theorem image_fromCols (f : Matrix ι κ N) (g : Matrix ι μ N) : image (fromCols f g) = image f ⊔ image g :=
  eq_of_forall_ge_iff (by simp [image_le, fromCols_ext_iff])

theorem image_submatrix (f : Matrix ι κ N) {e : μ → κ} (s : e.Surjective) : image (f.submatrix id e) = image f :=
  eq_of_forall_ge_iff (by simp [image_le, ← Matrix.ext_iff, mul_apply, s.forall])

theorem image_row (f : Matrix Unit κ N) : image f = Finset.univ.sup fun j => im (f () j) :=
  eq_of_forall_ge_iff (by simp [image_le, im_le, pr, ← Matrix.ext_iff, mul_apply, Unique.forall_iff])

theorem image_unit (f : Matrix Unit Unit N) : image f = im (f () ()) := by simp [image_row]
theorem perm_image (g) (f : Matrix ι κ N) : perm g (image f) = image (f.map (move g)) := proj_injective (by simp [Constants.proj_perm, proj_image, matrixRangeProjection_move])
theorem mrank_add_le (f g : Matrix ι κ N) : mrank (f + g) ≤ mrank f + mrank g := by simpa using (rk_mono (image_add_le f g)).trans (rk_sup_le ..)

theorem exc_image_le_mrank_sub (f g : Matrix ι κ N) : exc (image f) (image g) ≤ mrank (f - g) := by
  nth_grw 1 [← sub_add_cancel f g, image_add_le, excess_sup_le₂, excess_self₃, add_zero, excess_le_rk₂, rk_image]

theorem on_iff_proj {S} : On S A ↔ ∀ i j, proj A i j ∈ alg S := by
  have e g : perm g A = A ↔ ∀ i j, move g (proj A i j) = proj A i j := by simp [← proj_injective.eq_iff, Constants.proj_perm, ← Matrix.ext_iff]
  refine ⟨fun ⟨T, l, c, h⟩ i j => ⟨T, l, c, fun g f => (e g).1 (h g f) i j⟩, fun h => ?_⟩
  choose T l c h using h
  exact ⟨⋃ i, ⋃ j, T i j, by simpa, by simpa, fun g f => (e g).2 fun i j => h i j g fun s m => f s (Set.mem_iUnion₂.2 ⟨i, j, m⟩)⟩

theorem on_image {S} (h : ∀ i j, f i j ∈ alg S) : On S (image f) := by
  choose T l c h using h
  exact ⟨⋃ i, ⋃ j, T i j, by simpa, by simpa, fun g e => by
    rw [perm_image]; congr 1; ext i j; exact h i j g fun s m => e s (Set.mem_iUnion₂.2 ⟨i, j, m⟩)⟩

def push (f : Matrix κ ι N) (A : (k N).Sub ι) : (k N).Sub κ := image (f * proj A)

open Classical in
def kernel (f : Matrix κ ι N) : (k N).Sub ι := image (1 - matrixRangeProjection fᴴ)

def pull (f : Matrix ι κ N) (A : (k N).Sub ι) : (k N).Sub κ := kernel (proj A * f - f)

theorem push_image (g : Matrix μ ι N) (f : Matrix ι κ N) : push g (image f) = image (g * f) := proj_injective (by simp [push, proj_image])
theorem push_push (g : Matrix μ κ N) (f : Matrix κ ι N) (A) : push g (push f A) = push (g * f) A := (push_image ..).trans (by rw [← Matrix.mul_assoc, push])
@[simp] theorem push_top (f : Matrix ι κ N) : push f ⊤ = image f := by classical simp [push]
theorem map_eq_push (m : Mat ι κ) (A : (k N).Sub ι) : A.map m = push (m.over N) A := eq_of_forall_ge_iff fun _ => Constants.map_le_iff.trans image_le.symm
theorem map_image (m : Mat ι μ) (f : Matrix ι κ N) : (image f).map m = image (m.over N * f) := by rw [map_eq_push, push_image]
theorem image_le_comap {m : Mat ι μ} {A} : image f ≤ A.comap m ↔ image (m.over N * f) ≤ (A : (k N).Sub μ) := by rw [← Lin.Sub.map_le_iff, map_image]

theorem image_le_kernel {g : Matrix μ ι N} : image f ≤ kernel g ↔ g * f = 0 := by
  classical simp [image_le, kernel, proj_image, matrixRangeProjection_proj (isProj_matrixRangeProjection gᴴ).one_sub, Matrix.sub_mul, matrixRangeProjection_mul_eq_zero]

theorem le_kernel {g : Matrix μ ι N} : A ≤ kernel g ↔ g * proj A = 0 := by rw [← image_le_kernel, image_proj]
@[simp] theorem pull_bot (f : Matrix ι κ N) : pull f ⊥ = kernel f := eq_of_forall_le_iff (by simp [pull, le_kernel])

theorem gc_pull (f : Matrix κ ι N) : GaloisConnection (push f) (pull f) := fun A B => by
  rw [push, image_le, pull, le_kernel, Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc]

@[gcongr] theorem push_mono (f : Matrix κ ι N) (h : A ≤ B) : push f A ≤ push f B := (gc_pull f).monotone_l h
theorem comap_eq_pull (m : Mat κ ι) (A : (k N).Sub ι) : A.comap m = pull (m.over N) A := (Lin.Sub.gc m).u_unique (gc_pull _) (map_eq_push m)

theorem image_inf_kernel [DecidableEq κ] (g : Matrix μ ι N) (f : Matrix ι κ N) : image f ⊓ kernel g = image (f * (1 - matrixRangeProjection (g * f)ᴴ)) ∧
    mrank (g * f) = exc (image f) (kernel g) := by
  classical
  have key (A : (k N).Sub ι) : mrank (g * proj A) = exc A (kernel g) := by
    have : A ⊓ kernel g = push (proj A) (kernel (g * proj A)) := le_antisymm
      (by rw [← image_proj (A ⊓ _), ← le_iff_proj.1 inf_le_left]
          exact push_mono _ (by rw [le_kernel, Matrix.mul_assoc, le_iff_proj.1 inf_le_left, le_kernel.1 inf_le_right]))
      (le_inf (by grw [push, image_mul_le, image_proj]) (by rw [push, image_le_kernel, ← Matrix.mul_assoc, ← le_kernel]))
    rw [excess_eq_rank_sub_rank_inf₂, this, kernel, push_image, rk_image, mrank_exact]; simp
  have e := key (image f)
  rw [proj_image, mrank_mul_matrixRangeProjection] at e
  refine ⟨(eq_of_le_of_rk_le (le_inf (image_mul_le ..) ?_) ?_).symm, e⟩
  · rw [image_le_kernel, ← Matrix.mul_assoc, Matrix.mul_sub, mul_matrixRangeProjection]; simp
  · rw [rk_image, mrank_exact, e, excess_eq_rank_sub_rank_inf₂]; simp

theorem rk_push (f : Matrix κ ι N) (A) : rk (push f A) = exc A (kernel f) := by classical simp [push, (image_inf_kernel f (proj A)).2]
theorem rk_kernel (f : Matrix κ ι N) : rk (kernel f) = Fintype.card ι - mrank f := by rw [← rk_image, ← push_top, rk_push, excess_eq_rank_sub_rank_inf₂]; simp

theorem excess_push_le (f : Matrix κ ι N) (A B) : exc (push f A) (push f B) ≤ exc A B := by
  rw [exc, ← (gc_pull f).l_sup, rk_push, rk_push, exc, exc, sup_assoc]
  exact le_of_eq_of_le (by rw [exc, ← sup_sup_distrib_right, sup_assoc]; ring) (excess_sup_right_le A B (kernel f))

theorem dist_push_le (f : Matrix κ ι N) (A B) : dist (push f A) (push f B) ≤ dist A B := add_le_add (excess_push_le ..) (excess_push_le ..)

end GaussianFoundations.Existence
