module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
open HCone
namespace PointEval
open Arith HarderNarasimhan PP.Sub

theorem exists_split_mulLin {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * mulLin α β e = 1 := by
  have low : ((mulLin α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [mulLin]
    · have : (i : ℕ) < j := hij
      simp [mulLin, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((mulLin α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [mulLin]
    · have : (j : ℕ) < i := hij
      simp [mulLin, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have rows : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * mulLin α β e = ((mulLin α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (selectionMatrix₂ ℤ f) _).trans (by rw [selectionMatrix_mul₂, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := rows Fin.succ
  obtain ⟨s', hs'⟩ := rows Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem formMat_split {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    formMat g.adjugate e * formMat g e = 1 := by
  rw [← formMat_mul, Matrix.mul_adjugate, hg, one_smul, formMat_one]

theorem intCastMatrix_evRow (p : ℤ × ℤ) (e : ℕ) : intCastMatrix₂ ℚ (evRow p e) = evRow (qq p) e :=
  evRow_map (Int.castRingHom ℚ) p e

theorem intCastMatrix_mulLin (α β : ℤ) (e : ℕ) : intCastMatrix₂ ℚ (mulLin α β e) = mulLin (α : ℚ) β e :=
  mulLin_map (Int.castRingHom ℚ) α β e

theorem intCastMatrix_formMat (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : intCastMatrix₂ ℚ (formMat g e) = formMat (intCastMatrix₂ ℚ g) e :=
  formMat_map (Int.castRingHom ℚ) g e

theorem act_mem {R : Type} [CommRing R] {M : PP.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => act M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => act M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [act_apply]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem {R : Type} [CommRing R] {M : PP.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map {R : Type} [CommRing R] {M : PP.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [act_smul, act_one]⟩

variable {A : Arith} {k : ℕ} (E : IntegerNodeData A k) {p : ℤ × ℤ}

theorem cast_u (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.lin v (qq p) := by
  simp [IntegerNodeData.u, Data.lin, E.cast, intCastMatrix₂, qq]

theorem u_ne_zero (hp : E.Off (qq p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← cast_u, h, Int.cast_zero])

theorem ker_evRow (hp : E.Off (qq p)) (j : ℕ) :
    ker (evRow p (j + 1)) (E.Gam (j + 1)) = img (mulLin p.2 (-p.1) j) (E.Gam j) := by
  have off : E.Off (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [qq, Prod.ext_iff] using h
    · simp only [Data.lin, qq, Int.cast_neg] at h ⊢
      linarith
  rw [ker, img, intCastMatrix_evRow, comap_evRow_bot hp.1, intCastMatrix_mulLin, ← E.Gam_comap off j, map_comap, inf_comm,
    Int.cast_neg]
  rfl

theorem img_evRow (hp : E.Off (qq p)) (j : ℕ) :
    img (evRow p (j + 1)) (E.Gam (j + 1)) = (E.fib (qq p)).step (E.RR - j) := by
  have idx : E.idx (E.RR - j) = j + 1 := by
    rw [Data.idx, show (E.RR - j : ℝ) = ((E.RR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.fib_step hp, img, intCastMatrix_evRow]
  exact congrArg (fun e => (E.Gam e).map (evRow (qq p) e)) idx.symm

theorem intLab_fib (hp : E.Off (qq p)) : IsIntegerLabel (E.fib (qq p)) E.RR := E.hnCurve_fiber_of_off hp ▸ E.intLab_fib hp.1

theorem mean_fib (hp : E.Off (qq p)) : (E.fib (qq p)).mean = ∑ v, (E.z v).mean :=
  E.hnCurve_fiber_of_off hp ▸ E.mean_fib hp.1

theorem sum_Ioc_eq_sum_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem sum_length_step {y : A.M.F} {R : ℕ} (hy : IsIntegerLabel y R) :
    ∑ j ∈ Finset.range (2 * R), FiniteLengthSystem.lg (y.step (R - j)) = R + y.mean := by
  rw [← hy.mean_eq, A.mass, mul_one, add_comm]

theorem sum_sum_range (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_length_Gamma_sub (hp : E.Off (qq p)) :
    ∑ j ∈ Finset.range (2 * E.RR), (FiniteLengthSystem.lg (E.Gam j) - j * FiniteLengthSystem.lg ((E.fib (qq p)).step (E.RR - j))) =
      nrm (E.fib (qq p)) ^ 2 - E.RR ^ 2 := by
  simp only [E.length_Gamma_eq_sum_hnCurve_steps hp.1, E.hnCurve_fiber_of_off hp]
  rw [(intLab_fib E hp).nrm_sq, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_sum_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_mean_le {y : A.M.F} {R : ℕ} (hy : IsIntegerLabel y R) : |y.mean| ≤ R := by
  have sum := sum_length_step hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), FiniteLengthSystem.lg (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => FiniteLengthSystem.length_nonneg₃ _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => FiniteLengthSystem.lg (y.step (R - j))) 1
    fun _ _ => (FiniteLengthSystem.length_mono₂ le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem norm_centering_le_of_isIntegerLabel {y : A.M.F} {R : ℕ} (hy : IsIntegerLabel y R) : nrm y.ctr ≤ R := by
  have hy' := mesh_iff_intLab.2 hy
  have within : y.Within R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : mass (A.M.Sub Unit) = 1 := A.mass
  exact (Fil.norm_centered_le one y).trans (within.nrm_le R.cast_nonneg one.le)

end PointEval
end AbcFoundations
