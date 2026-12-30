import PCurvature.Basic.FundamentalMatrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

namespace PCurvatureTheory.Reduce
open Polynomial Matrix
open scoped PowerSeries

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem algebraMap_eq (f : K[X]) : algebraMap K[X] K⟦X⟧ f = f := by
  simp [PowerSeries.algebraMap_apply']

theorem smul_eq (f : K[X]) (y : K⟦X⟧) : f • y = f * y := by rw [Algebra.smul_def, algebraMap_eq]

def fibre : (ι → K[X]) →ₗ[K] ι → K := (lcoeff K 0).compLeft ι

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem fibre_apply (h : ι → K[X]) (i : ι) : fibre h i = (h i).coeff 0 := rfl

def step (S : Sys K ι) : (ι → K[X]) →ₗ[K] ι → K[X] :=
  S.q • derivative.compLeft ι + S.A.vecMulLinear.restrictScalars K

variable [CharZero K] (S : Sys K ι)

def sol (c : ι → K) : ι → K⟦X⟧ := S.fund *ᵥ fun j => PowerSeries.C (c j)

theorem derivative_sol (c : ι → K) (i : ι) :
    (S.q : K⟦X⟧) * PowerSeries.derivative (sol S c i) = ∑ j, (S.A i j : K⟦X⟧) * sol S c j :=
  congrFun₂ (S.solves_fund.mul_const (Matrix.of fun j (_ : Unit) => c j)) i ()

def pair (c : ι → K) : (ι → K[X]) →ₗ[K[X]] K⟦X⟧ := Fintype.linearCombination K[X] (sol S c)

theorem pair_apply (c : ι → K) (h : ι → K[X]) : pair S c h = ∑ i, (h i : K⟦X⟧) * sol S c i := by
  simp only [pair, Fintype.linearCombination_apply, smul_eq]

theorem constantCoeff_sol (c : ι → K) (i : ι) : PowerSeries.constantCoeff (sol S c i) = c i := by
  have (j : ι) : PowerSeries.constantCoeff (S.fund i j) = (1 : Matrix ι ι K) i j := congrFun₂ S.constantCoeff_fund i j
  simp [sol, mulVec, dotProduct, this, one_apply]

theorem derivative_pair (c : ι → K) (h : ι → K[X]) :
    (S.q : K⟦X⟧) * PowerSeries.derivative (pair S c h) = pair S c (step S h) := by
  have : step S h = S.q • (fun i => derivative (h i)) + ∑ i, h i • S.A i := by
    rw [← vecMul_eq_sum]; rfl
  rw [this, map_add, map_smul, map_sum, pair_apply, pair_apply, map_sum, smul_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, pair_apply, ← derivative_sol, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq, smul_eq_mul, smul_eq_mul]
  ring

theorem pair_eq_zero (c : ι → K) (W : Set (ι → K[X])) (hW : ∀ h ∈ W, step S h ∈ W ∧ fibre h ⬝ᵥ c = 0) :
    ∀ h ∈ W, pair S c h = 0 := by
  have hq : IsUnit (S.q : K⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using S.unit)
  have (n : ℕ) : ∀ h ∈ W, PowerSeries.X ^ n ∣ pair S c h := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h hh
      have := ih _ (hW h hh).1
      rw [← derivative_pair, hq.dvd_mul_left] at this
      rw [PowerSeries.X_pow_dvd_iff] at this ⊢
      rintro (_ | m) hm
      · simpa [pair_apply, constantCoeff_sol, dotProduct] using (hW h hh).2
      · simpa [PowerSeries.coeff_derivative, Nat.cast_add_one_ne_zero] using this m (by omega)
  exact fun h hh => PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (this (n + 1) h hh) n n.lt_succ_self

theorem map_fibre (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) (W : Submodule K (ι → K[X])) (hW : ∀ h ∈ W, step S h ∈ W)
    {h : ι → K[X]} (hh : h ∈ W) (h0 : h ≠ 0) : W.map fibre = ⊤ := by
  by_contra ht
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ht)
  obtain ⟨c, hc⟩ : ∃ c, ∀ v, f v = v ⬝ᵥ c := ⟨fun i => f fun j => if i = j then 1 else 0, f.pi_apply_eq_sum_univ⟩
  exact h0 (hS c (fun h => hf (LinearMap.ext fun v => by simp [hc, h])) h
    (pair_eq_zero S c W (fun g hg => ⟨hW g hg, (hc _).symm.trans (hk ⟨g, hg, rfl⟩)⟩) h hh))

theorem schur [IsAlgClosed K] (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) (N : Submodule K[X] (ι → ι → K[X]))
    (hN : ∀ G ∈ N, (fun j => step S (G j)) ∈ N) {a b : ι} (hab : ∀ G ∈ N, G a = 0 → G b = 0) {H : ι → ι → K[X]} (hH : H ∈ N)
    (ha : H a ≠ 0) : ∃ t : K, H b = t • H a := by
  have : Nonempty ι := ⟨a⟩
  have top := map_fibre S hS ((N.map (LinearMap.proj a)).restrictScalars K) (by rintro _ ⟨G, hG, rfl⟩; exact ⟨_, hN G hG, rfl⟩) (h := H a) ⟨H, hH, rfl⟩ ha
  have (i : ι) : ∃ G ∈ N, fibre (G a) = (1 : Matrix ι ι K) i := by
    obtain ⟨_, ⟨G, hG, rfl⟩, h⟩ := top.ge (Submodule.mem_top (x := (1 : Matrix ι ι K) i))
    exact ⟨G, hG, h⟩
  choose w hw hw0 using this
  let W : Matrix ι ι K[X] := .of fun i => w i a
  let B : Matrix ι ι K := .of fun i => fibre (w i b)
  have hW : (constantCoeff (R := K)).mapMatrix W = 1 := Matrix.ext fun i j => by simpa [W] using congrFun (hw0 i) j
  have hd : W.det.coeff 0 = 1 := by rw [← constantCoeff_apply, RingHom.map_det, hW, det_one]
  have hA (i j : ι) : (W.adjugate i j).coeff 0 = (1 : Matrix ι ι K) i j := by
    rw [← adjugate_one, ← hW, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, map_apply, constantCoeff_apply]
  have graph (G) (hG : G ∈ N) : fibre (G b) = fibre (G a) ᵥ* B := by
    have := hab (W.det • G - ∑ i, (G a ᵥ* W.adjugate) i • w i) (sub_mem (N.smul_mem _ hG) (sum_mem fun i _ => N.smul_mem _ (hw i))) (by
      have := vecMul_eq_sum (G a ᵥ* W.adjugate) W
      rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one] at this
      rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero, Pi.smul_apply, this]
      exact Finset.sum_congr rfl fun i _ => (Pi.smul_apply _ (w i) a).symm)
    ext j
    simpa [sub_eq_zero, hd, hA, vecMul, dotProduct, one_apply, B] using congrArg (fun h => (h j).coeff 0) this
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue B.mulVecLin
  obtain ⟨c, hc⟩ := ht.exists_hasEigenvector
  have hB : B *ᵥ c = t • c := hc.apply_eq_smul
  refine ⟨t, sub_eq_zero.1 (hS c hc.2 (H b - t • H a) ?_)⟩
  refine pair_eq_zero S c {h | ∃ G ∈ N, G b - t • G a = h} ?_ _ ⟨H, hH, rfl⟩
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨⟨_, hN G hG, by simp⟩, by simp [graph G hG, ← dotProduct_mulVec, hB]⟩

theorem irred_of_pair [IsAlgClosed K] (hS : ∀ c ≠ 0, ∀ h, pair S c h = 0 → h = 0) : S.Irred := by
  have col (j : ι) (h : ι → K[X]) : pair S (Pi.single j 1) h = ∑ i, (h i : K⟦X⟧) * S.fund i j := by
    simp [pair_apply, sol, mulVec, dotProduct, Pi.single_apply]
  have (s : Finset ι) : ∀ H : ι → ι → K[X], ∑ j ∈ s, pair S (Pi.single j 1) (H j) = 0 → ∀ j ∈ s, H j = 0 := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      let N : Submodule K[X] (ι → ι → K[X]) := LinearMap.ker (∑ j ∈ insert a s, pair S (Pi.single j 1) ∘ₗ LinearMap.proj j)
      have mem (G) : G ∈ N ↔ ∑ j ∈ insert a s, pair S (Pi.single j 1) (G j) = 0 := by simp [N]
      have hab (b) (hb : b ∈ insert a s) (G) (hG : G ∈ N) (h0 : G a = 0) : G b = 0 :=
        (Finset.mem_insert.1 hb).elim (· ▸ h0) (ih G (by simpa [mem, has, h0] using hG) b)
      refine fun H hH b hb => hab b hb H ((mem H).2 hH) (by_contra fun ha => ?_)
      have (b) (hb : b ∈ insert a s) := schur S hS N (fun G hG => by
        simp only [mem, ← derivative_pair, ← Finset.mul_sum, ← map_sum, (mem G).1 hG, map_zero, mul_zero]) (hab b hb) ((mem H).2 hH) ha
      choose! t ht using this
      refine ha (hS (fun j => if j ∈ insert a s then t j else 0) (fun h => ha ?_) _ (Eq.trans ?_ hH))
      · rw [ht a (by simp), show t a = 0 by simpa using congrFun h a, zero_smul]
      · simp only [col]
        rw [pair_apply, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [sol, mulVec, dotProduct, apply_ite PowerSeries.C, map_zero, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ht j hj, Pi.smul_apply, smul_eq_C_mul, Polynomial.coe_mul, coe_C]
        ring
  intro h hh
  exact Matrix.ext fun i j => congrFun (this .univ (fun j i => h i j) (by simp only [col]; rwa [Finset.sum_comm]) j (by simp)) i

end PCurvatureTheory.Reduce
