module

public import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Rate
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey
import AbcConjecture.Foundations.Spectral.Degeneration.TensorPower

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : PFun P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private def coeffImage (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ :=
  (polyImage A t x).coeff k

private theorem coeffImage_apply (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) (t : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    coeffImage A k t x = ∑ z : ∀ v, Y v, ((∏ v, A v (x v) (z v)).coeff k : ℤ) * t z := by
  simp only [coeffImage, polyImage, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, ← Polynomial.map_prod,
    Polynomial.coeff_map, eq_intCast]

private theorem val_coeffImage_le (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (t : (∀ v, Y v) → ℚ) :
    F.val (at' (coeffImage A k t) y) ≤ F.val (at' t y) + F.g y * Real.log (N + 1) := by
  have hlog : 0 ≤ F.g y * Real.log (N + 1) := mul_nonneg (F.g_nonneg y) (Real.log_nonneg (by simp))
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [F.onePlace _ y fun u => hV.elim u, F.onePlace t y fun u => hV.elim u]
    simpa using hlog
  by_cases h0 : coeffImage A k t = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg _) hlog
  have hsum : coeffImage A k t = ∑ j : Fin (N + 1), (Tell.lag j).coeff k •
      tensorImage (fun v a b => ((A v a b).map (Int.castRingHom ℚ)).eval (Tell.node j)) t := funext fun x => by
    have hdeg : (polyImage A t x).natDegree < N + 1 := by
      refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_)
      rw [← Polynomial.map_prod]
      exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_map_le.trans (hN x z))
    rw [coeffImage, Tell.coeff_eq_sum_eval _ hdeg, Finset.sum_apply]
    exact sum_congr rfl fun j _ => congrArg _ (Tell.eval_polyImage (fun v a b => (A v a b).map (Int.castRingHom ℚ)) t x _)
  rw [hsum] at h0 ⊢
  simpa using F.sum_le _ y (s := F.val (at' t y)) (fun j _ => F.res ((Res.smul _ _).trans ⟨_, fun _ => rfl⟩) y) h0

variable (hG : F.g y ≤ G) (hG0 : 0 < G)
include hG hG0

private theorem HasDec.coeffImage (A : ∀ v, X v → Y v → Polynomial ℤ) (k : ℕ) {N : ℕ}
    (hN : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), (∏ v, A v (x v) (z v)).natDegree ≤ N) (h : HasDec F ℓ G y T r) :
    HasDec F ℓ G y (coeffImage A k T) (r + G * Real.log (N + 1)) := by
  refine (h.map hG0 (Tiling.coeffImage A k) (k := 0) (c := G * Real.log (N + 1)) (fun _ t => funext fun x => ?_)
    (fun m t ht => by simpa using ht.of_int_comb _ (coeffImage_apply A k t)) fun t => ?_).mono hG0 (by simp)
  · simp only [coeffImage_apply, Finset.sum_apply, mul_sum]
    exact sum_comm
  · exact (val_coeffImage_le A k hN t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp))))

theorem HasDec.cl_le_of_isLowest {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsLowest A e S T) (h0 : S ≠ 0)
    (h : HasDec F ℓ G y T r) : cl F ℓ G S y ≤ r := by
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : (∀ v, X v) × ∀ v, Y v => (∏ v, A v (p.1 v) (p.2 v)).natDegree
  refine le_of_forall_log (C := G) (n := D) fun n _ => HasDec.mul_cl_le hG0 ?_ h0
  have hn := (h.pw hG0 n).coeffImage hG hG0 (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i))
    (e * n) (N := n * D) fun x z => by
      rw [Finset.prod_comm]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      simpa using sum_le_sum fun i (_ : i ∈ univ) => hD (fun v => x v i, fun v => z v i)
  convert hn using 1
  exact funext fun x => (((hA.pw n) x _ le_rfl).trans (ite_eq_left rfl)).symm

omit hG hG0 in
theorem IsLowest.exists_isLowest_kronecker {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (hA : IsLowest A e S T) (U : (∀ v, Z v) → ℚ) :
    ∃ B : ∀ v, X v × Z v → Y v × Z v → Polynomial ℤ, IsLowest B e (kr S U) (kr T U) := by
  classical
  refine ⟨fun v a b => if a.2 = b.2 then A v a.1 b.1 else 0, isLowest_iff.2 fun x => ?_⟩
  obtain ⟨q, hq, hq0⟩ := isLowest_iff.1 hA fun v => (x v).1
  refine ⟨q * Polynomial.C (U fun v => (x v).2), ?_, by simp [hq0, kr]⟩
  rw [← mul_assoc, ← hq, polyImage, polyImage, sum_mul]
  refine (Fintype.sum_of_injective (fun (z : ∀ v, Y v) v => (z v, (x v).2))
    (fun z z' h => funext fun v => congrArg Prod.fst (congrFun h v)) _ _ (fun w hw => ?_) fun z => ?_).symm
  · obtain ⟨v, hv⟩ : ∃ v, (x v).2 ≠ (w v).2 :=
      not_forall.1 fun h => hw ⟨fun v => (w v).1, funext fun v => Prod.ext rfl (h v)⟩
    rw [prod_eq_zero (mem_univ v) (by simp [hv]), zero_mul]
  · simp [kr, mul_assoc]

end AbcFoundations.Tiling
