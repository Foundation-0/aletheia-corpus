/- Reading edition
Builds integer matrices that prepend an extra coordinate, defines prime-indexed relative
indices, and shows weighted subspace chains extend through one elimination step while
tracking total index and score.
-/

module
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.S.SplitMatrixActionRelations
public import P.Auxiliary.T.TransportEntropyBounds

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Sieve
open ArithmeticModel

section OptionEquivalence
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def someInclusionMatrix : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def extendVectorByOne (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def noneProjectionMatrix : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem extendVectorByOne_none (v : ι' → ℤ) : extendVectorByOne e v (e none) = 1 := by simp [extendVectorByOne]
theorem extendVectorByOne_some (v : ι' → ℤ) (j : ι') : extendVectorByOne e v (e (some j)) = v j := by simp [extendVectorByOne]

variable [Fintype ι']
theorem someInclusion_mulVec_none (u : ι' → ℤ) : (someInclusionMatrix e).mulVec u (e none) = 0 := by simp [someInclusionMatrix, Matrix.mulVec, dotProduct]
theorem someInclusion_mulVec_some (u : ι' → ℤ) (j : ι') : (someInclusionMatrix e).mulVec u (e (some j)) = u j := by
  simp only [someInclusionMatrix, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [e.injective.eq_iff, Ne.symm hi]) (by simp)]
  simp

def prependExtendedColumn {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (extendVectorByOne e v k) fun i => (someInclusionMatrix e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem prependExtendedColumn_zero (k : ι) : prependExtendedColumn e v w k 0 = extendVectorByOne e v k := rfl
theorem prependExtendedColumn_succ (k : ι) (i : Fin n) :
    prependExtendedColumn e v w k i.succ = (someInclusionMatrix e).mulVec (fun j => w j i) k := by simp [prependExtendedColumn]

theorem rowSupportSize_prepend_none : rowSupportSize (prependExtendedColumn e v w) (e none) = 1 := by
  simp [rowSupportSize, Fin.sum_univ_succ, prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_none, someInclusion_mulVec_none]
theorem rowSupportSize_prepend_some (j : ι') :
    rowSupportSize (prependExtendedColumn e v w) (e (some j)) = (if v j = 0 then 0 else 1) + rowSupportSize w j := by
  simp only [rowSupportSize, Fin.sum_univ_succ, prependExtendedColumn_zero, prependExtendedColumn_succ, extendVectorByOne_some, someInclusion_mulVec_some]

theorem sum_option_equiv [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end OptionEquivalence

variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.placeImage ℓ S') (A.placeImage ℓ S ⊔ SubmoduleModel.Sub.mapVector v (A.pl ℓ).T.o)

theorem lift_step_zero_le (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.placeImage ℓ S ≤ (A.pl ℓ).T.o.pow ι :=
  ArithmeticModel.lift_top2 (A := A) (ι := ι) ℓ ▸ (A.placeImage ℓ).monotone le_top

theorem frobeniusLift_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.placeImage ℓ (T.comap2 (intMatrixCast ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.placeImage ℓ T).comap2 s := by
  simpa [ArithmeticModel.lift_top2] using A.frobeniusLift_comap ℓ s ⊤ T

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : Split2 s r c d)
include h

theorem Split2.index_comap_map_eq_localTerm (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((mapIntMatrix s S).comap2 (intMatrixCast ℚ s)) S c = A.localMapDefect ℓ s S := by
  rw [index, frobeniusLift_comap, ← h.comap_map_eq2 _ (lift_step_zero_le ℓ S)]
  exact h.rel_pow_inf_comap _ _ (lift_step_zero_le ℓ _) _

theorem Split2.index_comap_mulVec (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.comap2 (intMatrixCast ℚ s)) (T.comap2 (intMatrixCast ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, index, frobeniusLift_comap, frobeniusLift_comap, ← h.pow_inf_comap_sup_vector]
  exact h.rel_pow_inf_comap _ _ (lift_step_zero_le ℓ _) _

theorem Split2.comap_map_eq_sup_mapVector (S : A.M.Sub ι) :
    (mapIntMatrix s S).comap2 (intMatrixCast ℚ s) = S ⊔ SubmoduleModel.Sub.mapVector (fun k => (c k : ℚ)) ⊤ := by
  have := (h.map5 (Int.castRingHom ℚ)).comap_map_eq2 (M := A.M.toSubmoduleModel) ⊤ (Z := S) (by rw [top_pow2]; exact le_top)
  rwa [top_pow2, top_inf_eq] at this

theorem Split2.comap_sup_mapVector (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ SubmoduleModel.Sub.mapVector (fun j => (u j : ℚ)) ⊤).comap2 (intMatrixCast ℚ s) =
      T.comap2 (intMatrixCast ℚ s) ⊔ SubmoduleModel.Sub.mapVector (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.map5 (Int.castRingHom ℚ)).pow_inf_comap_sup_vector (M := A.M.toSubmoduleModel) ⊤ T fun j => (u j : ℚ)
  rw [top_pow2, top_inf_eq, top_inf_eq] at this
  convert this using 3
  ext k; simp [Matrix.mulVec, dotProduct]

theorem Split2.dim_comap_eq_add_one (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    FiniteRankModel.size2 (M := A.M) (T.comap2 (intMatrixCast ℚ s)) = FiniteRankModel.size2 T + 1 := by
  rw [← A.mass]; exact (h.map5 (Int.castRingHom ℚ)).dim_comap_of_card_succ A.M hc T

end Step

structure WeightedChain (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ SubmoduleModel.Sub.mapVector (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  distancePotential : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (FiniteRankModel.size2 (T (i + 1)) - FiniteRankModel.size2 (T i)) -
    ∑ j, Real.log (c j + rowSupportSize v j : ℕ)

omit [Fintype ι] in
theorem sub_eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  sub_ext fun x => by simp [Subsingleton.elim x 0, zero_mem]

theorem WeightedChain.empty2 [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    WeightedChain S a c 0 0 (n := 0) 0 (fun _ => S) 0 :=
  ⟨rfl, fun i => i.elim0, sub_eq_of_isEmpty _ _, fun _ i => i.elim0, by simp, by simp⟩

theorem WeightedChain.prepend [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : Split2 s (someInclusionMatrix e) (extendVectorByOne e u) (noneProjectionMatrix e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : WeightedChain (mapIntMatrix s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    WeightedChain S a c (A.globalMapDefect s S + X) (y + a (e none) * (FiniteRankModel.size2 S - FiniteRankModel.size2 (mapIntMatrix s S)) - Real.log (1 + c (e none)))
      (prependExtendedColumn e u v) (fun i => i.rec S fun i _ => (T i).comap2 (intMatrixCast ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hc : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_option, Fintype.card_congr e]
  have hDimSucc (k : ℕ) : FiniteRankModel.size2 (M := A.M) ((T k).comap2 (intMatrixCast ℚ s)) = FiniteRankModel.size2 (T k) + 1 := hs.dim_comap_eq_add_one hc _
  refine ⟨rfl, fun i => ?_, ?_, fun j i hji => ?_, ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.val_zero, prependExtendedColumn_zero]
      exact h.first ▸ hs.comap_map_eq_sup_mapVector S
    · simp only [Fin.val_succ, prependExtendedColumn_succ]
      exact (congrArg _ (h.next i)).trans (hs.comap_sup_mapVector _ _)
  · show (T n).comap2 (intMatrixCast ℚ s) = ⊤
    rw [h.last, comap_top2]
  · obtain ⟨o, rfl⟩ := e.surjective j
    refine Fin.cases (fun hji => ?_) (fun i hji => ?_) i hji
    · rw [prependExtendedColumn_zero] at hji ⊢
      cases o with
      | none => simp [extendVectorByOne_none]
      | some j => rw [extendVectorByOne_some] at hji ⊢; exact hu j hji
    · rw [prependExtendedColumn_succ] at hji ⊢
      cases o with
      | none => exact absurd (someInclusion_mulVec_none e _) hji
      | some j => rw [someInclusion_mulVec_some] at hji ⊢; exact h.distancePotential j i hji
  · rw [h.ind, ArithmeticModel.globalMapDefect, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ]
    congr 2
    · simp only [Fin.val_zero, prependExtendedColumn_zero]
      exact (h.first ▸ hs.index_comap_map_eq_localTerm ℓ S).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_succ, prependExtendedColumn_succ]
      exact (hs.index_comap_mulVec ℓ _ _ _).symm
  · have hm (j : κ) : ((c (e (some j)) + rowSupportSize (prependExtendedColumn e u v) (e (some j)) : ℕ) : ℝ) =
        ((c (e (some j)) + if u j = 0 then 0 else 1) + rowSupportSize v j : ℕ) := by
      rw [rowSupportSize_prepend_some, add_assoc]
    rw [sum_option_equiv e a, sum_option_equiv e, Fin.sum_univ_succ, rowSupportSize_prepend_none]
    simp only [hm, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hDimSucc, Nat.rec_zero]
    rw [h.first, h.score, add_comm (c (e none))]
    push_cast; simp only [add_sub_add_right_eq_sub]; ring

theorem WeightedChain.ne_top_and_to_real_add_le {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : WeightedChain (LocalModels.productSub U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * FiniteRankModel.size2 (U j) + Real.binEntropy (FiniteRankModel.size2 (U j))) := by
  classical
  obtain ⟨w, hw, hX⟩ := A.transportBound n U v T hU h.first h.next h.last
  replace hX : X ≤ ENNReal.ofReal (transportEntropy (Matrix.fromCols 1 v) w) := by rw [h.ind]; exact hX
  have hX' : X.toReal ≤ transportEntropy (Matrix.fromCols 1 v) w := ENNReal.toReal_le_of_le_ofReal (transportEntropy_nonneg hw) hX
  have hc := exists_matrix_value_upper_bound hw h.distancePotential c
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  rw [h.score]
  simp only [Finset.sum_add_distrib] at hc ⊢
  linarith

end Sieve
end AuxiliaryTheory
