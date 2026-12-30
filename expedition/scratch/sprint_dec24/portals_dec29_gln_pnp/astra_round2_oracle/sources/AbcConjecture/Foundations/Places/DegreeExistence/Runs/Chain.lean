module

public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Places.DegreeExistence.Runs.ColumnQuotient
public import AbcConjecture.Foundations.Places.DegreeExistence.Runs.DualBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace DegreeRuns
open Arith

section Matrices
variable {ι ι' : Type} (e : Option ι' ≃ ι)

open Classical in
def inclRows : Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
def pivotCol (v : ι' → ℤ) : ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
def pivotRow : Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0

theorem pivotCol_none (v : ι' → ℤ) : pivotCol e v (e none) = 1 := by simp [pivotCol]
theorem pivotCol_some (v : ι' → ℤ) (j : ι') : pivotCol e v (e (some j)) = v j := by simp [pivotCol]

variable [Fintype ι']
theorem inclRows_none (u : ι' → ℤ) : (inclRows e).mulVec u (e none) = 0 := by
  simp [inclRows, Matrix.mulVec, dotProduct]
theorem inclRows_some (u : ι' → ℤ) (j : ι') : (inclRows e).mulVec u (e (some j)) = u j := by
  classical
  simp [inclRows, Matrix.mulVec, dotProduct]

def consCols {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ) : Matrix ι (Fin (n + 1)) ℤ :=
  fun k => Fin.cons (pivotCol e v k) fun i => (inclRows e).mulVec (fun j => w j i) k

variable {n : ℕ} (v : ι' → ℤ) (w : Matrix ι' (Fin n) ℤ)
theorem consCols_zero (k : ι) : consCols e v w k 0 = pivotCol e v k := rfl
theorem consCols_succ (k : ι) (i : Fin n) :
    consCols e v w k i.succ = (inclRows e).mulVec (fun j => w j i) k := rfl

theorem meets_consCols_none : meets (consCols e v w) (e none) = 1 := by
  simp [meets, Fin.sum_univ_succ, consCols_zero, consCols_succ, pivotCol_none, inclRows_none]
theorem meets_consCols_some (j : ι') :
    meets (consCols e v w) (e (some j)) = (if v j = 0 then 0 else 1) + meets w j := by
  simp [meets, Fin.sum_univ_succ, consCols_zero, consCols_succ, pivotCol_some, inclRows_some]

theorem sum_rows [Fintype ι] (f : ι → ℝ) : ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]

end Matrices

variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]

def index (ℓ : Nat.Primes) (S' S : A.M.Sub ι) (v : ι → ℤ) : ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.bar ℓ S') (A.bar ℓ S ⊔ PP.Sub.col v (A.pl ℓ).T.o)

theorem bar_le (ℓ : Nat.Primes) (S : A.M.Sub ι) : A.bar ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.bar_pure ℓ S).1.2.1

theorem bar_comap (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) (T : A.M.Sub κ) :
    A.bar ℓ (T.comap (intCastMatrix₂ ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.bar ℓ T).comap s := by
  have := A.bar_comap ℓ s ⊤ T
  rwa [top_inf_eq, bar_top] at this

section Step
variable [DecidableEq ι] [DecidableEq κ] {s : Matrix κ ι ℤ} {r : Matrix ι κ ℤ} {c : ι → ℤ} {d : Matrix Unit ι ℤ}
  (h : Split s r c d)
include h

theorem Split.index_first (ℓ : Nat.Primes) (S : A.M.Sub ι) :
    index ℓ ((img s S).comap (intCastMatrix₂ ℚ s)) S c = A.tauAtE ℓ s S := by
  rw [index, bar_comap, ← h.comap_map _ (bar_le ℓ S)]
  exact h.rel_comap _ _ (bar_le ℓ _) _

theorem Split.index_comap (ℓ : Nat.Primes) (T' T : A.M.Sub κ) (u : κ → ℤ) :
    index ℓ (T'.comap (intCastMatrix₂ ℚ s)) (T.comap (intCastMatrix₂ ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, bar_comap, bar_comap, ← h.comap_sup_col]
  exact h.rel_comap _ _ (bar_le ℓ _) _

theorem Split.chain_first (S : A.M.Sub ι) :
    (img s S).comap (intCastMatrix₂ ℚ s) = S ⊔ PP.Sub.col (fun k => (c k : ℚ)) ⊤ := by
  have := (h.cast (Int.castRingHom ℚ)).comap_map ⊤ (Z := S) (le_top.trans top_pow.ge)
  rwa [top_pow, top_inf_eq] at this

theorem Split.chain_comap (T : A.M.Sub κ) (u : κ → ℤ) :
    (T ⊔ PP.Sub.col (fun j => (u j : ℚ)) ⊤).comap (intCastMatrix₂ ℚ s) =
      T.comap (intCastMatrix₂ ℚ s) ⊔ PP.Sub.col (fun k => (r.mulVec u k : ℚ)) ⊤ := by
  have := (h.cast (Int.castRingHom ℚ)).comap_sup_col ⊤ T fun j => (u j : ℚ)
  rw [top_pow, top_inf_eq, top_inf_eq] at this
  have hcast : (fun k => (r.mulVec u k : ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j : ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this

theorem Split.length_comap_cast (hc : Fintype.card ι = Fintype.card κ + 1) (T : A.M.Sub κ) :
    FiniteLengthSystem.lg (M := A.M) (T.comap (intCastMatrix₂ ℚ s)) = FiniteLengthSystem.lg T + 1 := by
  rw [← A.mass]
  exact (h.cast (Int.castRingHom ℚ)).length_comap₃ A.M hc T

end Step

structure Unfolded (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) {n : ℕ} (v : Matrix ι (Fin n) ℤ)
    (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ) : Prop where
  first : T 0 = S
  next : ∀ i : Fin n, T (i + 1) = T i ⊔ PP.Sub.col (fun j => (v j i : ℚ)) ⊤
  last : T n = ⊤
  pot : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j
  ind : X = ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i : Fin n, index ℓ (T (i + 1)) (T i) fun j => v j i
  score : y = ∑ j, a j - ∑ i : Fin n, lam i * (FiniteLengthSystem.lg (T (i + 1)) - FiniteLengthSystem.lg (T i)) -
    ∑ j, Real.log (c j + meets v j : ℕ)

omit [Fintype ι] in
theorem sub_eq_of_isEmpty [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' :=
  sub_ext fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem Unfolded.nil [IsEmpty ι] (S : A.M.Sub ι) (a : ι → ℝ) (c : ι → ℕ) :
    Unfolded S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := sub_eq_of_isEmpty _ _
  pot _ i := i.elim0
  ind := by simp
  score := by simp

theorem Unfolded.cons [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) {u : κ → ℤ} {s : Matrix κ ι ℤ}
    (hs : Split s (inclRows e) (pivotCol e u) (pivotRow e)) {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
    {X : ℝ≥0∞} {y : ℝ} (hu : ∀ j, u j ≠ 0 → Real.log |(u j : ℝ)| ≤ a (e none) - a (e (some j)))
    {n : ℕ} {v : Matrix κ (Fin n) ℤ} {T : ℕ → A.M.Sub κ} {lam : Fin n → ℝ}
    (h : Unfolded (img s S) (fun j => a (e (some j))) (fun j => c (e (some j)) + if u j = 0 then 0 else 1)
      X y v T lam) :
    Unfolded S a c (A.eTotalTorsion s S + X) (y + a (e none) * (FiniteLengthSystem.lg S - FiniteLengthSystem.lg (img s S)) - Real.log (1 + c (e none)))
      (consCols e u v) (fun i => i.rec S fun i _ => (T i).comap (intCastMatrix₂ ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).comap (intCastMatrix₂ ℚ s) = _
      rw [h.first]
      exact hs.chain_first S
    · change (T (i + 1)).comap (intCastMatrix₂ ℚ s) = _
      rw [h.next i]
      exact hs.chain_comap _ _
  · change (T n).comap (intCastMatrix₂ ℚ s) = ⊤
    rw [h.last]
    exact comap_top _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [consCols_zero, consCols_succ, pivotCol_none, inclRows_none]
    | some j =>
      simp only [consCols_zero, consCols_succ, pivotCol_some, inclRows_some, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.pot j i
  · rw [h.ind, eTotalTorsion, ← ENNReal.tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.index_first ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.index_comap ℓ _ _ _).symm
  · rw [h.score, sum_rows e, sum_rows e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.length_comap_cast hcard, h.first,
      meets_consCols_none, meets_consCols_some, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none) : ℝ)]
    ring

theorem Unfolded.chain_le_sum_length_add_binEntropy {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.steps) {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞}
    {y : ℝ} {n : ℕ} {v : Matrix ι (Fin n) ℤ} {T : ℕ → A.M.Sub ι} {lam : Fin n → ℝ}
    (h : Unfolded (HarderNarasimhan.directSumSub U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal + y ≤ ∑ j, (a j * FiniteLengthSystem.lg (U j) + Real.binEntropy (FiniteLengthSystem.lg (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.weighted_index_sum_le_cost n U v T hU h.first h.next h.last
  have hX : X ≤ ENNReal.ofReal (couplingLogRatioSumCost (Matrix.fromCols (1 : Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (couplingLogRatioSumCost_nonneg hw) hX
  have h2 := couplingLogRatioSumCost_le hw h.pot c
  rw [h.score]
  linarith

end DegreeRuns
end AbcFoundations
