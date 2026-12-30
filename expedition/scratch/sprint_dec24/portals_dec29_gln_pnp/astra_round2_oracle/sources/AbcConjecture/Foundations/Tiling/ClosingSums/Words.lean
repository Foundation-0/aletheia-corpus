module

public import AbcConjecture.Foundations.Tiling.Plane

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ClosingSums
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def wordProd (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def wordSum {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  tensorDirectSum (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem wordSum_mk (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    wordSum B (fun s k => ⟨w k, x s k⟩) = B w x :=
  directSum_apply_mk (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem wordSum_cases (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, wordSum B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, pw n (tensorDirectSum (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := exists_eq_mk_of_directSum_ne_zero h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => exists_eq_mk_of_directSum_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem tensorPow_directSum_mk (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    pw n (tensorDirectSum (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = wordProd a w x :=
  prod_congr rfl fun k _ => directSum_apply_mk (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem val_wordSum_le {Q : Type} (F : PFun Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (at' (B w) p) ≤ s) (h0 : wordSum B ≠ 0) :
    F.val (at' (wordSum B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.nonneg _).trans (hB w hw))
    exact h0 (funext fun z => by simp [wordSum, tensorDirectSum])
  have h := F.val_tensorDirectSum_le (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.res (Res.sub' (S := wordSum B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def Near (F : Flat) (p : P → E2) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (at' B p) ≤ s)

theorem near_wordSum {F : Flat} {p : P → E2} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, Near F p (wordProd a w) (B w) N E s) :
    Near F p (pw n (tensorDirectSum (X := fun _ => X) a)) (wordSum B) N E
      (s + Flat.V1 p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.integral_directSum (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := wordSum_cases z
    · rw [wordSum_mk]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := wordSum_cases z
    · rw [wordSum_mk, tensorPow_directSum_mk]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.g_eq_V1]
    exact val_wordSum_le F.toPFun B p (fun w => (h w).2.2.2) h0

theorem approximable_directSum {F : Flat} (hF : F.Homog) (p : P → E2) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (hnear : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, Near F p (wordProd a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hmod : ∀ n > 0, ∀ (w : Fin n → ι) z, |(wordProd a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.Approximable (at' (tensorDirectSum (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.V1 p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using hnear n hn
  refine ⟨b n, fun ℓ => wordSum (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := near_wordSum (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (at' (wordSum (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := wordSum_cases (X := X) (ι := ι) z
    · exact (tensorPow_directSum_mk a w x).symm ▸ hmod n hn w x
    · rw [show pw n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end AbcFoundations.Tiling.ClosingSums
