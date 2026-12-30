import PCurvature.Units.Automata.CharacterSums
import PCurvature.Units.Automata.Words
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace PCurvatureTheory.Diag
open Filter Topology Kernel Finset
variable {p : ℕ} [hp : Fact p.Prime] {σ τ : Type} [Fintype σ] [Fintype τ] {f g : (σ → ℕ) → ℂ_[p]} {n : ℕ}

theorem Automatic.of_words {I : Type} (W : List (σ → Fin p) → I → I → ℂ_[p]) {c : I → ℝ} (hc : Null c) (le : ∀ d i j, ‖W [d] i j‖ ≤ c j)
    [DecidableEq I] (nil : ∀ i j, W [] i j = if i = j then 1 else 0) (cons : ∀ d w i j, W (d :: w) i j = ∑' m, W [d] i m * W w m j)
    {C C' : ℕ} {F : List (σ → Fin p) → ℂ_[p]} (hF : Traces C C' F) (tr : ∀ w ≠ [], ∑' i, W w i i = F w)
    {v ℓ : I → ℂ_[p]} (hv : Null v) (hℓ : Bdd ℓ) (hf : ∀ w, f (val w) = ∑' i, v i * ∑' j, W w i j * ℓ j) : Automatic f := by
  let M : Machine p σ := ⟨I, fun d => W [d], c, hc, le⟩
  have this (w) : M.word w = W w := by
    induction w with
    | nil => exact funext₂ fun i j => (M.word_nil i j).trans (nil i j).symm
    | cons d w ih => exact funext₂ fun i j => by rw [M.word_cons, ih]; exact (cons ..).symm
  exact ⟨M, v, ℓ, hF.integral fun w h => this w ▸ tr w h, hv, hℓ, fun w => this w ▸ hf w⟩

theorem Automatic.const (c : ℂ_[p]) : Automatic fun _ : σ → ℕ => c :=
  .of_words (I := Unit) (fun _ _ _ => 1) (c := 1) (by simp [Null]) (by simp) (by simp) (by simp) (.one 0) (by simp)
    (v := fun _ => c) (ℓ := 1) (by simp [Null]) ⟨1, by simp⟩ (by simp)

theorem Kernel.null_elim {K I J : Type*} [NormedField K] {v : I → K} {u : J → K} (hv : Null v) (hu : Null u) : Null (Sum.elim v u) :=
  fun _ h => Set.finite_preimage_inl_and_inr.1 ⟨hv h, hu h⟩

theorem Automatic.add (hf : Automatic f) (hg : Automatic g) : Automatic fun N => f N + g N := by
  classical
  obtain ⟨M, v, ℓ, ⟨C, C', hM⟩, hv, hℓ, hf⟩ := hf
  obtain ⟨M', v', ℓ', ⟨D, D', hM'⟩, hv', hℓ', hg⟩ := hg
  obtain ⟨E, E', hE⟩ := Traces.add hM hM'
  have split {u : M.I ⊕ M'.I → ℂ_[p]} (h : Null fun i => u (.inl i)) (h' : Null fun i => u (.inr i)) :=
    Summable.tsum_sum (f := u) (summable h) (summable h')
  let W w := Matrix.fromBlocks (M.word w) 0 0 (M'.word w)
  have left (w i) (u : _ → ℂ_[p]) : ∑' j, W w (.inl i) j * u j = ∑' j, M.word w i j * u (.inl j) :=
    (Sum.inl_injective.tsum_eq (Sum.rec (fun j _ => ⟨j, rfl⟩) fun _ h => (h (zero_mul _)).elim)).symm
  have right (w i) (u : _ → ℂ_[p]) : ∑' j, W w (.inr i) j * u j = ∑' j, M'.word w i j * u (.inr j) :=
    (Sum.inr_injective.tsum_eq (Sum.rec (fun _ h => (h (zero_mul _)).elim) fun j _ => ⟨j, rfl⟩)).symm
  refine .of_words W (null_elim (by simpa using M.tendsto_bound.abs : Null fun i => |M.bound i|)
    (by simpa using M'.tendsto_bound.abs : Null fun i => |M'.bound i|)) ?_ ?_ ?_ hE (fun w h => split (M.null_diag h) (M'.null_diag h))
    (null_elim hv hv') (ℓ := Sum.elim ℓ ℓ') ?_ fun w => ?_
  · rintro d (i | i) (j | j) <;> simp [W, Matrix.fromBlocks, (Machine.norm_le _ _ _ _).trans (le_abs_self _)]
  · rintro (i | i) (j | j) <;> simp [W, Matrix.fromBlocks, Machine.word_nil]
  · rintro d w (i | i) (j | j) <;> simp only [left, right] <;> simp [W, Matrix.fromBlocks, Machine.word_cons d w]
  · obtain ⟨a, ha⟩ := hℓ; obtain ⟨b, hb⟩ := hℓ'; exact ⟨max a b, by simp [ha, hb]⟩
  · rw [split, hf, hg] <;> simp only [left, right]
    exacts [rfl, null_mul hv (M.bdd_run w hℓ), null_mul hv' (M'.bdd_run w hℓ')]

theorem Automatic.mul (hf : Automatic f) (hg : Automatic g) : Automatic fun N => f N * g N := by
  classical
  obtain ⟨M, v, ℓ, ⟨C, C', hM⟩, hv, hℓ, hf⟩ := hf
  obtain ⟨M', v', ℓ', ⟨D, D', hM'⟩, hv', hℓ', hg⟩ := hg
  have split {a b : M.I → ℂ_[p]} {a' b' : M'.I → ℂ_[p]} (ha : Null a) (hb : Bdd b) (ha' : Null a') (hb' : Bdd b') :
      (∑' i, a i * b i) * ∑' i, a' i * b' i = ∑' x : M.I × M'.I, a x.1 * a' x.2 * (b x.1 * b' x.2) := by
    rw [← Kernel.tsum_prod (null_mul ha hb) (null_mul ha' hb')]; exact tsum_congr fun _ => mul_mul_mul_comm ..
  refine .of_words (I := M.I × M'.I) (fun w i j => M.word w i.1 j.1 * M'.word w i.2 j.2) (null_prod M.tendsto_bound M'.tendsto_bound)
    (fun d i j => ?_) (fun i j => ?_) (fun d w i j => ?_) (Traces.mul hM hM') (fun w h => (Kernel.tsum_prod (M.null_diag h) (M'.null_diag h) :))
    (null_prod hv hv') (bdd_prod hℓ hℓ') fun w => ?_
  · simpa only [Machine.word_singleton] using norm_mul_le_of_le (M.norm_le ..) (M'.norm_le ..)
  · simp only [Machine.word_nil, Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
  · simp only [Machine.word_singleton]
    exact split ((M.rows d).null _) ((M.rows_word w).col _) ((M'.rows d).null _) ((M'.rows_word w).col _)
  · rw [hf, hg]
    exact (split hv (M.bdd_run w hℓ) hv' (M'.bdd_run w hℓ')).trans
      (tsum_congr fun i => congrArg _ (split ((M.rows_word w).null _) hℓ ((M'.rows_word w).null _) hℓ'))

theorem IsSum.rename {B : ℕ} {F : List (σ → Fin p) → ℂ_[p]} (h : IsSum n B F) (e : σ → τ) : IsSum n B fun w => F (w.map (· ∘ e)) := by
  classical
  obtain ⟨J, _, ζ, x, y, h1, h2, h3, h4⟩ := h
  refine ⟨J, _, ζ, fun i t => ∏ s with e s = t, x i s, fun i t => ∏ s with e s = t, y i s, h1, h2, by simp [← prod_pow, h3], fun w hw => ?_⟩
  simp only [h4 (w.map (· ∘ e)) (by simpa), val_map, ← prod_pow, ← prod_mul_distrib]
  congr! 2
  rw [← prod_fiberwise univ e]
  exact prod_congr rfl fun t _ => prod_congr rfl fun s hs => by rw [← (mem_filter.1 hs).2]; rfl

theorem Automatic.rename (hf : Automatic f) (e : σ → τ) : Automatic fun N : τ → ℕ => f (N ∘ e) := by
  classical
  obtain ⟨M, v, ℓ, ⟨C, C', hM⟩, hv, hℓ, hf⟩ := hf
  exact .of_words (fun w => M.word (w.map (· ∘ e))) M.tendsto_bound (by simp [M.norm_le]) M.word_nil
    (fun d w i j => by simp only [List.map, M.word_singleton]; rfl) (C := C) (fun n hn => (hM n hn).rename e) (fun _ _ => rfl) hv hℓ
    fun w => by rw [← val_map, hf]

theorem IsSum.char (s : σ) (x y : ℂ_[p]) (h : x ^ p ^ n = x ∧ y ^ p ^ n = y) :
    IsSum n 1 fun w : List (σ → Fin p) => x ^ val w s * y ^ (p ^ n - 1 - val w s) :=
  ((IsSum.single (one_pow _) (fun _ : Unit => x) (fun _ => y) fun _ => h).rename fun _ => s).congr le_rfl fun w _ => by simp [val_map]

theorem carry {x y z : ℕ} (hx : x < p) (hy : y < p) (hz : z < p) (i : Fin 2) (A B : ℕ) :
    (if x + y + i + p * A = z + p * B then (1 : ℂ_[p]) else 0) =
      ∑ j : Fin 2, (if x + y + i = z + p * j then 1 else 0) * if A + j = B then 1 else 0 := by
  have h1 : B + 1 ≤ A → p * (B + 1) ≤ p * A := Nat.mul_le_mul_left _
  have h2 : A + 2 ≤ B → p * (A + 2) ≤ p * B := Nat.mul_le_mul_left _
  have h3 : A = B → p * A = p * B := congrArg _
  have h4 : A + 1 = B → p * (A + 1) = p * B := congrArg _
  simp only [mul_add] at h1 h2 h4
  simp only [Fin.sum_univ_two, ite_zero_mul_ite_zero, Fin.val_zero, Fin.val_one]
  split_ifs <;> first | omega | simp

theorem Traces.adder (a b c : σ) :
    Traces 1 4 fun w : List (σ → Fin p) => ∑ i : Fin 2, if val w a + val w b + i = val w c + p ^ w.length * i then 1 else 0 := by
  intro n hn
  have hq : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  obtain ⟨m, hm⟩ : ∃ m, p ^ n = m + 1 := ⟨p ^ n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
  have key (x y : ℂ_[p]) (h : x ^ p ^ n = x ∧ y ^ p ^ n = y) := ((IsSum.char a x y h).mul (.char b x y h)).mul (.char c y x h.symm)
  refine ((IsSum.natCast (p ^ n)).mul ((IsSum.sum (range m) fun k _ => key (ζ ^ k) 1 (by simp [hm, pow_succ, pow_right_comm ζ k, hζ.pow_eq_one])).sub
    ((IsSum.natCast m).mul ((key 0 1 (by simp [hm])).add (key 1 0 (by simp [hm])))))).congr ?_ fun w hw => ?_
  · rw [hm, card_range]; ring_nf; omega
  have ha := val_lt w a; have hb := val_lt w b; have hc := val_lt w c
  simp only [hw, ← Nat.cast_pow, hm, one_pow, mul_one, one_mul, ← pow_add, Nat.add_sub_cancel, Nat.cast_succ, add_sub_cancel_right, pow_one] at ha hb hc ⊢
  generalize val w a = A, val w b = B, val w c = C at *
  have geom (E : ℕ) : ∑ k ∈ range m, (ζ ^ k) ^ E = if m ∣ E then (m : ℂ_[p]) else 0 := by
    rw [sum_congr rfl fun k _ => pow_right_comm ζ k E]
    split_ifs with h <;> rw [← hζ.pow_eq_one_iff_dvd] at h
    · simp [h]
    · simp [geom_sum_eq h, pow_right_comm ζ E m, hζ.pow_eq_one]
  have dvd {E : ℕ} (h : E ≤ m * 3) : m ∣ E ↔ E = 0 ∨ E = m ∨ E = m * 2 ∨ E = m * 3 := by
    refine ⟨?_, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    rintro ⟨k, rfl⟩
    have := Nat.le_of_mul_le_mul_left h (NeZero.pos m)
    interval_cases k <;> simp
  rw [mul_assoc]; congr 1
  simp only [geom, dvd (E := A + B + (m - C)) (by omega), zero_pow_eq, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  split_ifs <;> first | omega | simp

theorem Automatic.adder (a b c : σ) : Automatic fun N : σ → ℕ => if N a + N b = N c then (1 : ℂ_[p]) else 0 := by
  refine .of_words (I := Fin 2) (fun w i j => if val w a + val w b + i = val w c + p ^ w.length * j then 1 else 0) (c := 1) (by simp [Null])
    (fun _ _ _ => by split <;> simp) (by simp [Fin.ext_iff]) (fun d w i j => ?_) (.adder a b c) (fun _ _ => tsum_fintype _)
    (v := ![1, 0]) (ℓ := ![1, 0]) (by simp [Null]) ⟨1, by simp⟩ (by simp)
  rw [tsum_fintype]
  convert carry (d a).2 (d b).2 (d c).2 i (val w a + val w b) (val w c + p ^ w.length * j) using 2
  · simp only [val_cons, List.length_cons]; ring_nf
  · simp [val_cons]

end PCurvatureTheory.Diag
