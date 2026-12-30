import PCurvature.Units.Defs
import PCurvature.Units.Automata.InfiniteMatrices

noncomputable section
namespace PCurvatureTheory.Diag
open Filter Topology Kernel
variable {p : ℕ} {σ τ : Type} (d : σ → Fin p) (w w' : List (σ → Fin p))

@[simp] theorem val_nil : val ([] : List (σ → Fin p)) = 0 := rfl

theorem val_cons : val (d :: w) = fun s => d s + p * val w s := rfl

theorem val_append (s) : val (w ++ w') s = val w s + p ^ w.length * val w' s := by simp [val, Nat.ofDigits_append]

theorem val_map (e : τ → σ) : val (w.map (· ∘ e)) = val w ∘ e := by ext; simp [val, Function.comp_def]

variable [hp : Fact p.Prime]

theorem val_lt (s) : val w s < p ^ w.length := by
  simpa [val] using Nat.ofDigits_lt_base_pow_length (l := w.map fun d => d s) hp.out.one_lt (by simp)

@[simp] theorem val_replicate (n : ℕ) : val (List.replicate n (0 : σ → Fin p)) = 0 := by ext; simp [val]

variable (p) in
def digits : ℕ → (σ → ℕ) → List (σ → Fin p)
  | 0, _ => []
  | n + 1, N => (fun s => Fin.ofNat p (N s)) :: digits n fun s => N s / p

@[simp] theorem length_digits (n) (N : σ → ℕ) : (digits p n N).length = n := by induction n generalizing N <;> simp [digits, *]

theorem val_digits {n} {N : σ → ℕ} (h : ∀ s, N s < p ^ n) : val (digits p n N) = N := by
  induction n generalizing N with
  | zero => ext s; simpa [digits, eq_comm] using h s
  | succ n ih =>
    rw [digits, val_cons, ih fun s => Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using h s)]
    simp [Nat.mod_add_div]

theorem digits_val : digits p w.length (val w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [List.length_cons, digits, val_cons, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (Fin.is_lt _), zero_add, ih]
    congr; ext; simp [Nat.mod_eq_of_lt]

theorem exists_word [Fintype σ] (N : σ → ℕ) : ∃ w : List (σ → Fin p), val w = N :=
  ⟨digits p (Finset.univ.sup N) N, val_digits fun s => (Finset.le_sup (Finset.mem_univ s)).trans_lt (Nat.lt_pow_self hp.out.one_lt)⟩

namespace Machine
variable (M : Machine p σ) {ℓ : M.I → ℂ_[p]}

theorem rows : Rows (M.ψ d) := rows_of_le M.tendsto_bound (M.norm_le d)

theorem word_nil [DecidableEq M.I] (i j) : M.word [] i j = if i = j then 1 else 0 := by rw [word]; congr

theorem word_cons (i j) : M.word (d :: w) i j = ∑' m, M.ψ d i m * M.word w m j := rfl

theorem rows_word : Rows (M.word w) := by
  classical
  induction w with
  | nil => exact rows_one
  | cons d w ih => exact (M.rows d).mul ih

@[simp] theorem word_singleton : M.word [d] = M.ψ d := by classical ext; simp [word]

def run (ℓ : M.I → ℂ_[p]) (w : List (σ → Fin p)) (i : M.I) : ℂ_[p] := ∑' j, M.word w i j * ℓ j

@[simp] theorem run_nil : M.run ℓ [] = ℓ := by classical ext i; simp [run, word, eq_comm (a := i)]

theorem run_cons (h : Bdd ℓ) (i) : M.run ℓ (d :: w) i = ∑' j, M.ψ d i j * M.run ℓ w j := (M.rows_word w).assoc ((M.rows d).null i) h

theorem bdd_run (h : Bdd ℓ) : Bdd (M.run ℓ w) := (M.rows_word w).bdd_mul h

theorem eq_run {F : List (σ → Fin p) → M.I → ℂ_[p]} (h0 : Bdd (F [])) (h : ∀ d w i, F (d :: w) i = ∑' j, M.ψ d i j * F w j) :
    F w = M.run (F []) w := by
  induction w with
  | nil => simp
  | cons d w ih => ext i; rw [h, run_cons _ _ _ h0, ← ih]

theorem word_append (i j) : M.word (w ++ w') i j = ∑' m, M.word w i m * M.word w' m j :=
  congrFun (M.eq_run w (F := fun w i => M.word (w ++ w') i j) ((M.rows_word w').col j) fun _ _ _ => rfl) i

theorem run_append (h : Bdd ℓ) : M.run ℓ (w ++ w') = M.run (M.run ℓ w') w :=
  M.eq_run w (F := fun w => M.run ℓ (w ++ w')) (M.bdd_run w' h) fun d _ => M.run_cons d _ h

variable {w}

theorem exists_bound (h : w ≠ []) : ∃ c : M.I → ℝ, Tendsto c cofinite (𝓝 0) ∧ ∀ i j, ‖M.word w i j‖ ≤ c j := by
  obtain ⟨w, d, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left h
  obtain ⟨C, h0, hC⟩ := (M.rows_word w).bdd
  refine ⟨fun j => C * M.bound j, by simpa using M.tendsto_bound.const_mul C, fun i j => ?_⟩
  rw [word_append, word_singleton]
  exact norm_tsum_le h0 ((norm_nonneg _).trans (M.norm_le d i j)) (hC i) (M.norm_le d · j)

theorem null_diag (h : w ≠ []) : Null fun i => M.word w i i :=
  let ⟨_, hc, h⟩ := M.exists_bound h; squeeze_zero_norm (fun i => h i i) hc

variable {M} [Fintype σ]

theorem Integral.automatic (hM : M.Integral) {f : (σ → ℕ) → ℂ_[p]} (F : List (σ → Fin p) → M.I → ℂ_[p]) (h0 : Bdd (F []))
    (h : ∀ d w i, F (d :: w) i = ∑' j, M.ψ d i j * F w j) {v : M.I → ℂ_[p]} (hv : Null v) (hf : ∀ w, f (val w) = ∑' i, v i * F w i) : Automatic f :=
  ⟨M, v, F [], hM, hv, h0, fun w => by rw [hf, M.eq_run w h0 h]; rfl⟩

theorem Integral.states (hM : M.Integral) (F : M.I → (σ → ℕ) → ℂ_[p]) (h0 : ∃ C, ∀ i, ‖F i 0‖ ≤ C)
    (h : ∀ (d : σ → Fin p) (N : σ → ℕ) i, F i (fun s => d s + p * N s) = ∑' j, M.ψ d i j * F j N) (i) : Automatic (F i) := by
  classical
  exact hM.automatic (fun w i => F i (val w)) h0 (fun d w => h d (val w)) (rows_one.null i) fun w => by simp [eq_comm (a := i)]

end Machine
end PCurvatureTheory.Diag
