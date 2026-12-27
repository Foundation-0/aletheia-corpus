/-!
# Space, time and dissipation of reversible computation

Lean core only.

1. The black and the reversible pebble game on graphs, as one game that counts erasures.
2. The exact law between pebbles and erasures on a path.
3. The least number of moves without erasures: recursion, lower bounds, exact window.
4. Strategies that meet the erasure law.
5. General graphs.
6. Complete binary trees.
7. Sums and the margin certificate, over any linearly ordered field.
8. Charging in steps.
9. Charging in finite time.
10. Many gates in a fixed time, joined with the pebble bounds.
11. Noise: two walls and one best speed.
12. A finite supply of fresh bits.
13. A checker with proofs behind every verdict.
14. The certificates, judged by the kernel.
-/

open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ReversiblePebblingThermo

/-- Close the open goals in order. -/
local macro "exacts " "[" ts:term,* "]" : tactic => do
  let ts := ts.getElems
  `(tactic| ($[(· exact $ts)];*))

/-! ## 1. The two pebble games -/

/-- Which nodes carry a pebble. -/
abbrev Config := Nat → Bool

def empty : Config := fun _ => false
def single (n : Nat) : Config := fun v => decide (v = n)
def toggle (C : Config) (v : Nat) : Config := fun w => if w = v then !C w else C w

/-- Pebbles on the nodes `1..n`. -/
def count : Nat → Config → Nat
  | 0, _ => 0
  | n + 1, C => count n C + (if C (n + 1) = true then 1 else 0)

/-- A graph on the nodes `1..size`, given by the predecessors of each node. -/
structure Dag where
  size : Nat
  pred : Nat → List Nat

def Dag.IsNode (G : Dag) (v : Nat) : Prop := 1 ≤ v ∧ v ≤ G.size
def Dag.Ready (G : Dag) (C : Config) (v : Nat) : Prop := ∀ u, u ∈ G.pred v → C u = true

/-- No directed cycle: some rank grows along every edge. -/
def Dag.Acyclic (G : Dag) : Prop := ∃ rank : Nat → Nat, ∀ v u, u ∈ G.pred v → rank u < rank v

/-- `Run G s A σ e B`: the moves `σ`, latest first, lead from `A` to `B` with at most `s` pebbles after every
move. A move toggles one node. If all predecessors carry pebbles the move can be undone. Removing a pebble
without them destroys information, and `e` counts these erasures.
Black pebbling allows any `e`. Bennett's reversible game is `e = 0`. -/
inductive Run (G : Dag) (s : Nat) (A : Config) : List Nat → Nat → Config → Prop
  | start : Run G s A [] 0 A
  | move {σ : List Nat} {e : Nat} {B : Config} (v : Nat) : Run G s A σ e B → G.IsNode v → G.Ready B v →
      count G.size (toggle B v) ≤ s → Run G s A (v :: σ) e (toggle B v)
  | erase {σ : List Nat} {e : Nat} {B : Config} (v : Nat) : Run G s A σ e B → G.IsNode v → B v = true →
      ¬ G.Ready B v → count G.size (toggle B v) ≤ s → Run G s A (v :: σ) (e + 1) (toggle B v)

/-- The path `1 → 2 → ... → n`. -/
def path (n : Nat) : Dag := ⟨n, fun v => if v ≤ 1 then [] else [v - 1]⟩

theorem toggle_same (C : Config) (v : Nat) : toggle C v v = !C v := by simp [toggle]
theorem toggle_ne (C : Config) {v w : Nat} (h : w ≠ v) : toggle C v w = C w := by simp [toggle, h]
theorem toggle_toggle (C : Config) (v : Nat) : toggle (toggle C v) v = C := by
  funext w; by_cases h : w = v <;> simp [toggle, h]
theorem toggle_comm (C : Config) (v w : Nat) : toggle (toggle C v) w = toggle (toggle C w) v := by
  funext x; by_cases h : x = v <;> by_cases k : x = w <;> simp_all [toggle]

theorem count_congr {C D : Config} : ∀ {n : Nat}, (∀ v, 1 ≤ v → v ≤ n → C v = D v) → count n C = count n D
  | 0, _ => rfl
  | n + 1, h => by
    simp only [count]
    rw [count_congr fun v a b => h v a (by omega), h (n + 1) (by omega) (by omega)]

theorem count_empty (n : Nat) : count n empty = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, ih, empty]

theorem count_place {C : Config} {v : Nat} (h : C v = false) : ∀ {n : Nat}, 1 ≤ v → v ≤ n →
    count n (toggle C v) = count n C + 1
  | 0, a, b => by omega
  | n + 1, a, b => by
    simp only [count]
    by_cases k : v = n + 1
    · subst k
      have : count n (toggle C (n + 1)) = count n C := count_congr fun w _ q => toggle_ne C (by omega)
      rw [toggle_same, h, this]
      simp
    · rw [count_place h a (by omega), toggle_ne C (by omega)]; omega

theorem count_remove {C : Config} {v n : Nat} (h : C v = true) (a : 1 ≤ v) (b : v ≤ n) :
    count n (toggle C v) + 1 = count n C := by
  have := count_place (C := toggle C v) (v := v) (n := n) (by rw [toggle_same, h]; rfl) a b
  rw [toggle_toggle] at this; omega

theorem count_zero {C : Config} : ∀ {n : Nat}, count n C = 0 → ∀ v, 1 ≤ v → v ≤ n → C v = false
  | 0, _, v, a, b => by omega
  | n + 1, h, v, a, b => by
    simp only [count] at h
    by_cases k : v = n + 1
    · subst k; cases q : C (n + 1) <;> simp_all
    · exact count_zero (n := n) (C := C) (by omega) v a (by omega)

theorem count_single {n v : Nat} (a : 1 ≤ v) (b : v ≤ n) : count n (single v) = 1 := by
  have : single v = toggle empty v := by
    funext w; by_cases h : w = v <;> simp [toggle, single, empty, h]
  rw [this, count_place rfl a b, count_empty]

theorem empty_toggle (v : Nat) : toggle empty v = single v := by
  funext w; by_cases h : w = v <;> simp [toggle, single, empty, h]

section Runs
variable {G : Dag} {s v : Nat} {A B D : Config} {σ ρ : List Nat} {e f : Nat}

theorem Run.trans (h : Run G s A σ e B) (k : Run G s B ρ f D) : Run G s A (ρ ++ σ) (e + f) D := by
  induction k with
  | start => exact h
  | move v _ a b c ih => exact .move v ih a b c
  | erase v _ a b c d ih => exact .erase v ih a b c d

theorem Run.mono {t : Nat} (h : Run G s A σ e B) (k : s ≤ t) : Run G t A σ e B := by
  induction h with
  | start => exact .start
  | move v _ a b c ih => exact .move v ih a b (Nat.le_trans c k)
  | erase v _ a b c d ih => exact .erase v ih a b c (Nat.le_trans d k)

theorem Run.capacity (h : Run G s A σ e B) (k : count G.size A ≤ s) : count G.size B ≤ s := by
  cases h with
  | start => exact k
  | move v _ _ _ c => exact c
  | erase v _ _ _ _ d => exact d

/-- Nodes outside the graph never change. -/
theorem Run.outside (h : Run G s A σ e B) {w : Nat} (k : ¬ G.IsNode w) : B w = A w := by
  induction h with
  | start => rfl
  | move v _ a _ _ ih => rw [toggle_ne _ (fun q => k (by rw [q]; exact a)), ih]
  | erase v _ a _ _ _ ih => rw [toggle_ne _ (fun q => k (by rw [q]; exact a)), ih]

theorem Run.nodes (h : Run G s A σ e B) : ∀ v, v ∈ σ → G.IsNode v := by
  induction h with
  | start => intro v hv; cases hv
  | move v _ a _ _ ih => intro w hw; rcases List.mem_cons.1 hw with rfl | q; exacts [a, ih w q]
  | erase v _ a _ _ _ ih => intro w hw; rcases List.mem_cons.1 hw with rfl | q; exacts [a, ih w q]

theorem Dag.Acyclic.irrefl (h : G.Acyclic) (v : Nat) : v ∉ G.pred v := by
  obtain ⟨rank, h⟩ := h; intro k; exact Nat.lt_irrefl _ (h v v k)

theorem ready_toggle (h : v ∉ G.pred v) : G.Ready (toggle B v) v ↔ G.Ready B v := by
  constructor
  · intro k u hu; have := k u hu; rwa [toggle_ne _ (fun q => h (by subst q; exact hu))] at this
  · intro k u hu; rw [toggle_ne _ (fun q => h (by subst q; exact hu))]; exact k u hu

/-- A run without erasures can be played backwards. -/
theorem Run.reverse (hG : G.Acyclic) (h : Run G s A σ e B) (z : e = 0) (k : count G.size A ≤ s) :
    Run G s B σ.reverse 0 A := by
  induction h with
  | start => exact .start
  | @move σ e B v h a b c ih =>
    have one : Run G s (toggle B v) [v] 0 (toggle (toggle B v) v) :=
      .move v .start a ((ready_toggle (hG.irrefl v)).2 b) (by rw [toggle_toggle]; exact h.capacity k)
    rw [toggle_toggle] at one
    simpa using one.trans (ih z)
  | erase => omega

/-- A run can be cut at any point. -/
theorem Run.split {σ₁ σ₂ : List Nat} (h : Run G s A (σ₂ ++ σ₁) e B) :
    ∃ e₁ e₂ D, e = e₁ + e₂ ∧ Run G s A σ₁ e₁ D ∧ Run G s D σ₂ e₂ B := by
  induction σ₂ generalizing e B with
  | nil => exact ⟨e, 0, B, rfl, h, .start⟩
  | cons v σ₂ ih =>
    cases h with
    | move _ h a b c => 
      obtain ⟨e₁, e₂, D, q, h₁, h₂⟩ := ih h
      exact ⟨e₁, e₂, D, q, h₁, .move v h₂ a b c⟩
    | erase _ h a b c d =>
      obtain ⟨e₁, e₂, D, q, h₁, h₂⟩ := ih h
      exact ⟨e₁, e₂ + 1, D, by omega, h₁, .erase v h₂ a b c d⟩
end Runs

theorem path_acyclic (n : Nat) : (path n).Acyclic :=
  ⟨id, fun v u h => by simp only [path] at h; split at h <;> simp_all; omega⟩

theorem ready_path {n v : Nat} {C : Config} : (path n).Ready C v ↔ v ≤ 1 ∨ C (v - 1) = true := by
  unfold Dag.Ready path
  by_cases h : v ≤ 1 <;> simp [h]

/-! ## 2. The exact law between pebbles and erasures

`Tower s e L` describes how the pebbles `L`, latest first, could have been put down one at a time: the pebble
placed on top of `k` others stands at most `(f + 2) * 2 ^ (s - k - 2)` above some earlier pebble or the input,
and the credits `f` add up to at most `e`. Every run keeps such a description alive. -/

inductive Tower (s : Nat) : Nat → List Nat → Prop
  | nil {e : Nat} : Tower s e []
  | cons {e e' : Nat} {L : List Nat} (f p v : Nat) : Tower s e L → e + f ≤ e' → v ∉ L → (p = 0 ∨ p ∈ L) → p < v →
      L.length + 1 ≤ s → 2 * (v - p) ≤ (f + 2) * 2 ^ (s - (L.length + 1)) → Tower s e' (v :: L)

theorem two_pow_step {s k : Nat} (h : k + 1 ≤ s) : 2 ^ (s - k) = 2 * 2 ^ (s - (k + 1)) := by
  rw [show s - k = (s - (k + 1)) + 1 by omega, Nat.pow_succ]; omega

theorem Tower.mono {s e e' : Nat} {L : List Nat} (h : Tower s e L) (k : e ≤ e') : Tower s e' L := by
  cases h with
  | nil => exact .nil
  | cons f p v h a b c d q r => exact .cons f p v h (by omega) b c d q r

/-- Put `c` in the place of a lower pebble `v`; costs one erasure credit. -/
theorem Tower.replace {s e : Nat} {L : List Nat} (h : Tower s e L) : ∀ {v c f : Nat}, v ∈ L → v < c →
    (∀ x, x ∈ L → ¬ (v < x ∧ x ≤ c)) → L.length + 1 ≤ s → 2 * (c - v) ≤ (f + 2) * 2 ^ (s - (L.length + 1)) →
    ∃ L', Tower s (e + f + 1) L' ∧ L'.length = L.length ∧ ∀ x, x ∈ L' ↔ (x = c ∨ (x ∈ L ∧ x ≠ v)) := by
  induction h with
  | nil => intro v c f hv; cases hv
  | @cons e e' M f₁ p d hM he hd hp hpd hl hb ih =>
    intro v c f hv hvc hx hs hg
    simp only [List.length_cons] at hs hg
    have hP := two_pow_step hs
    have hcM : c ∉ M := fun q => hx c (List.mem_cons_of_mem _ q) ⟨hvc, Nat.le_refl c⟩
    have hcd : c ≠ d := fun q => hx c (by rw [q]; exact List.mem_cons_self) ⟨hvc, Nat.le_refl c⟩
    generalize 2 ^ (s - (M.length + 1 + 1)) = P at *
    rw [hP] at hb
    simp only [Nat.add_mul] at hb hg
    by_cases hdv : v = d
    · subst hdv
      refine ⟨c :: M, .cons (f₁ + f + 1) p c hM (by omega) hcM hp (by omega) hl ?_, rfl, ?_⟩
      · rw [hP]; simp only [Nat.add_mul]
        have : f * (2 * P) = 2 * (f * P) := by rw [Nat.mul_left_comm]
        omega
      · intro x; simp only [List.mem_cons]
        constructor
        · rintro (q | q)
          · exact .inl q
          · exact .inr ⟨.inr q, fun k => hd (k ▸ q)⟩
        · rintro (q | ⟨q | q, k⟩)
          · exact .inl q
          · exact absurd q k
          · exact .inr q
    · have hvM : v ∈ M := by rcases List.mem_cons.1 hv with q | q; exacts [absurd q hdv, q]
      obtain ⟨M', t, len, mem⟩ := ih hvM hvc (fun x q => hx x (List.mem_cons_of_mem _ q)) (by omega)
        (f := f) (by rw [hP]; simp only [Nat.add_mul]; have : f * (2 * P) = 2 * (f * P) := by rw [Nat.mul_left_comm]
                     omega)
      have hdn : d ∉ M' := by rw [mem]; rintro (q | q); exacts [hcd q.symm, hd q.1]
      have out : ∀ x, x ∈ d :: M' ↔ (x = c ∨ (x ∈ d :: M ∧ x ≠ v)) := by
        intro x; simp only [List.mem_cons, mem]
        constructor
        · rintro (q | q | q)
          · exact .inr ⟨.inl q, by omega⟩
          · exact .inl q
          · exact .inr ⟨.inr q.1, q.2⟩
        · rintro (q | ⟨q | q, k⟩)
          · exact .inr (.inl q)
          · exact .inl q
          · exact .inr (.inr ⟨q, k⟩)
      by_cases hpv : p = v
      · have : c < d := by
          have := hx d List.mem_cons_self
          omega
        refine ⟨d :: M', .cons f₁ c d t (by omega) hdn (.inr ((mem c).2 (.inl rfl))) this (by omega) ?_, by simp [len], out⟩
        rw [len, hP]; simp only [Nat.add_mul]; omega
      · refine ⟨d :: M', .cons f₁ p d t (by omega) hdn ?_ hpd (by omega) ?_, by simp [len], out⟩
        · rcases hp with q | q
          · exact .inl q
          · exact .inr ((mem p).2 (.inr ⟨q, hpv⟩))
        · rw [len, hP]; simp only [Nat.add_mul]; omega

/-- Remove any pebble; costs one erasure credit. -/
theorem Tower.delete {s e : Nat} {L : List Nat} (h : Tower s e L) : ∀ {v : Nat}, v ∈ L →
    ∃ L', Tower s (e + 1) L' ∧ L'.length + 1 = L.length ∧ ∀ x, x ∈ L' ↔ (x ∈ L ∧ x ≠ v) := by
  induction h with
  | nil => intro v hv; cases hv
  | @cons e e' M f p c hM he hc hp hpc hl hb ih =>
    intro v hv
    by_cases hcv : v = c
    · subst hcv
      refine ⟨M, hM.mono (by omega), rfl, fun x => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro q; exact ⟨.inr q, fun k => hc (k ▸ q)⟩
      · rintro ⟨q | q, k⟩; exacts [absurd q k, q]
    · have hvM : v ∈ M := by rcases List.mem_cons.1 hv with q | q; exacts [absurd q hcv, q]
      by_cases direct : p = v ∧ ∀ x, x ∈ M → ¬ (v < x ∧ x < c)
      · obtain ⟨rfl, none⟩ := direct
        obtain ⟨L', t, len, mem⟩ := hM.replace hvM hpc
          (fun x q k => none x q ⟨k.1, by have : x ≠ c := fun z => hc (z ▸ q)
                                          omega⟩) hl hb
        refine ⟨L', t.mono (by omega), by simp [len], fun x => ?_⟩
        rw [mem, List.mem_cons]
        constructor
        · rintro (q | q)
          · exact ⟨.inl q, by omega⟩
          · exact ⟨.inr q.1, q.2⟩
        · rintro ⟨q | q, k⟩; exacts [.inl q, .inr ⟨q, k⟩]
      · obtain ⟨M', t, len, mem⟩ := ih hvM
        have base : ∃ p', (p' = 0 ∨ p' ∈ M') ∧ p' < c ∧ p ≤ p' := by
          by_cases hpv : p = v
          · have : ∃ x, x ∈ M ∧ v < x ∧ x < c := by
              refine Classical.byContradiction fun no => direct ⟨hpv, fun x q k => no ⟨x, q, k⟩⟩
            obtain ⟨x, q, k₁, k₂⟩ := this
            exact ⟨x, .inr ((mem x).2 ⟨q, by omega⟩), k₂, by omega⟩
          · refine ⟨p, ?_, hpc, Nat.le_refl p⟩
            rcases hp with q | q
            · exact .inl q
            · exact .inr ((mem p).2 ⟨q, hpv⟩)
        obtain ⟨p', hp', hlt, hle⟩ := base
        have hP := two_pow_step hl
        refine ⟨c :: M', .cons f p' c t (by omega) (fun q => hc ((mem c).1 q).1) hp' hlt (by omega) ?_, by simp [len], ?_⟩
        · rw [len, hP]
          generalize 2 ^ (s - (M.length + 1)) = P at *
          simp only [Nat.add_mul] at hb ⊢
          have : f * (2 * P) = 2 * (f * P) := by rw [Nat.mul_left_comm]
          omega
        · intro x; simp only [List.mem_cons, mem]
          constructor
          · rintro (q | q); exacts [⟨.inl q, by omega⟩, ⟨.inr q.1, q.2⟩]
          · rintro ⟨q | q, k⟩; exacts [.inl q, .inr ⟨q, k⟩]

/-- Remove a pebble that has support close below; free of charge. -/
theorem Tower.undo {s e : Nat} {L : List Nat} (h : Tower s e L) : ∀ {v p : Nat}, v ∈ L → (p = 0 ∨ p ∈ L) → p < v →
    v - p ≤ 2 ^ (s - L.length) →
    ∃ L', Tower s e L' ∧ L'.length + 1 = L.length ∧ ∀ x, x ∈ L' ↔ (x ∈ L ∧ x ≠ v) := by
  induction h with
  | nil => intro v p hv; cases hv
  | @cons e e' M f q c hM he hc hq hqc hl hb ih =>
    intro v p hv hp hpv hgap
    simp only [List.length_cons] at hgap
    have hP := two_pow_step hl
    generalize hPd : 2 ^ (s - (M.length + 1)) = P at *
    have hf : f * (2 * P) = 2 * (f * P) := by rw [Nat.mul_left_comm]
    have hf2 : f = 0 ∨ P ≤ f * P := by
      rcases Nat.eq_zero_or_pos f with z | z
      · exact .inl z
      · exact .inr (Nat.le_mul_of_pos_left P z)
    by_cases hcv : v = c
    · subst hcv
      refine ⟨M, hM.mono (by omega), rfl, fun x => ?_⟩
      simp only [List.mem_cons]
      constructor
      · intro q; exact ⟨.inr q, fun k => hc (k ▸ q)⟩
      · rintro ⟨q | q, k⟩; exacts [absurd q k, q]
    · have hvM : v ∈ M := by rcases List.mem_cons.1 hv with z | z; exacts [absurd z hcv, z]
      have finish : ∀ {M' : List Nat} {e₁ : Nat} (f₁ p₁ : Nat), Tower s e₁ M' → M'.length + 1 = M.length →
          (∀ x, x ∈ M' ↔ (x ∈ M ∧ x ≠ v)) → e₁ + f₁ ≤ e' → (p₁ = 0 ∨ p₁ ∈ M') → p₁ < c →
          2 * (c - p₁) ≤ (f₁ + 2) * (2 * P) →
          ∃ L', Tower s e' L' ∧ L'.length + 1 = (c :: M).length ∧ ∀ x, x ∈ L' ↔ (x ∈ c :: M ∧ x ≠ v) := by
        intro M' e₁ f₁ p₁ t len mem h₁ h₂ h₃ h₄
        refine ⟨c :: M', .cons f₁ p₁ c t h₁ (fun z => hc ((mem c).1 z).1) h₂ h₃ (by omega) (by rw [len, hP]; exact h₄),
          by simp [len], ?_⟩
        intro x; simp only [List.mem_cons, mem]
        constructor
        · rintro (z | z); exacts [⟨.inl z, by omega⟩, ⟨.inr z.1, z.2⟩]
        · rintro ⟨z | z, k⟩; exacts [.inl z, .inr ⟨z, k⟩]
      by_cases hpc : p = c
      · subst hpc
        rcases Nat.eq_zero_or_pos f with z | z
        · subst z
          obtain ⟨M', t, len, mem⟩ := ih hvM hq (by omega) (by rw [hP]; omega)
          refine finish 0 q t len mem he ?_ hqc (by omega)
          rcases hq with k | k
          · exact .inl k
          · exact .inr ((mem q).2 ⟨k, by omega⟩)
        · obtain ⟨M', t, len, mem⟩ := hM.delete hvM
          refine finish (f - 1) q t len mem (by omega) ?_ hqc ?_
          · rcases hq with k | k
            · exact .inl k
            · exact .inr ((mem q).2 ⟨k, by omega⟩)
          · rw [show f - 1 + 2 = f + 1 by omega]; simp only [Nat.add_mul] at hb ⊢; omega
      · have hpM : p = 0 ∨ p ∈ M := by
          rcases hp with k | k
          · exact .inl k
          · rcases List.mem_cons.1 k with z | z; exacts [absurd z hpc, .inr z]
        obtain ⟨M', t, len, mem⟩ := ih hvM hpM hpv (by rw [hP]; omega)
        by_cases hqv : q = v
        · refine finish f p t len mem he ?_ (by omega) (by simp only [Nat.add_mul] at hb ⊢; omega)
          rcases hpM with k | k
          · exact .inl k
          · exact .inr ((mem p).2 ⟨k, by omega⟩)
        · refine finish f q t len mem he ?_ hqc (by simp only [Nat.add_mul] at hb ⊢; omega)
          rcases hq with k | k
          · exact .inl k
          · exact .inr ((mem q).2 ⟨k, hqv⟩)

/-- Every configuration reached from the empty path has a tower whose credit is the number of erasures. -/
theorem Run.tower {n s e : Nat} {σ : List Nat} {C : Config} (h : Run (path n) s empty σ e C) :
    ∃ L, Tower s e L ∧ L.length = count n C ∧ ∀ x, x ∈ L ↔ C x = true := by
  induction h with
  | start => exact ⟨[], .nil, (count_empty n).symm, fun x => by simp [empty]⟩
  | @move σ e B v h a b c ih =>
    obtain ⟨L, t, len, mem⟩ := ih
    have a1 : 1 ≤ v := a.1
    have a2 : v ≤ n := a.2
    have support : v - 1 = 0 ∨ v - 1 ∈ L := by
      rcases ready_path.1 b with q | q
      · exact .inl (by omega)
      · exact .inr ((mem _).2 q)
    cases hv : B v with
    | false =>
      have hc := count_place hv a1 a2
      have c' : count n (toggle B v) ≤ s := c
      refine ⟨v :: L, .cons 0 (v - 1) v t (by omega) (fun q => ?_) support (by omega) (by omega) ?_, by simp [len, hc], ?_⟩
      · rw [mem, hv] at q; cases q
      · have : 0 < 2 ^ (s - (L.length + 1)) := Nat.two_pow_pos _
        omega
      · intro x; rw [List.mem_cons, mem]
        by_cases hx : x = v
        · subst hx; simp [toggle_same, hv]
        · simp [toggle_ne _ hx, hx]
    | true =>
      have hc := count_remove hv a1 a2
      obtain ⟨L', t', len', mem'⟩ := t.undo (v := v) (p := v - 1) ((mem v).2 hv) support (by omega)
        (by have : 0 < 2 ^ (s - L.length) := Nat.two_pow_pos _
            omega)
      refine ⟨L', t', by omega, fun x => ?_⟩
      rw [mem', mem]
      by_cases hx : x = v
      · subst hx; simp [toggle_same, hv]
      · simp [toggle_ne _ hx, hx]
  | @erase σ e B v h a hv _ _ ih =>
    obtain ⟨L, t, len, mem⟩ := ih
    have hc := count_remove hv a.1 a.2
    obtain ⟨L', t', len', mem'⟩ := t.delete ((mem v).2 hv)
    have hc : count n (toggle B v) + 1 = count n B := hc
    refine ⟨L', t', by omega, fun x => ?_⟩
    rw [mem', mem]
    by_cases hx : x = v
    · subst hx; simp [toggle_same, hv]
    · simp [toggle_ne _ hx, hx]

theorem Tower.height {s e : Nat} {L : List Nat} (h : Tower s e L) : ∀ x, (x = 0 ∨ x ∈ L) →
    2 * x + 2 * 2 ^ (s - L.length) ≤ 2 * 2 ^ s + e * 2 ^ (s - 1) := by
  induction h with
  | nil =>
    intro x hx
    rcases hx with rfl | hx
    · simp
    · cases hx
  | @cons e e' M f p v hM he hv hp hpv hl hb ih =>
    intro x hx
    simp only [List.length_cons]
    have hP := two_pow_step hl
    have big : 2 ^ (s - (M.length + 1)) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : e * 2 ^ (s - 1) + f * 2 ^ (s - 1) ≤ e' * 2 ^ (s - 1) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ he
    have h₂ : f * 2 ^ (s - (M.length + 1)) ≤ f * 2 ^ (s - 1) := Nat.mul_le_mul_left _ big
    have hp' := ih p hp
    rw [hP] at hp'
    simp only [Nat.add_mul] at hb
    have old : ∀ y, (y = 0 ∨ y ∈ M) → 2 * y + 2 * 2 ^ (s - (M.length + 1)) ≤ 2 * 2 ^ s + e' * 2 ^ (s - 1) := by
      intro y hy; have := ih y hy; rw [hP] at this; omega
    rcases hx with hx | hx
    · exact old x (.inl hx)
    · rcases List.mem_cons.1 hx with hx | hx
      · subst hx; omega
      · exact old x (.inr hx)

/-- **Erasure law, clean end.** If a run ends with one pebble, on node `n`, then `n ≤ (e + 2) * 2 ^ (s - 2)`. -/
theorem erasure_law {n s e : Nat} {σ : List Nat} (hn : 1 ≤ n) (h : Run (path n) s empty σ e (single n)) :
    2 * n ≤ (e + 2) * 2 ^ (s - 1) := by
  obtain ⟨L, t, len, mem⟩ := h.tower
  rw [count_single hn (Nat.le_refl n)] at len
  match L, t, len, mem with
  | [x], t, _, mem =>
    have : x = n := by have := (mem x).1 List.mem_cons_self; simpa [single] using this
    subst this
    cases t with
    | cons f p _ hM he _ hp hpv hl hb =>
      have p0 : p = 0 := by rcases hp with q | q; exacts [q, by cases q]
      have : (f + 2) * 2 ^ (s - 1) ≤ (e + 2) * 2 ^ (s - 1) := Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_nil, Nat.zero_add] at hb
      omega

/-- **Erasure law, any end.** No run with `e` erasures ever puts a pebble beyond `2 ^ s - 1 + e * 2 ^ (s - 2)`. -/
theorem erasure_reach {n s e x : Nat} {σ : List Nat} {C : Config} (h : Run (path n) s empty σ e C)
    (hx : C x = true) : 2 * x + 2 ≤ 2 * 2 ^ s + e * 2 ^ (s - 1) := by
  obtain ⟨L, t, _, mem⟩ := h.tower
  have := t.height x (.inr ((mem x).2 hx))
  have : 0 < 2 ^ (s - L.length) := Nat.two_pow_pos _
  omega

/-- **Reversible ceiling, clean end.** -/
theorem reversible_ceiling {n s : Nat} {σ : List Nat} (hn : 1 ≤ n) (h : Run (path n) s empty σ 0 (single n)) :
    n ≤ 2 ^ (s - 1) := by
  have := erasure_law hn h; omega

/-- **Reversible ceiling, any end.** -/
theorem reversible_reach {n s x : Nat} {σ : List Nat} {C : Config} (h : Run (path n) s empty σ 0 C)
    (hx : C x = true) : x ≤ 2 ^ s - 1 := by
  have := erasure_reach h hx; omega

/-! ## 3. The least number of moves without erasures

`Cost n s L` is the cost of the divide step: reach a midpoint `m` with `s + 1` pebbles, go on to `m + k` with the
`s` pebbles left, then clear the midpoint with `s`. Every such cost is realised by a run, and every run costs at
least one of them. -/

inductive Cost : Nat → Nat → Nat → Prop
  | one (s : Nat) : Cost 1 (s + 1) 1
  | split {m k s a b c : Nat} : Cost m (s + 1) a → Cost m s b → Cost k s c → Cost (m + k) (s + 1) (a + b + c)

theorem Cost.pos {n s L : Nat} (h : Cost n s L) : 1 ≤ n ∧ 1 ≤ s ∧ 1 ≤ L := by
  induction h with
  | one s => omega
  | split _ _ _ i j k => omega

theorem Cost.mono {n s t L : Nat} (h : Cost n s L) (k : s ≤ t) : Cost n t L := by
  induction h generalizing t with
  | one s => obtain ⟨t, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩; exact .one t
  | split _ _ _ i j l =>
    obtain ⟨t, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    exact .split (i k) (j (by omega)) (l (by omega))

/-- Each cost is realised: from any configuration whose next `n` nodes are free. -/
theorem Cost.run {n s L : Nat} (h : Cost n s L) : ∀ {N S b : Nat} {A : Config}, b + n ≤ N → (b = 0 ∨ A b = true) →
    (∀ x, b < x → x ≤ b + n → A x = false) → count N A + s ≤ S →
    ∃ σ, Run (path N) S A σ 0 (toggle A (b + n)) ∧ σ.length = L := by
  induction h with
  | one s =>
    intro N S b A hN hb free cap
    refine ⟨[b + 1], .move (b + 1) .start ⟨by omega, hN⟩ (ready_path.2 ?_) ?_, rfl⟩
    · rcases hb with q | q
      · exact .inl (by omega)
      · exact .inr q
    · have := count_place (free (b + 1) (by omega) (by omega)) (n := N) (by omega) hN
      show count N _ ≤ S
      omega
  | @split m k s a b c hm hm' hk ih₁ ih₂ ih₃ =>
    intro N S o A hN hb free cap
    have m1 := hm.pos.1
    have k1 := hk.pos.1
    obtain ⟨σ₁, r₁, l₁⟩ := ih₁ (N := N) (S := S) (b := o) (A := A) (by omega) hb (fun x p q => free x p (by omega)) cap
    have cm := count_place (free (o + m) (by omega) (by omega)) (n := N) (by omega) (by omega)
    have ck := count_place (free (o + (m + k)) (by omega) (by omega)) (n := N) (by omega) (by omega)
    obtain ⟨σ₂, r₂, l₂⟩ := ih₃ (N := N) (S := S) (b := o + m) (A := toggle A (o + m)) (by omega)
      (.inr (by rw [toggle_same, free (o + m) (by omega) (by omega)]; rfl))
      (fun x p q => by rw [toggle_ne _ (by omega)]; exact free x (by omega) (by omega)) (by omega)
    obtain ⟨σ₃, r₃, l₃⟩ := ih₂ (N := N) (S := S) (b := o) (A := toggle A (o + (m + k))) (by omega)
      (hb.imp id fun q => by rw [toggle_ne _ (by omega)]; exact q)
      (fun x p q => by rw [toggle_ne _ (by omega)]; exact free x (by omega) (by omega)) (by omega)
    have r₃' := r₃.reverse (path_acyclic N) rfl (show count N _ ≤ S by omega)
    rw [toggle_comm] at r₃'
    rw [show o + m + k = o + (m + k) by omega] at r₂
    refine ⟨σ₃.reverse ++ (σ₂ ++ σ₁), (r₁.trans r₂).trans r₃', ?_⟩
    simp [l₁, l₂, l₃]; omega

theorem Cost.run_empty {n s L : Nat} (h : Cost n s L) : ∃ σ, Run (path n) s empty σ 0 (single n) ∧ σ.length = L := by
  have := h.run (N := n) (S := s) (b := 0) (A := empty) (by omega) (.inl rfl) (fun _ _ _ => rfl)
    (by rw [count_empty]; omega)
  simpa [empty_toggle] using this

/-- The part of a configuration on `1..m`. -/
def low (m : Nat) (C : Config) : Config := fun v => decide (v ≤ m) && C v
/-- The part beyond `m`, renumbered from `1`. -/
def shift (m : Nat) (C : Config) : Config := fun v => decide (1 ≤ v) && C (v + m)

theorem low_toggle_le {m v : Nat} (C : Config) (h : v ≤ m) : low m (toggle C v) = toggle (low m C) v := by
  funext w; by_cases k : w = v
  · subst k; simp [low, toggle, h]
  · simp [low, toggle, k]
theorem low_toggle_gt {m v : Nat} (C : Config) (h : m < v) : low m (toggle C v) = low m C := by
  funext w; by_cases k : w = v
  · subst k; have : ¬ w ≤ m := by omega
    simp [low, this]
  · simp [low, toggle, k]
theorem shift_toggle_gt {m v : Nat} (C : Config) (h : m < v) : shift m (toggle C v) = toggle (shift m C) (v - m) := by
  funext w; by_cases k : w = v - m
  · subst k; have : v - m + m = v := by omega
    have q : 1 ≤ v - m := by omega
    simp [shift, toggle, this, q]
  · have : w + m ≠ v := by omega
    simp [shift, toggle, k, this]
theorem shift_toggle_le {m v : Nat} (C : Config) (h : v ≤ m) : shift m (toggle C v) = shift m C := by
  funext w; by_cases k : 1 ≤ w
  · have : w + m ≠ v := by omega
    simp [shift, toggle, this]
  · simp [shift, k]

theorem count_low (C : Config) (m : Nat) : ∀ k, count (m + k) (low m C) = count m C
  | 0 => count_congr fun v _ h => by
    have : v ≤ m := h
    simp [low, this]
  | k + 1 => by
    have : ¬ m + k + 1 ≤ m := by omega
    show count (m + k) _ + _ = _
    rw [count_low C m k]; simp [low, this]

theorem count_shift (C : Config) (m : Nat) : ∀ k, count (m + k) C = count m C + count k (shift m C)
  | 0 => rfl
  | k + 1 => by
    show count (m + k) C + _ = count m C + (count k _ + _)
    rw [count_shift C m k]
    simp only [shift, show k + 1 + m = m + k + 1 by omega]; simp; omega

theorem count_le_of_le (C : Config) {m n : Nat} (h : m ≤ n) : count m C ≤ count n C := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h; rw [count_shift]; omega

theorem first_pebble {C : Config} : ∀ {n : Nat}, 1 ≤ count n C →
    ∃ a, 1 ≤ a ∧ a ≤ n ∧ C a = true ∧ ∀ x, 1 ≤ x → x < a → C x = false
  | 0, h => by simp [count] at h
  | n + 1, h => by
    by_cases k : 1 ≤ count n C
    · obtain ⟨a, h₁, h₂, h₃, h₄⟩ := first_pebble k
      exact ⟨a, h₁, by omega, h₃, h₄⟩
    · refine ⟨n + 1, by omega, by omega, ?_, fun x p q => count_zero (n := n) (by omega) x p (by omega)⟩
      simp only [count] at h
      cases q : C (n + 1) <;> simp_all

theorem two_pebbles {C : Config} : ∀ {n : Nat}, 2 ≤ count n C →
    ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ C a = true ∧ C b = true ∧ ∀ x, 1 ≤ x → x < a → C x = false
  | 0, h => by simp [count] at h
  | n + 1, h => by
    by_cases k : 2 ≤ count n C
    · obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := two_pebbles k
      exact ⟨a, b, h₁, h₂, by omega, h₄⟩
    · simp only [count] at h
      cases q : C (n + 1) with
      | false => simp [q] at h; omega
      | true =>
        simp [q] at h
        obtain ⟨a, h₁, h₂, h₃, h₄⟩ := first_pebble (n := n) (C := C) (by omega)
        exact ⟨a, n + 1, h₁, by omega, by omega, h₃, q, h₄⟩

theorem count_two {C : Config} {a b n : Nat} (h₁ : 1 ≤ a) (h₂ : a < b) (h₃ : b ≤ n) (ha : C a = true) (hb : C b = true) :
    2 ≤ count n C := by
  have p := count_remove ha (n := n) h₁ (by omega)
  have q := count_remove (C := toggle C a) (v := b) (n := n) (by rw [toggle_ne _ (by omega)]; exact hb) (by omega) h₃
  omega

section Projections
variable {n m k s t e : Nat} {A B : Config} {σ : List Nat}

/-- Forget everything beyond node `m`. -/
theorem Run.low (h : Run (path n) s A σ e B) (z : e = 0)
    (cap : ∀ σ₁ σ₂ e₁ D, σ = σ₂ ++ σ₁ → Run (path n) s A σ₁ e₁ D → count n (low m D) ≤ t) :
    Run (path n) t (low m A) (σ.filter fun v => decide (v ≤ m)) 0 (ReversiblePebblingThermo.low m B) := by
  induction h with
  | start => exact .start
  | @move σ e B v h a b c ih =>
    have ih := ih z fun σ₁ σ₂ e₁ D q => cap σ₁ (v :: σ₂) e₁ D (by rw [q]; rfl)
    have here := cap (v :: σ) [] e _ rfl (.move v h a b c)
    by_cases hv : v ≤ m
    · rw [low_toggle_le _ hv] at here ⊢
      rw [List.filter_cons_of_pos (by simpa using hv)]
      refine .move v ih a (ready_path.2 ?_) here
      rcases ready_path.1 b with q | q
      · exact .inl q
      · exact .inr (by simp [ReversiblePebblingThermo.low, q]; omega)
    · rw [low_toggle_gt _ (by omega), List.filter_cons_of_neg (by simpa using hv)]
      exact ih
  | erase => omega

/-- Forget everything up to node `m`. -/
theorem Run.high (h : Run (path (m + k)) s A σ e B) (z : e = 0)
    (cap : ∀ σ₁ σ₂ e₁ D, σ = σ₂ ++ σ₁ → Run (path (m + k)) s A σ₁ e₁ D → count k (shift m D) ≤ t) :
    Run (path k) t (shift m A) ((σ.filter fun v => decide (m < v)).map (· - m)) 0 (shift m B) := by
  induction h with
  | start => exact .start
  | @move σ e B v h a b c ih =>
    have ih := ih z fun σ₁ σ₂ e₁ D q => cap σ₁ (v :: σ₂) e₁ D (by rw [q]; rfl)
    have here := cap (v :: σ) [] e _ rfl (.move v h a b c)
    have hvn : v ≤ m + k := a.2
    by_cases hv : m < v
    · rw [shift_toggle_gt _ hv] at here ⊢
      rw [List.filter_cons_of_pos (by simpa using hv), List.map_cons]
      refine .move (v - m) ih ⟨by omega, by show v - m ≤ k; omega⟩ (ready_path.2 ?_) here
      by_cases q : v - m ≤ 1
      · exact .inl q
      · refine .inr ?_
        rcases ready_path.1 b with p | p
        · omega
        · have : v - m - 1 + m = v - 1 := by omega
          simp [shift, this, p]; omega
    · rw [shift_toggle_le _ (by omega), List.filter_cons_of_neg (by simpa using hv)]
      exact ih
  | erase => omega

theorem Run.shrink (h : Run (path n) s A σ e B) (hm : m ≤ n) (small : ∀ v, v ∈ σ → v ≤ m) :
    Run (path m) s A σ e B := by
  induction h with
  | start => exact .start
  | @move σ e B v h a b c ih =>
    exact .move v (ih fun w q => small w (List.mem_cons_of_mem _ q)) ⟨a.1, small v List.mem_cons_self⟩ b
      (Nat.le_trans (count_le_of_le _ hm) c)
  | @erase σ e B v h a b c d ih =>
    exact .erase v (ih fun w q => small w (List.mem_cons_of_mem _ q)) ⟨a.1, small v List.mem_cons_self⟩ b c
      (Nat.le_trans (count_le_of_le _ hm) d)

theorem Run.touched {G : Dag} (h : Run G s A σ e B) {w : Nat} (k : B w ≠ A w) : w ∈ σ := by
  induction h with
  | start => exact absurd rfl k
  | @move σ e B v h a b c ih =>
    by_cases q : w = v
    · rw [q]; exact List.mem_cons_self
    · rw [toggle_ne _ q] at k; exact List.mem_cons_of_mem _ (ih k)
  | @erase σ e B v h a b c d ih =>
    by_cases q : w = v
    · rw [q]; exact List.mem_cons_self
    · rw [toggle_ne _ q] at k; exact List.mem_cons_of_mem _ (ih k)

/-- The moves alone determine where a run ends. -/
theorem Run.end_unique {G : Dag} (h : Run G s A σ e B) : ∀ {f : Nat} {D : Config}, Run G s A σ f D → D = B := by
  induction h with
  | start => intro f D k; cases k; rfl
  | move v _ _ _ _ ih =>
    intro f D k
    cases k with
    | move _ r => rw [ih r]
    | erase _ r => rw [ih r]
  | erase v _ _ _ _ _ ih =>
    intro f D k
    cases k with
    | move _ r => rw [ih r]
    | erase _ r => rw [ih r]
end Projections

theorem filter_split (m : Nat) (σ : List Nat) :
    (σ.filter fun v => decide (v ≤ m)).length + (σ.filter fun v => decide (m < v)).length = σ.length := by
  induction σ with
  | nil => rfl
  | cons v σ ih => by_cases h : v ≤ m <;> simp [h, Nat.not_lt.2, Nat.lt_of_not_le] <;> omega

theorem filter_short {m y : Nat} {σ : List Nat} (h : y ∈ σ) (hy : m < y) :
    (σ.filter fun v => decide (v ≤ m)).length < σ.length := by
  have := filter_split m σ
  have : 0 < (σ.filter fun v => decide (m < v)).length := List.length_pos_of_mem (List.mem_filter.2 ⟨h, by simpa using hy⟩)
  omega

theorem exists_max {P : Nat → Prop} (n : Nat) : ∀ d, (∃ m, P m ∧ n ≤ m + d) → (∀ m, P m → m < n) →
    ∃ m, P m ∧ ∀ m', P m' → m' ≤ m
  | 0, ⟨m, h, k⟩, b => absurd (b m h) (by omega)
  | d + 1, ⟨m, h, k⟩, b => by
    by_cases q : ∃ m', P m' ∧ m < m'
    · obtain ⟨m', h', l⟩ := q
      exact exists_max n d ⟨m', h', by omega⟩ b
    · exact ⟨m, h, fun m' h' => Nat.le_of_not_lt fun l => q ⟨m', h', l⟩⟩

/-- **No strategy beats the recursion.** -/
theorem run_cost (n : Nat) : ∀ {s : Nat} {σ : List Nat}, 1 ≤ n → Run (path n) s empty σ 0 (single n) →
    ∃ L, L ≤ σ.length ∧ Cost n s L := by
  induction n using Nat.strongRecOn with
  | _ n IH =>
  intro s
  suffices H : ∀ ℓ, ∀ {σ : List Nat}, σ.length = ℓ → 1 ≤ n → Run (path n) s empty σ 0 (single n) →
      ∃ L, L ≤ σ.length ∧ Cost n s L by
    intro σ; exact H _ rfl
  intro ℓ
  induction ℓ using Nat.strongRecOn with
  | _ ℓ JH =>
  intro σ hℓ hn run
  -- either a shorter run exists, or `σ` is as short as possible
  by_cases shorter : ∃ σ', σ'.length < σ.length ∧ Run (path n) s empty σ' 0 (single n)
  · obtain ⟨σ', hs, r'⟩ := shorter
    obtain ⟨L, hL, c⟩ := JH σ'.length (by omega) rfl hn r'
    exact ⟨L, by omega, c⟩
  have best : ∀ σ', Run (path n) s empty σ' 0 (single n) → σ.length ≤ σ'.length := fun σ' r' =>
    Nat.le_of_not_lt fun q => shorter ⟨σ', q, r'⟩
  have cap : ∀ {ρ : List Nat} {e : Nat} {D : Config}, Run (path n) s empty ρ e D → count n D ≤ s :=
    fun r => r.capacity (by show count n empty ≤ s; rw [count_empty]; omega)
  have s1 : 1 ≤ s := by have := cap run; rwa [count_single hn (Nat.le_refl n)] at this
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  rcases Nat.lt_or_ge n 2 with n2 | n2
  · obtain rfl : n = 1 := by omega
    refine ⟨1, ?_, .one t⟩
    cases σ with
    | cons v σ => simp
    | nil =>
      have : ∀ {ρ : List Nat} {e : Nat} {D : Config}, Run (path 1) (t + 1) empty ρ e D → ρ = [] → D 1 = false := by
        intro ρ e D r q; cases r with
        | start => rfl
        | move => cases q
        | erase => cases q
      have := this run rfl
      simp [single] at this
  -- `P m`: at some moment `m` is the lowest pebble and there is another one
  let P : Nat → Prop := fun m => 1 ≤ m ∧ m < n ∧ ∃ σ₁ σ₂ D y, σ = σ₂ ++ σ₁ ∧ Run (path n) (t + 1) empty σ₁ 0 D ∧
    Run (path n) (t + 1) D σ₂ 0 (single n) ∧ D m = true ∧ (∀ x, 1 ≤ x → x < m → D x = false) ∧ m < y ∧ y ≤ n ∧ D y = true
  have cut : ∀ {σ₁ σ₂ : List Nat} {e₁ : Nat} {D : Config}, σ = σ₂ ++ σ₁ → Run (path n) (t + 1) empty σ₁ e₁ D →
      Run (path n) (t + 1) empty σ₁ 0 D ∧ Run (path n) (t + 1) D σ₂ 0 (single n) := by
    intro σ₁ σ₂ e₁ D q r
    obtain ⟨a, b, D', z, r₁, r₂⟩ := Run.split (q ▸ run)
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [r₁.end_unique r]; exact ⟨r₁, r₂⟩
  have off : ∀ {ρ : List Nat} {e : Nat} {D : Config}, Run (path n) (t + 1) empty ρ e D → ∀ x, ¬ (1 ≤ x ∧ x ≤ n) → D x = false :=
    fun r x hx => r.outside (w := x) hx
  -- two pebbles at some moment give such an `m`
  have found : ∀ {σ₁ σ₂ : List Nat} {e₁ : Nat} {D : Config}, σ = σ₂ ++ σ₁ → Run (path n) (t + 1) empty σ₁ e₁ D →
      2 ≤ count n D → e₁ = 0 → Run (path n) (t + 1) D σ₂ 0 (single n) → ∃ m, P m ∧ D m = true := by
    intro σ₁ σ₂ e₁ D q r₁ two z r₂
    obtain ⟨a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ := two_pebbles two
    subst z
    exact ⟨a, ⟨h₁, by omega, σ₁, σ₂, D, b, q, r₁, r₂, h₄, h₆, h₂, h₃, h₅⟩, h₄⟩
  -- just before the last move there are two pebbles
  have ⟨last, t1⟩ : (∃ m, P m) ∧ 1 ≤ t := by
    have key : ∀ {ρ : List Nat} {e : Nat} {D : Config}, Run (path n) (t + 1) empty ρ e D → ρ = σ → e = 0 → D = single n →
        ∃ v ρ' B, σ = [v] ++ ρ' ∧ Run (path n) (t + 1) empty ρ' 0 B ∧ Run (path n) (t + 1) B [v] 0 (single n) ∧
          1 ≤ v ∧ v ≤ n ∧ (v ≤ 1 ∨ B (v - 1) = true) ∧ B = toggle (single n) v := by
      intro ρ e D r h₁ h₂ h₃
      cases r with
      | start => have := congrFun h₃ n; simp [empty, single] at this
      | @move ρ' _ B v r a b c =>
        subst h₂
        refine ⟨v, ρ', B, h₁.symm, r, ?_, a.1, a.2, ready_path.1 b, by rw [← h₃, toggle_toggle]⟩
        rw [← h₃]; exact .move v .start a b c
      | erase => omega
    obtain ⟨v, ρ', B, q, r₁, r₂, v1, vn, rd, hB⟩ := key run rfl rfl rfl
    have hvn : v ≠ n := by
      intro h; subst h
      rcases rd with h | h
      · omega
      · rw [hB, toggle_ne _ (by omega)] at h; simp [single] at h; omega
    have two : 2 ≤ count n B := by
      refine count_two (a := v) (b := n) v1 (by omega) (Nat.le_refl n) ?_ ?_
      · rw [hB, toggle_same]; simp [single, hvn]
      · rw [hB, toggle_ne _ (Ne.symm hvn)]; simp [single]
    refine ⟨?_, by have := cap r₁; omega⟩
    obtain ⟨m, h, _⟩ := found q r₁ two rfl r₂
    exact ⟨m, h⟩
  obtain ⟨m, hP, top⟩ := exists_max n n (by obtain ⟨m, h⟩ := last; exact ⟨m, h, by omega⟩) (fun m (h : P m) => h.2.1)
  obtain ⟨m1, mn, σ₁, σ₂, D, y, hσ, r₁, r₂, hDm, hDlow, hmy, hyn, hDy⟩ := hP
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  -- beyond `m` there are never `t + 1` pebbles
  have high_cap : ∀ ρ₁ ρ₂ e₁ X, σ = ρ₂ ++ ρ₁ → Run (path (m + k)) (t + 1) empty ρ₁ e₁ X → count k (shift m X) ≤ t := by
    intro ρ₁ ρ₂ e₁ X q r
    refine Classical.byContradiction fun big => ?_
    have total := cap r
    rw [count_shift] at total
    have none := count_zero (n := m) (C := X) (by omega)
    obtain ⟨r', r''⟩ := cut q r
    obtain ⟨m', hm', hX⟩ := found q r' (by rw [count_shift]; omega) rfl r''
    rw [none m' hm'.1 (top m' hm')] at hX
    cases hX
  have hi := run.high rfl high_cap
  rw [show shift m empty = empty by funext w; simp [shift, empty],
    show shift m (single (m + k)) = single k by
      funext w; by_cases h : w = k
      · subst h; have : 1 ≤ w := by omega
        simp [shift, single, this, Nat.add_comm]
      · have : w + m ≠ m + k := by omega
        simp [shift, single, h, this]] at hi
  have lowD : low m D = single m := by
    funext w
    by_cases h : w = m
    · subst h; simp [low, single, hDm]
    · by_cases h' : w < m
      · have : D w = false := by
          by_cases h1 : 1 ≤ w
          · exact hDlow w h1 h'
          · exact off r₁ w (by omega)
        simp [low, single, h, this]
      · have : ¬ w ≤ m := by omega
        simp [low, single, h, this]
  have lowE : low m empty = empty := by funext w; simp [low, empty]
  have small : ∀ ρ : List Nat, ∀ v, v ∈ (ρ.filter fun v => decide (v ≤ m)) → v ≤ m := fun ρ v h => by
    simpa using (List.mem_filter.1 h).2
  have lowcap : ∀ {ρ : List Nat} {e₁ : Nat} {X : Config}, Run (path (m + k)) (t + 1) empty ρ e₁ X →
      count (m + k) (low m X) ≤ t + 1 := fun r => by
    rw [count_low]; have := cap r; rw [count_shift] at this; omega
  have lo₁ := (r₁.low (m := m) rfl fun _ _ _ _ _ r => lowcap r).shrink (by omega) (small σ₁)
  rw [lowE, lowD] at lo₁
  -- after that moment there are never `t + 1` pebbles up to `m`, or a shortcut would exist
  have low_cap : ∀ ρ₁ ρ₂ e₁ X, σ₂ = ρ₂ ++ ρ₁ → Run (path (m + k)) (t + 1) D ρ₁ e₁ X → count (m + k) (low m X) ≤ t := by
    intro ρ₁ ρ₂ e₁ X q r
    refine Classical.byContradiction fun big => ?_
    rw [count_low] at big
    have q' : σ = ρ₂ ++ (ρ₁ ++ σ₁) := by rw [hσ, q, List.append_assoc]
    obtain ⟨r', r''⟩ := cut q' (r₁.trans r)
    have total := cap r'
    rw [count_shift] at total
    have none := count_zero (n := k) (C := shift m X) (by omega)
    have lowX : low m X = X := by
      funext w
      by_cases h : w ≤ m
      · simp [low, h]
      · have : X w = false := by
          by_cases h' : w ≤ m + k
          · have := none (w - m) (by omega) (by omega)
            have e₁ : w - m + m = w := by omega
            have e₂ : 1 ≤ w - m := by omega
            simpa [shift, e₁, e₂] using this
          · exact off r' w (by omega)
        simp [low, this]
    have short := r'.low (m := m) rfl fun _ _ _ _ _ r => lowcap r
    rw [lowE, lowX] at short
    have h₁ := best _ (short.trans r'')
    have h₂ := filter_short (m := m) (σ := ρ₁ ++ σ₁)
      (List.mem_append_right _ (r₁.touched (w := y) (by rw [hDy]; simp [empty]))) hmy
    rw [q'] at h₁
    simp only [List.length_append] at h₁ h₂
    omega
  have lo₂ := (r₂.low (m := m) rfl low_cap).shrink (by omega) (small σ₂)
  rw [lowD, show low m (single (m + k)) = empty by
    funext w; by_cases h : w = m + k
    · have : ¬ w ≤ m := by omega
      simp [low, this, empty]
    · simp [low, single, h, empty]] at lo₂
  have lo₂ := lo₂.reverse (path_acyclic m) rfl (by
    show count m _ ≤ t; rw [count_single m1 (Nat.le_refl m)]; exact t1)
  obtain ⟨a, ha, ca⟩ := IH m (by omega) m1 lo₁
  obtain ⟨b, hb, cb⟩ := IH m (by omega) m1 lo₂
  obtain ⟨c, hc, cc⟩ := IH k (by omega) (by omega) hi
  refine ⟨a + b + c, ?_, .split ca cb cc⟩
  have := filter_split m σ
  rw [List.length_map] at hc
  rw [List.length_reverse] at hb
  have h₃ : (σ.filter fun v => decide (v ≤ m)).length =
      (σ₂.filter fun v => decide (v ≤ m)).length + (σ₁.filter fun v => decide (v ≤ m)).length := by
    rw [hσ, List.filter_append, List.length_append]
  omega

/-- **Exact time under a space budget.** `L` moves are enough and necessary exactly when `L` is the least cost. -/
theorem least_moves {n s L : Nat} (hn : 1 ≤ n) (h : Cost n s L) (least : ∀ L', Cost n s L' → L ≤ L') :
    (∃ σ, Run (path n) s empty σ 0 (single n) ∧ σ.length = L) ∧
    ∀ σ, Run (path n) s empty σ 0 (single n) → L ≤ σ.length := by
  refine ⟨h.run_empty, fun σ r => ?_⟩
  obtain ⟨L', k, c⟩ := run_cost n hn r
  exact Nat.le_trans (least L' c) k

/-! ### Bounds that follow from the recursion -/

theorem Cost.length_le {n s L : Nat} (h : Cost n s L) : n ≤ 2 ^ (s - 1) := by
  induction h with
  | one s => exact Nat.two_pow_pos _
  | @split m k s a b c _ hm hk _ i j =>
    have := hm.pos.2.1
    have : 2 ^ (s + 1 - 1) = 2 * 2 ^ (s - 1) := by
      rw [show s + 1 - 1 = (s - 1) + 1 by omega, Nat.pow_succ]; omega
    omega

/-- Two lines below the true cost: slope two up to the budget, slope four beyond it. -/
theorem Cost.lines {n s L : Nat} (h : Cost n s L) : 2 * n ≤ L + 1 ∧ 4 * n ≤ L + 2 * s + 1 := by
  induction h with
  | one s => omega
  | split _ _ _ i j k => omega

/-- **Every node past the budget costs two extra moves.** -/
theorem overhead {n s : Nat} {σ : List Nat} (hn : 1 ≤ n) (h : Run (path n) s empty σ 0 (single n)) :
    (2 * n - 1) + 2 * (n - s) ≤ σ.length := by
  obtain ⟨L, k, c⟩ := run_cost n hn h
  have := c.lines; omega

/-- No recomputation is possible only with one pebble per node. -/
theorem no_overhead {n s : Nat} {σ : List Nat} (hn : 1 ≤ n) (h : Run (path n) s empty σ 0 (single n))
    (k : σ.length = 2 * n - 1) : n ≤ s := by
  have := overhead hn h; omega

theorem Cost.at_least_space {L : Nat} : ∀ {k n s : Nat}, Cost n s L → n = 2 ^ k → s = k + 1 → k * 2 ^ k + 1 ≤ L := by
  intro k
  induction k generalizing L with
  | zero => intro n s h _ _; have := h.pos; omega
  | succ k ih =>
    intro n s h hn hs
    cases h with
    | one s => have : 0 < 2 ^ k := Nat.two_pow_pos _; rw [Nat.pow_succ] at hn; omega
    | @split m r s a b c ha hb hc =>
      obtain rfl : s = k + 1 := by omega
      have h₁ := hb.length_le
      have h₂ := hc.length_le
      simp only [Nat.add_sub_cancel] at h₁ h₂
      rw [Nat.pow_succ] at hn
      have b' := ih hb (by omega) rfl
      have c' := ih hc (by omega) rfl
      have a' := ha.lines.1
      have : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by
        rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]; omega
      omega

/-- **Superlinear time at the smallest space.** With `k + 1` pebbles, node `2 ^ k` needs at least `k * 2 ^ k + 1` moves. -/
theorem superlinear {k : Nat} {σ : List Nat} (h : Run (path (2 ^ k)) (k + 1) empty σ 0 (single (2 ^ k))) :
    k * 2 ^ k + 1 ≤ σ.length := by
  obtain ⟨L, q, c⟩ := run_cost _ (Nat.two_pow_pos k) h
  exact Nat.le_trans (c.at_least_space rfl rfl) q

/-- **Bennett's recursion.** Node `2 ^ k` with `k + 1` pebbles in `3 ^ k` moves. -/
theorem Cost.bennett : ∀ k, Cost (2 ^ k) (k + 1) (3 ^ k)
  | 0 => .one 0
  | k + 1 => by
    have h := Cost.bennett k
    have := Cost.split (h.mono (Nat.le_succ _)) h h
    rwa [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega,
      show 3 ^ k + 3 ^ k + 3 ^ k = 3 ^ (k + 1) by rw [Nat.pow_succ]; omega] at this

theorem bennett (k : Nat) : ∃ σ, Run (path (2 ^ k)) (k + 1) empty σ 0 (single (2 ^ k)) ∧ σ.length = 3 ^ k :=
  (Cost.bennett k).run_empty

/-- `3 ^ k` is not optimal: at node 8 with 4 pebbles 25 moves do, not 27. -/
theorem bennett_not_optimal : Cost 8 4 25 := by
  have c1 := fun s => Cost.one s
  have c2 : ∀ s, Cost 2 (s + 2) 3 := fun s => .split (m := 1) (k := 1) (c1 _) (c1 _) (c1 _)
  have c3 : ∀ s, Cost 3 (s + 3) 5 := fun s => .split (m := 1) (k := 2) (c1 _) (c1 _) (c2 _)
  have c4 : Cost 4 4 7 := .split (m := 1) (k := 3) (c1 _) (c1 _) (c3 0)
  have c4' : Cost 4 3 9 := .split (m := 2) (k := 2) (c2 1) (c2 0) (c2 0)
  exact .split (m := 4) (k := 4) c4 c4' c4'

theorem Cost.full_space : ∀ {n s : Nat}, 1 ≤ n → n ≤ s → Cost n s (2 * n - 1)
  | 1, s, _, h => by obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩; exact .one t
  | n + 2, s, _, h => by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    have := Cost.split (.one (r + 1)) (.one r) (Cost.full_space (n := n + 1) (s := r + 1) (by omega) (by omega))
    rwa [show 1 + (n + 1) = n + 2 by omega, show 1 + 1 + (2 * (n + 1) - 1) = 2 * (n + 2) - 1 by omega] at this

/-- The window where slope four is attained: `s ≤ n` and `2 (n - 1) ≤ s (s - 1)`. -/
theorem Cost.window : ∀ {s n : Nat}, 1 ≤ s → s ≤ n → 2 * n ≤ s * (s - 1) + 2 → Cost n s (4 * n - 2 * s - 1)
  | 0, _, h, _, _ => by omega
  | 1, n, _, h, k => by obtain rfl : n = 1 := by omega
                        exact .one 0
  | s + 2, n, _, h, k => by
    have e : (s + 2) * (s + 2 - 1) = (s + 1) * (s + 1 - 1) + 2 * (s + 1) := by
      simp only [Nat.add_sub_cancel, show s + 2 - 1 = s + 1 by omega]
      rw [show s + 2 = s + 1 + 1 by omega, Nat.add_mul, Nat.mul_add]; omega
    rw [e] at k
    -- the midpoint: as close to `s + 1` as the rest allows
    let r := max 1 (min (s + 1) (n - (s + 1)))
    have r1 : 1 ≤ r ∧ r ≤ s + 1 ∧ r < n ∧ s + 1 ≤ n - r := by omega
    have sq : 2 * s ≤ (s + 1) * (s + 1 - 1) := by
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
      rcases Nat.eq_zero_or_pos s with z | z
      · subst z; simp
      · have := Nat.le_mul_of_pos_left s z; omega
    have k' : 2 * (n - r) ≤ (s + 1) * (s + 1 - 1) + 2 := by omega
    have a := Cost.full_space (n := r) (s := s + 2) r1.1 (by omega)
    have b := Cost.full_space (n := r) (s := s + 1) r1.1 r1.2.1
    have c := Cost.window (s := s + 1) (n := n - r) (by omega) r1.2.2.2 k'
    have := Cost.split a b c
    rwa [show r + (n - r) = n by omega,
      show 2 * r - 1 + (2 * r - 1) + (4 * (n - r) - 2 * (s + 1) - 1) = 4 * n - 2 * (s + 2) - 1 by omega] at this

/-- **Exact time from `s` nodes to `1 + s (s - 1) / 2` nodes:** `4 n - 2 s - 1` moves. -/
theorem exact_window {n s : Nat} (h₁ : 1 ≤ s) (h₂ : s ≤ n) (h₃ : 2 * n ≤ s * (s - 1) + 2) :
    (∃ σ, Run (path n) s empty σ 0 (single n) ∧ σ.length = 4 * n - 2 * s - 1) ∧
    ∀ σ, Run (path n) s empty σ 0 (single n) → 4 * n - 2 * s - 1 ≤ σ.length :=
  least_moves (by omega) (Cost.window h₁ h₂ h₃) fun L c => by have := c.lines; omega

/-- `(1, 1) ↦ 1` and Pascal's rule: `reach j s = C(s-1, 0) + ... + C(s-1, j)` nodes. -/
def reach : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 1 => 1
  | j + 1, s + 2 => reach (j + 1) (s + 1) + reach j (s + 1)

/-- The same rule with every recursion level doubled: `C(s-1, 0) + 2 C(s-1, 1) + ... + 2 ^ j C(s-1, j)` moves. -/
def effort : Nat → Nat → Nat
  | _, 0 => 0
  | 0, _ + 1 => 1
  | _ + 1, 1 => 1
  | j + 1, s + 2 => effort (j + 1) (s + 1) + 2 * effort j (s + 1)

/-- **Binomial family.** Recursion depth `j` with `s` pebbles reaches `reach j s` nodes in `effort j s` moves. -/
theorem Cost.binomial : ∀ (s j : Nat), Cost (reach j (s + 1)) (s + 1) (effort j (s + 1))
  | s, 0 => .one s
  | 0, j + 1 => .one 0
  | s + 1, j + 1 => by
    have h := Cost.binomial s j
    have := Cost.split (h.mono (Nat.le_succ _)) h (Cost.binomial s (j + 1))
    show Cost (reach (j + 1) (s + 1) + reach j (s + 1)) _ (effort (j + 1) (s + 1) + 2 * effort j (s + 1))
    rwa [Nat.add_comm (reach j (s + 1)), show effort j (s + 1) + effort j (s + 1) + effort (j + 1) (s + 1) =
      effort (j + 1) (s + 1) + 2 * effort j (s + 1) by omega] at this

/-- Full depth gives back Bennett's numbers. -/
theorem binomial_full : ∀ (s j : Nat), s ≤ j → reach j (s + 1) = 2 ^ s ∧ effort j (s + 1) = 3 ^ s
  | 0, 0, _ => ⟨rfl, rfl⟩
  | 0, j + 1, _ => ⟨rfl, rfl⟩
  | s + 1, j + 1, h => by
    have a := binomial_full s (j + 1) (by omega)
    have b := binomial_full s j (by omega)
    constructor
    · show reach (j + 1) (s + 1) + reach j (s + 1) = _
      rw [a.1, b.1, Nat.pow_succ]; omega
    · show effort (j + 1) (s + 1) + 2 * effort j (s + 1) = _
      rw [a.2, b.2, Nat.pow_succ]; omega

/-! ### A certificate for a lower bound on time

`T s n` is a table of prices. If it never rises faster than the recursion allows, it is a lower bound for every
strategy. -/

structure PriceTable (N S : Nat) (T : Nat → Nat → Nat) : Prop where
  first : ∀ s, s < S → T (s + 1) 1 ≤ 1
  step : ∀ s n m, s < S → n ≤ N → 1 ≤ m → m < n → T (s + 1) n ≤ T (s + 1) m + T s m + T s (n - m)

theorem PriceTable.le_cost {N S : Nat} {T : Nat → Nat → Nat} (h : PriceTable N S T) {n s L : Nat} (c : Cost n s L)
    (hn : n ≤ N) (hs : s ≤ S) : T s n ≤ L := by
  induction c with
  | one s => exact h.first s hs
  | @split m k s a b c ca cb cc i j l =>
    have := h.step s (m + k) m hs hn ca.pos.1 (by have := cc.pos; omega)
    rw [Nat.add_sub_cancel_left] at this
    have := i (by omega) hs
    have := j (by omega) (by omega)
    have := l (by omega) (by omega)
    omega

theorem PriceTable.bound {N S : Nat} {T : Nat → Nat → Nat} (h : PriceTable N S T) {n s : Nat} {σ : List Nat}
    (hn : 1 ≤ n) (hN : n ≤ N) (hs : s ≤ S) (r : Run (path n) s empty σ 0 (single n)) : T s n ≤ σ.length := by
  obtain ⟨L, k, c⟩ := run_cost n hn r
  exact Nat.le_trans (h.le_cost c hN hs) k

/-! ## 4. Strategies that meet the erasure law -/

theorem Run.lift {n N s e : Nat} {A B : Config} {σ : List Nat} (h : Run (path n) s A σ e B) (hN : n ≤ N)
    (hA : ∀ x, n < x → A x = false) : Run (path N) s A σ e B := by
  have key : ∀ {ρ : List Nat} {e : Nat} {D : Config}, Run (path n) s A ρ e D → count N D = count n D := by
    intro ρ e D r
    obtain ⟨k, rfl⟩ := Nat.le.dest hN
    rw [count_shift, count_congr (C := shift n D) (D := empty) (n := k) fun v h _ => ?_, count_empty]; · rfl
    have := r.outside (w := v + n) (fun q => by have : v + n ≤ n := q.2; omega)
    simp [shift, empty, this, hA (v + n) (by omega)]
  induction h with
  | start => exact .start
  | move v h a b c ih =>
    exact .move v ih ⟨a.1, Nat.le_trans a.2 hN⟩ b (by have := key (.move v h a b c); show count N _ ≤ s; rw [this]; exact c)
  | erase v h a b c d ih =>
    exact .erase v ih ⟨a.1, Nat.le_trans a.2 hN⟩ b c
      (by have := key (.erase v h a b c d); show count N _ ≤ s; rw [this]; exact d)

theorem single_far {n x : Nat} (h : x ≠ n) : single n x = false := by simp [single, h]
theorem single_same (n : Nat) : single n n = true := by simp [single]

/-- Taking a pebble away is always allowed; it costs at most one erasure. -/
theorem Run.discard {G : Dag} {s : Nat} {B : Config} {v : Nat} (a : G.IsNode v) (hv : B v = true)
    (cap : count G.size B ≤ s) : ∃ e, e ≤ 1 ∧ Run G s B [v] e (toggle B v) := by
  have := count_remove hv a.1 a.2
  by_cases h : G.Ready B v
  · exact ⟨0, by omega, .move v .start a h (by omega)⟩
  · exact ⟨1, by omega, .erase v .start a hv h (by omega)⟩

theorem Cost.exists : ∀ {s n : Nat}, 1 ≤ n → n ≤ 2 ^ s → ∃ L, Cost n (s + 1) L
  | 0, n, h, k => ⟨1, by obtain rfl : n = 1 := by omega
                         exact .one 0⟩
  | s + 1, n, h, k => by
    by_cases q : n ≤ 2 ^ s
    · obtain ⟨L, c⟩ := Cost.exists h q; exact ⟨L, c.mono (Nat.le_succ _)⟩
    · rw [Nat.pow_succ] at k
      obtain ⟨a, ca⟩ := Cost.exists (s := s) (n := n - 2 ^ s) (by omega) (by omega)
      have := Cost.split (ca.mono (Nat.le_succ _)) ca (Cost.bennett s)
      exact ⟨_, by rwa [show n - 2 ^ s + 2 ^ s = n by omega] at this⟩

/-- Every length the law allows is reached. -/
theorem erasure_witness {s : Nat} : ∀ (e : Nat) {n : Nat}, 1 ≤ n → n ≤ (e + 2) * 2 ^ s →
    ∃ σ e', e' ≤ e ∧ Run (path n) (s + 2) empty σ e' (single n)
  | 0, n, h, k => by
    obtain ⟨L, c⟩ := Cost.exists (s := s + 1) h (by rw [Nat.pow_succ]; omega)
    obtain ⟨σ, r, _⟩ := c.run_empty
    exact ⟨σ, 0, Nat.le_refl 0, r⟩
  | e + 1, n, h, k => by
    have K := Nat.two_pow_pos s
    by_cases q : n ≤ (e + 2) * 2 ^ s
    · obtain ⟨σ, e', h₁, r⟩ := erasure_witness e h q
      exact ⟨σ, e', by omega, r⟩
    · have k' : n ≤ (e + 2) * 2 ^ s + 2 ^ s := by rw [show e + 1 + 2 = (e + 2) + 1 by omega, Nat.add_mul] at k; omega
      have q' : 2 * 2 ^ s ≤ (e + 2) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 ^ s := ⟨n - 2 ^ s, by omega⟩
      obtain ⟨σ, e', h₁, r⟩ := erasure_witness (s := s) e (n := m) (by omega) (by omega)
      have r := r.lift (N := m + 2 ^ s) (by omega) fun _ _ => rfl
      have hc : count (m + 2 ^ s) (single m) = 1 := count_single (by omega) (by omega)
      obtain ⟨ρ, r', _⟩ := (Cost.bennett s).run (N := m + 2 ^ s) (S := s + 2) (b := m) (A := single m)
        (Nat.le_refl _) (.inr (single_same m)) (fun x h _ => single_far (by omega)) (by omega)
      have hp := count_place (single_far (n := m) (x := m + 2 ^ s) (by omega)) (n := m + 2 ^ s) (by omega) (Nat.le_refl _)
      obtain ⟨f, hf, r''⟩ := Run.discard (G := path (m + 2 ^ s)) (s := s + 2) (B := toggle (single m) (m + 2 ^ s)) (v := m)
        ⟨by omega, by show m ≤ m + 2 ^ s; omega⟩ (by rw [toggle_ne _ (by omega)]; exact single_same m)
        (by show count (m + 2 ^ s) _ ≤ _; omega)
      rw [show toggle (toggle (single m) (m + 2 ^ s)) m = single (m + 2 ^ s) by
        rw [toggle_comm, ← empty_toggle m, toggle_toggle, empty_toggle]] at r''
      exact ⟨_, e' + 0 + f, by omega, (r.trans r').trans r''⟩

/-- The least number of erasures: `ceil(n / 2 ^ (s - 2)) - 2`. -/
def minErasures (n s : Nat) : Nat := (n + 2 ^ (s - 2) - 1) / 2 ^ (s - 2) - 2

/-- **Exact space against erasure.** With `s ≥ 2` pebbles, node `n` can be computed with at most `e` erasures and
nothing left behind if and only if `ceil(n / 2 ^ (s - 2)) - 2 ≤ e`. -/
theorem erasures_exact {n s e : Nat} (hn : 1 ≤ n) (hs : 2 ≤ s) :
    (∃ σ e', e' ≤ e ∧ Run (path n) s empty σ e' (single n)) ↔ minErasures n s ≤ e := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have K := Nat.two_pow_pos t
  have form : minErasures n (t + 2) ≤ e ↔ n ≤ (e + 2) * 2 ^ t := by
    unfold minErasures
    rw [Nat.add_sub_cancel, Nat.sub_le_iff_le_add, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul K, Nat.succ_mul]
    omega
  rw [form]
  constructor
  · rintro ⟨σ, e', h, r⟩
    have := erasure_law hn r
    have q : (e' + 2) * 2 ^ t ≤ (e + 2) * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    rw [show t + 2 - 1 = t + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc] at this
    omega
  · exact fun h => erasure_witness e hn h

/-- **When dissipation can vanish.** A run without erasures exists exactly up to node `2 ^ (s - 1)`. -/
theorem reversible_iff {n s : Nat} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (∃ σ, Run (path n) s empty σ 0 (single n)) ↔ n ≤ 2 ^ (s - 1) := by
  constructor
  · rintro ⟨σ, r⟩; exact reversible_ceiling hn r
  · intro h
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    obtain ⟨L, c⟩ := Cost.exists hn h
    obtain ⟨σ, r, _⟩ := c.run_empty
    exact ⟨σ, r⟩

/-- From a pebble at `b`, `j` more pebbles reach `b + 2 ^ j - 1` if pebbles may stay behind. -/
theorem climb {N S : Nat} : ∀ (j : Nat) {b : Nat} {A : Config}, (b = 0 ∨ A b = true) → (∀ x, b < x → A x = false) →
    b + 2 ^ j - 1 ≤ N → count N A + j ≤ S → 1 ≤ j → ∃ σ B, Run (path N) S A σ 0 B ∧ B (b + 2 ^ j - 1) = true
  | 0, _, _, _, _, _, _, h => by omega
  | j + 1, b, A, hb, free, hN, cap, _ => by
    have K := Nat.two_pow_pos j
    rw [Nat.pow_succ] at hN ⊢
    obtain ⟨σ, r, _⟩ := (Cost.bennett j).run (N := N) (S := S) (b := b) (A := A) (by omega) hb
      (fun x h _ => free x h) cap
    have on : toggle A (b + 2 ^ j) (b + 2 ^ j) = true := by rw [toggle_same, free _ (by omega)]; rfl
    rcases Nat.eq_zero_or_pos j with z | z
    · subst z; exact ⟨σ, _, r, on⟩
    · have := count_place (free (b + 2 ^ j) (by omega)) (n := N) (by omega) (by omega)
      obtain ⟨ρ, B, r', hB⟩ := climb (N := N) (S := S) j (b := b + 2 ^ j) (A := toggle A (b + 2 ^ j)) (.inr on)
        (fun x h => by rw [toggle_ne _ (by omega)]; exact free x (by omega)) (by omega) (by omega) z
      exact ⟨_, B, r.trans r', by rwa [show b + 2 ^ j * 2 - 1 = b + 2 ^ j + 2 ^ j - 1 by omega]⟩

/-- **The reach bound is sharp.** With `e` erasures and `s + 2` pebbles, node `2 ^ (s + 2) - 1 + e * 2 ^ s` is reached. -/
theorem reach_sharp (s e : Nat) : ∃ σ e' C, e' ≤ e ∧ Run (path (4 * 2 ^ s - 1 + e * 2 ^ s)) (s + 2) empty σ e' C ∧
    C (4 * 2 ^ s - 1 + e * 2 ^ s) = true := by
  have K := Nat.two_pow_pos s
  have q : (e + 2) * 2 ^ s = e * 2 ^ s + 2 * 2 ^ s := Nat.add_mul _ _ _
  obtain ⟨σ, e', h, r⟩ := erasure_witness (s := s) e (n := (e + 2) * 2 ^ s) (by omega) (Nat.le_refl _)
  have r := r.lift (N := 4 * 2 ^ s - 1 + e * 2 ^ s) (by omega) fun _ _ => rfl
  obtain ⟨ρ, C, r', hC⟩ := climb (N := 4 * 2 ^ s - 1 + e * 2 ^ s) (S := s + 2) (s + 1) (b := (e + 2) * 2 ^ s)
    (A := single ((e + 2) * 2 ^ s)) (.inr (single_same _)) (fun x h => single_far (by omega))
    (by rw [Nat.pow_succ]; omega) (by rw [count_single (by omega) (by omega)]; omega) (by omega)
  rw [show (e + 2) * 2 ^ s + 2 ^ (s + 1) - 1 = 4 * 2 ^ s - 1 + e * 2 ^ s by rw [Nat.pow_succ]; omega] at hC
  exact ⟨_, e' + 0, C, by omega, r.trans r', hC⟩

/-- **Two pebbles are enough if erasing is allowed.** Each node is pebbled once and all but the last are cleared:
`n` placements, `n - 1` removals, `n - 2` of them erasures. -/
theorem irreversible_two (N : Nat) : ∀ {n : Nat}, 1 ≤ n → n ≤ N →
    ∃ σ, Run (path N) 2 empty σ (n - 2) (single n) ∧ σ.length = 2 * n - 1 ∧
      ∀ v, σ.count v = if 1 ≤ v ∧ v < n then 2 else if v = n then 1 else 0
  | 1, _, h => by
    refine ⟨[1], ?_, rfl, fun v => ?_⟩
    · have := Run.move (G := path N) (s := 2) 1 .start ⟨Nat.le_refl 1, h⟩ (ready_path.2 (.inl (Nat.le_refl 1)))
        (show count N (toggle empty 1) ≤ 2 by rw [empty_toggle, count_single (Nat.le_refl 1) h]; omega)
      rwa [empty_toggle] at this
    · by_cases q : v = 1
      · subst q; simp
      · rw [ite_eq_right (by omega), ite_eq_right q]; simp [Ne.symm q]
  | n + 2, _, h => by
    obtain ⟨σ, r, len, cnt⟩ := irreversible_two N (n := n + 1) (by omega) (by omega)
    have c₁ : count N (single (n + 1)) = 1 := count_single (by omega) (by omega)
    have c₂ := count_place (single_far (n := n + 1) (x := n + 2) (by omega)) (n := N) (by omega) h
    have r₁ := r.move (n + 2) ⟨by omega, h⟩ (ready_path.2 (.inr (single_same _))) (by show count N _ ≤ 2; omega)
    have on : toggle (single (n + 1)) (n + 2) (n + 1) = true := by rw [toggle_ne _ (by omega)]; exact single_same _
    have c₃ := count_remove on (n := N) (by omega) (by omega)
    have last : toggle (toggle (single (n + 1)) (n + 2)) (n + 1) = single (n + 2) := by
      rw [toggle_comm, ← empty_toggle (n + 1), toggle_toggle, empty_toggle]
    refine ⟨(n + 1) :: (n + 2) :: σ, ?_, by simp [len]; omega, fun v => ?_⟩
    · rcases Nat.eq_zero_or_pos n with z | z
      · subst z
        have := r₁.move (0 + 1) ⟨by omega, by show 0 + 1 ≤ N; omega⟩ (ready_path.2 (.inl (by omega))) (by show count N _ ≤ 2; omega)
        rwa [last] at this
      · have := r₁.erase (n + 1) ⟨by omega, by show n + 1 ≤ N; omega⟩ on (fun q => by
          rcases ready_path.1 q with q | q
          · omega
          · rw [toggle_ne _ (by omega), single_far (by omega)] at q; cases q) (by show count N _ ≤ 2; omega)
        rwa [last, show n + 1 - 2 + 1 = n + 2 - 2 by omega] at this
    · rw [List.count_cons, List.count_cons, cnt]
      by_cases a : v = n + 2
      · subst a; simp
      · by_cases b : v = n + 1
        · subst b; simp
        · by_cases c : 1 ≤ v ∧ v < n + 1
          · have : 1 ≤ v ∧ v < n + 2 := by omega
            simp [c, this, Ne.symm a, Ne.symm b]
          · have : ¬ (1 ≤ v ∧ v < n + 2) := by omega
            simp [a, b, this, Ne.symm a, Ne.symm b]; omega

/-- One pebble never gets past the first node, erasing or not. -/
theorem one_pebble {n e x : Nat} {σ : List Nat} {C : Config} (h : Run (path n) 1 empty σ e C) (hx : C x = true) : x ≤ 1 := by
  induction h generalizing x with
  | start => cases hx
  | @move σ e B v h a b c ih =>
    by_cases q : x = v
    · subst q
      rcases ready_path.1 b with k | k
      · exact k
      · refine Classical.byContradiction fun big => ?_
        have a2 : x ≤ n := a.2
        have := count_two (C := toggle B x) (a := x - 1) (b := x) (n := n) (by omega) (by omega) a2
          (by rw [toggle_ne _ (by omega)]; exact k) hx
        have : count n (toggle B x) ≤ 1 := c
        omega
    · rw [toggle_ne _ q] at hx; exact ih hx
  | erase v h _ _ _ _ ih =>
    by_cases q : x = v
    · subst q; rw [toggle_same] at hx; simp_all
    · rw [toggle_ne _ q] at hx; exact ih hx

/-! ## 5. General graphs -/

section Graphs
variable {G : Dag} {s e t : Nat} {A B : Config} {σ : List Nat}

/-- A node can only be touched after all its predecessors were. -/
theorem Run.predecessors (h : Run G s empty σ e B) {u w : Nat} (hw : w ∈ σ) (hu : u ∈ G.pred w) : u ∈ σ := by
  induction h with
  | start => cases hw
  | @move σ e B v h a b c ih =>
    refine List.mem_cons_of_mem _ ?_
    rcases List.mem_cons.1 hw with q | q
    · subst q; exact h.touched (by rw [b u hu]; simp [empty])
    · exact ih q
  | @erase σ e B v h a hv b c ih =>
    refine List.mem_cons_of_mem _ (ih ?_)
    rcases List.mem_cons.1 hw with q | q
    · subst q; exact h.touched (by rw [hv]; simp [empty])
    · exact q

/-- `u` feeds into `t`. -/
inductive Dag.Leads (G : Dag) : Nat → Nat → Prop
  | refl (t : Nat) : Dag.Leads G t t
  | step {u w t : Nat} : u ∈ G.pred w → Dag.Leads G w t → Dag.Leads G u t

theorem Run.parity (h : Run G s A σ e B) (w : Nat) : B w = (A w ^^ decide (σ.count w % 2 = 1)) := by
  induction h with
  | start => simp
  | @move σ e B v h a b c ih =>
    by_cases q : w = v
    · subst q; rw [toggle_same, ih, List.count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (σ.count w) with k | k <;> simp [k, Nat.add_mod]
    · rw [toggle_ne _ q, ih, List.count_cons_of_ne (Ne.symm q)]
  | @erase σ e B v h a _ b c ih =>
    by_cases q : w = v
    · subst q; rw [toggle_same, ih, List.count_cons_self]
      rcases Nat.mod_two_eq_zero_or_one (σ.count w) with k | k <;> simp [k, Nat.add_mod]
    · rw [toggle_ne _ q, ih, List.count_cons_of_ne (Ne.symm q)]

/-- Moves on the nodes `1..n`. -/
def touches (σ : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => touches σ n + σ.count (n + 1)

theorem touches_cons (v : Nat) (σ : List Nat) : ∀ n, touches (v :: σ) n = touches σ n + if 1 ≤ v ∧ v ≤ n then 1 else 0
  | 0 => by rw [ite_eq_right (by omega)]; rfl
  | n + 1 => by
    simp only [touches, touches_cons v σ n, List.count_cons]
    by_cases h : v = n + 1
    · subst h; have : ¬ n + 1 ≤ n := by omega
      simp [this]; omega
    · have : (1 ≤ v ∧ v ≤ n + 1) ↔ (1 ≤ v ∧ v ≤ n) := by omega
      simp [h, this]; omega

theorem touches_le (σ : List Nat) (n : Nat) : touches σ n ≤ σ.length := by
  induction σ with
  | nil => induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih => simpa [touches] using ih
  | cons v σ ih => rw [touches_cons, List.length_cons]; split <;> omega

/-- Every node that feeds into the output is pebbled and cleared again, with or without erasures. -/
theorem Run.twice (h : Run G s empty σ e (single t)) {u : Nat} (hu : G.Leads u t) (ne : u ≠ t) : 2 ≤ σ.count u := by
  have ht : t ∈ σ := h.touched (by simp [single, empty])
  have : u ∈ σ := by
    clear ne; induction hu with
    | refl => exact ht
    | step k _ ih => exact h.predecessors (ih h ht) k
  have pos := List.count_pos_iff.2 this
  have par := h.parity u
  simp [single, empty, ne] at par
  omega

/-- **Time floor on any graph.** If all `N` nodes feed into the output, every run needs `2 N - 1` moves. -/
theorem dag_time_floor {N : Nat} {pred : Nat → List Nat} (ht : 1 ≤ t ∧ t ≤ N)
    (all : ∀ u, 1 ≤ u → u ≤ N → (Dag.mk N pred).Leads u t) (h : Run ⟨N, pred⟩ s empty σ e (single t)) :
    2 * N - 1 ≤ σ.length := by
  have : ∀ n, n ≤ N → 2 * n - (if t ≤ n then 1 else 0) ≤ touches σ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have := ih (by omega)
      simp only [touches]
      by_cases q : n + 1 = t
      · have k : 0 < σ.count (n + 1) := List.count_pos_iff.2 (q ▸ h.touched (by simp [single, empty]))
        split at this <;> split <;> omega
      · have := h.twice (all (n + 1) (by omega) hn) q
        split at * <;> split <;> omega
  have := this N (Nat.le_refl N)
  rw [ite_eq_left ht.2] at this
  exact Nat.le_trans this (touches_le σ N)

/-- **One pebble per node removes all recomputation.** For a graph numbered along its edges, `N` pebbles compute
node `N` reversibly in `2 N - 1` moves. -/
theorem dag_full_space {N : Nat} {pred : Nat → List Nat} (hN : 1 ≤ N) (topo : ∀ v u, u ∈ pred v → 1 ≤ u ∧ u < v) :
    ∃ σ, Run ⟨N, pred⟩ N empty σ 0 (single N) ∧ σ.length = 2 * N - 1 := by
  let upto : Nat → Config := fun k v => decide (1 ≤ v ∧ v ≤ k)
  have cap : ∀ C : Config, count N C ≤ N := by
    intro C
    have : ∀ n, count n C ≤ n := by
      intro n; induction n with
      | zero => exact Nat.le_refl 0
      | succ n ih => simp only [count]; split <;> omega
    exact this N
  have up : ∀ k, k ≤ N → ∃ σ, Run ⟨N, pred⟩ N empty σ 0 (upto k) ∧ σ.length = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], by
        rw [show upto 0 = empty by funext v; simp [upto, empty]; omega]; exact .start, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, r, l⟩ := ih (by omega)
      refine ⟨(k + 1) :: σ, ?_, by simp [l]⟩
      have := r.move (k + 1) ⟨by omega, hk⟩ (fun u hu => by have := topo _ _ hu; simp [upto]; omega) (cap _)
      rwa [show toggle (upto k) (k + 1) = upto (k + 1) by
        funext v; by_cases h : v = k + 1
        · subst h; simp [toggle, upto]
        · simp only [toggle, h, upto, ite_false]; congr 1; simp; omega] at this
  have down : ∀ k, k < N → ∀ C : Config, (∀ v, C v = decide ((1 ≤ v ∧ v ≤ k) ∨ v = N)) →
      ∃ σ, Run ⟨N, pred⟩ N C σ 0 (single N) ∧ σ.length = k := by
    intro k
    induction k with
    | zero => intro _ C hC; exact ⟨[], by
        rw [show C = single N by funext v; rw [hC]; simp [single]; omega]; exact .start, rfl⟩
    | succ k ih =>
      intro hk C hC
      have one : Run ⟨N, pred⟩ N C [k + 1] 0 (toggle C (k + 1)) :=
        .move (k + 1) .start ⟨by omega, by show k + 1 ≤ N; omega⟩ (fun u hu => by have := topo _ _ hu; rw [hC]; simp; omega) (cap _)
      obtain ⟨σ, r, l⟩ := ih (by omega) (toggle C (k + 1)) fun v => by
        by_cases h : v = k + 1
        · subst h; rw [toggle_same, hC]; simp; omega
        · rw [toggle_ne _ h, hC]; congr 1; simp; omega
      exact ⟨_, one.trans r, by simp [l]⟩
  obtain ⟨σ, r, l⟩ := up N (Nat.le_refl N)
  obtain ⟨ρ, r', l'⟩ := down (N - 1) (by omega) (upto N) fun v => by simp only [upto]; congr 1; simp; omega
  exact ⟨_, r.trans r', by simp [l, l']; omega⟩

theorem path_leads {n t : Nat} : ∀ d, t - d ≥ 1 → d ≤ t → (path n).Leads (t - d) t
  | 0, _, _ => .refl t
  | d + 1, h, k => by
    refine .step (w := t - d) ?_ (path_leads d (by omega) (by omega))
    have : ¬ t - d ≤ 1 := by omega
    simp [path, this]; omega

/-- On a path no strategy, erasing or not, beats `2 n - 1` moves. -/
theorem path_time_floor {n s e : Nat} {σ : List Nat} (hn : 1 ≤ n) (h : Run (path n) s empty σ e (single n)) :
    2 * n - 1 ≤ σ.length :=
  dag_time_floor ⟨hn, Nat.le_refl n⟩ (fun u h₁ h₂ => by
    have := path_leads (n := n) (t := n) (n - u) (by omega) (by omega)
    rwa [show n - (n - u) = u by omega] at this) h
end Graphs

/-! ## 6. Complete binary trees

`tree h` has `h` levels, output `1`, and node `v` computed from `2 v` and `2 v + 1`. -/

def tree (h : Nat) : Dag := ⟨2 ^ h - 1, fun v => if 1 ≤ v ∧ 2 * v + 1 ≤ 2 ^ h - 1 then [2 * v, 2 * v + 1] else []⟩

theorem tree_acyclic (h : Nat) : (tree h).Acyclic :=
  ⟨fun v => 2 ^ h - v, fun v u k => by
    simp only [tree] at k; split at k
    · simp at k; show 2 ^ h - u < 2 ^ h - v; omega
    · cases k⟩

/-- Node `r` has `d` levels above it and heads a subtree of `j` levels. -/
def Heads (h d j r : Nat) : Prop := h = d + j ∧ 1 ≤ j ∧ 2 ^ d ≤ r ∧ r < 2 ^ (d + 1)

theorem Heads.isNode {h d j r : Nat} (k : Heads h d j r) : (tree h).IsNode r := by
  obtain ⟨rfl, j1, a, b⟩ := k
  have : 2 ^ (d + 1) ≤ 2 ^ (d + j) := Nat.pow_le_pow_right (by omega) (by omega)
  have := Nat.two_pow_pos d
  exact ⟨by omega, by show r ≤ 2 ^ (d + j) - 1; omega⟩

theorem Heads.children {h d j r : Nat} (k : Heads h d (j + 1) r) (hj : 1 ≤ j) :
    Heads h (d + 1) j (2 * r) ∧ Heads h (d + 1) j (2 * r + 1) := by
  obtain ⟨rfl, _, a, b⟩ := k
  have := Nat.pow_succ 2 (d + 1)
  have := Nat.pow_succ 2 d
  exact ⟨⟨by omega, hj, by omega, by omega⟩, ⟨by omega, hj, by omega, by omega⟩⟩

theorem Heads.ready {h d j r : Nat} (k : Heads h d (j + 1) r) (hj : 1 ≤ j) {C : Config} :
    (tree h).Ready C r ↔ C (2 * r) = true ∧ C (2 * r + 1) = true := by
  have := (k.children hj).2.isNode.2
  have : 1 ≤ r ∧ 2 * r + 1 ≤ 2 ^ h - 1 := ⟨k.isNode.1, this⟩
  simp [Dag.Ready, tree, this]

theorem Heads.ready_leaf {h d r : Nat} (k : Heads h d 1 r) {C : Config} : (tree h).Ready C r := by
  obtain ⟨rfl, _, a, b⟩ := k
  have := Nat.pow_succ 2 d
  have : ¬ (1 ≤ r ∧ 2 * r + 1 ≤ 2 ^ (d + 1) - 1) := by omega
  simp [Dag.Ready, tree, this]

/-- `v` lies in the subtree of `j` levels under `r`. -/
def Under (j r v : Nat) : Prop := ∃ i, i < j ∧ v / 2 ^ i = r

theorem Under.head {j r : Nat} : Under (j + 1) r r := ⟨0, by omega, by simp⟩
theorem Under.left {j r v : Nat} (h : Under j (2 * r) v) : Under (j + 1) r v := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i + 1, by omega, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, b]; omega⟩
theorem Under.right {j r v : Nat} (h : Under j (2 * r + 1) v) : Under (j + 1) r v := by
  obtain ⟨i, a, b⟩ := h
  exact ⟨i + 1, by omega, by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, b]; omega⟩

theorem Under.ne {j r v w : Nat} (h : Under j w v) (hr : 1 ≤ r) (hw : 2 * r ≤ w) : v ≠ r := by
  obtain ⟨i, _, b⟩ := h
  have := Nat.div_le_self v (2 ^ i); omega

theorem Under.sibling {j r v : Nat} (hr : 1 ≤ r) (h : Under j (2 * r) v) (k : Under j (2 * r + 1) v) : False := by
  obtain ⟨a, _, ha⟩ := h
  obtain ⟨b, _, hb⟩ := k
  have key : ∀ {x y p q : Nat}, x < y → v / 2 ^ x = p → v / 2 ^ y = q → 2 * q ≤ p := by
    intro x y p q hxy hp hq
    obtain ⟨c, rfl⟩ := Nat.le.dest hxy
    rw [show x.succ + c = x + (c + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hp, Nat.pow_succ,
      Nat.mul_comm (2 ^ c) 2, ← Nat.div_div_eq_div_mul] at hq
    have := Nat.div_le_self (p / 2) (2 ^ c); omega
  rcases Nat.lt_trichotomy a b with c | c | c
  · have := key c ha hb; omega
  · subst c; omega
  · have := key c hb ha; omega

theorem toggle_swap3 (A : Config) (x y z : Nat) :
    toggle (toggle (toggle (toggle (toggle A x) y) z) x) y = toggle A z := by
  rw [toggle_comm (toggle (toggle A x) y) z x, toggle_comm (toggle A x) y x, toggle_toggle, toggle_comm (toggle A y) z y,
    toggle_toggle]

/-- With erasing: `j + 1` free pebbles are enough for a subtree of `j` levels, and each node is touched twice. -/
theorem tree_irreversible_run {h S : Nat} : ∀ {j d r : Nat} {A : Config}, Heads h d j r → (∀ v, Under j r v → A v = false) →
    count (tree h).size A + (if j = 1 then 1 else j + 1) ≤ S →
    ∃ σ e, Run (tree h) S A σ e (toggle A r) ∧ σ.length + 3 = 2 ^ (j + 1)
  | 0, _, _, _, k, _, _ => absurd k.2.1 (by omega)
  | 1, d, r, A, k, free, cap => by
    have n := k.isNode
    have := count_place (free r .head) n.1 n.2
    exact ⟨[r], 0, .move r .start n k.ready_leaf (by simp at cap; omega), rfl⟩
  | j + 2, d, r, A, k, free, cap => by
    have hr := k.isNode
    have ⟨kl, kr⟩ := k.children (by omega)
    have hl := kl.isNode
    have hr' := kr.isNode
    have cap : count (tree h).size A + (j + 3) ≤ S := by simpa using cap
    have fl := free _ (.left .head)
    have fr := free _ (.right .head)
    have f := free _ .head
    have r1 := hr.1
    obtain ⟨σ₁, e₁, r₁, l₁⟩ := tree_irreversible_run (S := S) kl (fun v q => free v q.left)
      (by split <;> omega)
    have c₁ := count_place fl hl.1 hl.2
    obtain ⟨σ₂, e₂, r₂, l₂⟩ := tree_irreversible_run (S := S) (A := toggle A (2 * r)) kr
      (fun v q => by
        rw [toggle_ne _ (fun z => Under.sibling r1 (by rw [z]; exact .head) q)]; exact free v q.right)
      (by split <;> omega)
    have fr' : toggle A (2 * r) (2 * r + 1) = false := by rw [toggle_ne _ (by omega)]; exact fr
    have c₂ := count_place fr' hr'.1 hr'.2
    have f' : toggle (toggle A (2 * r)) (2 * r + 1) r = false := by
      rw [toggle_ne _ (by omega), toggle_ne _ (by omega)]; exact f
    have c₃ := count_place f' hr.1 hr.2
    have r₃ : Run (tree h) S _ [r] 0 (toggle (toggle (toggle A (2 * r)) (2 * r + 1)) r) :=
      .move r .start hr ((k.ready (by omega)).2
        ⟨by rw [toggle_ne _ (by omega), toggle_same, fl]; rfl, by rw [toggle_same, fr']; rfl⟩) (by omega)
    have on₁ : toggle (toggle (toggle A (2 * r)) (2 * r + 1)) r (2 * r) = true := by
      rw [toggle_ne _ (by omega), toggle_ne _ (by omega), toggle_same, fl]; rfl
    obtain ⟨e₄, _, r₄⟩ := Run.discard (s := S) hl on₁ (by omega)
    have c₄ := count_remove on₁ hl.1 hl.2
    have on₂ : toggle (toggle (toggle (toggle A (2 * r)) (2 * r + 1)) r) (2 * r) (2 * r + 1) = true := by
      rw [toggle_ne _ (by omega), toggle_ne _ (by omega), toggle_same, fr']; rfl
    obtain ⟨e₅, _, r₅⟩ := Run.discard (s := S) hr' on₂ (by omega)
    rw [toggle_swap3] at r₅
    refine ⟨_, _, (((r₁.trans r₂).trans r₃).trans r₄).trans r₅, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    have : 2 ^ (j + 2 + 1) = 2 ^ (j + 1 + 1) * 2 := Nat.pow_succ _ _
    omega

/-- Without erasing: `2 j - 1` free pebbles and `(4 ^ j - 1) / 3` moves are enough. -/
theorem tree_reversible_run {h S : Nat} : ∀ {j d r : Nat} {A : Config}, Heads h d j r → (∀ v, Under j r v → A v = false) →
    count (tree h).size A + (2 * j - 1) ≤ S →
    ∃ σ, Run (tree h) S A σ 0 (toggle A r) ∧ 3 * σ.length + 1 = 4 ^ j
  | 0, _, _, _, k, _, _ => absurd k.2.1 (by omega)
  | 1, d, r, A, k, free, cap => by
    have n := k.isNode
    have := count_place (free r .head) n.1 n.2
    exact ⟨[r], .move r .start n k.ready_leaf (by omega), rfl⟩
  | j + 2, d, r, A, k, free, cap => by
    have hr := k.isNode
    have ⟨kl, kr⟩ := k.children (by omega)
    have hl := kl.isNode
    have hr' := kr.isNode
    have fl := free _ (.left .head)
    have fr := free _ (.right .head)
    have f := free _ .head
    have r1 := hr.1
    have ac := tree_acyclic h
    have skip : ∀ {v w}, Under (j + 1) w v → 2 * r ≤ w → v ≠ r := fun q z => q.ne r1 z
    obtain ⟨σ₁, r₁, l₁⟩ := tree_reversible_run (S := S) kl (fun v q => free v q.left) (by omega)
    have c₁ := count_place fl hl.1 hl.2
    have far : ∀ v, Under (j + 1) (2 * r + 1) v → v ≠ 2 * r := fun v q z => Under.sibling r1 (by rw [z]; exact .head) q
    obtain ⟨σ₂, r₂, l₂⟩ := tree_reversible_run (S := S) (A := toggle A (2 * r)) kr
      (fun v q => by rw [toggle_ne _ (far v q)]; exact free v q.right) (by omega)
    have fr' : toggle A (2 * r) (2 * r + 1) = false := by rw [toggle_ne _ (by omega)]; exact fr
    have c₂ := count_place fr' hr'.1 hr'.2
    have f' : toggle (toggle A (2 * r)) (2 * r + 1) r = false := by
      rw [toggle_ne _ (by omega), toggle_ne _ (by omega)]; exact f
    have c₃ := count_place f' hr.1 hr.2
    have r₃ : Run (tree h) S _ [r] 0 (toggle (toggle (toggle A (2 * r)) (2 * r + 1)) r) :=
      .move r .start hr ((k.ready (by omega)).2
        ⟨by rw [toggle_ne _ (by omega), toggle_same, fl]; rfl, by rw [toggle_same, fr']; rfl⟩) (by omega)
    -- clear the right half while the left child and `r` stay
    have cr := count_place f hr.1 hr.2
    have cl : count (tree h).size (toggle (toggle A r) (2 * r)) = count (tree h).size (toggle A r) + 1 :=
      count_place (by rw [toggle_ne _ (by omega)]; exact fl) hl.1 hl.2
    obtain ⟨σ₄, r₄, l₄⟩ := tree_reversible_run (S := S) (A := toggle (toggle A r) (2 * r)) kr
      (fun v q => by rw [toggle_ne _ (far v q), toggle_ne _ (skip q (by omega))]; exact free v q.right) (by omega)
    have r₄ := r₄.reverse ac rfl (by omega)
    -- then the left half
    obtain ⟨σ₅, r₅, l₅⟩ := tree_reversible_run (S := S) (A := toggle A r) kl
      (fun v q => by rw [toggle_ne _ (skip q (by omega))]; exact free v q.left) (by omega)
    have r₅ := r₅.reverse ac rfl (by omega)
    rw [show toggle (toggle (toggle A (2 * r)) (2 * r + 1)) r = toggle (toggle (toggle A r) (2 * r)) (2 * r + 1) by
      rw [toggle_comm (toggle A (2 * r)) (2 * r + 1) r, toggle_comm A (2 * r) r]] at r₃
    refine ⟨_, (((r₁.trans r₂).trans r₃).trans r₄).trans r₅, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse]
    have : 4 ^ (j + 2) = 4 ^ (j + 1) * 4 := Nat.pow_succ _ _
    omega

theorem heads_root {h : Nat} (k : 1 ≤ h) : Heads h 0 h 1 := ⟨by omega, k, by simp, by simp⟩

/-- **Trees with erasing, upper bound:** `h + 1` pebbles, each node touched as rarely as possible. -/
theorem tree_irreversible {h : Nat} (k : 2 ≤ h) :
    ∃ σ e, Run (tree h) (h + 1) empty σ e (single 1) ∧ σ.length = 2 * (tree h).size - 1 := by
  obtain ⟨σ, e, r, l⟩ := tree_irreversible_run (S := h + 1) (heads_root (by omega : 1 ≤ h)) (A := empty) (fun _ _ => rfl)
    (by rw [count_empty]; split <;> omega)
  rw [empty_toggle] at r
  have := Nat.pow_succ 2 h
  exact ⟨σ, e, r, by show _ = 2 * (2 ^ h - 1) - 1; omega⟩

/-- **Trees without erasing, upper bound:** `2 h - 1` pebbles and `(4 ^ h - 1) / 3` moves. -/
theorem tree_reversible {h : Nat} (k : 1 ≤ h) :
    ∃ σ, Run (tree h) (2 * h - 1) empty σ 0 (single 1) ∧ 3 * σ.length + 1 = 4 ^ h := by
  obtain ⟨σ, r, l⟩ := tree_reversible_run (S := 2 * h - 1) (heads_root k) (A := empty) (fun _ _ => rfl)
    (by rw [count_empty]; omega)
  rw [empty_toggle] at r
  exact ⟨σ, r, l⟩

/-- Pebbles in the subtree of `j` levels under `r`. -/
def weight : Nat → Nat → Config → Nat
  | 0, _, _ => 0
  | j + 1, r, C => (if C r = true then 1 else 0) + weight j (2 * r) C + weight j (2 * r + 1) C

/-- Every way down from `r` meets a pebble. -/
def blocked : Nat → Nat → Config → Bool
  | 0, _, _ => false
  | j + 1, r, C => C r || (blocked j (2 * r) C && blocked j (2 * r + 1) C)

/-- Pebbles on the `n` nodes from `a` on. -/
def segment (C : Config) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => segment C a n + if C (a + n) = true then 1 else 0

theorem segment_add (C : Config) (a m : Nat) : ∀ n, segment C a (m + n) = segment C a m + segment C (a + m) n
  | 0 => rfl
  | n + 1 => by
    show segment C a (m + n) + (if C (a + (m + n)) = true then 1 else 0) =
      _ + (segment C (a + m) n + if C (a + m + n) = true then 1 else 0)
    rw [segment_add C a m n, ← Nat.add_assoc a m n]; omega

theorem count_segment (C : Config) (m : Nat) : ∀ k, count (m + k) C = count m C + segment C (m + 1) k
  | 0 => rfl
  | k + 1 => by
    show count (m + k) C + (if C (m + k + 1) = true then 1 else 0) =
      _ + (segment C (m + 1) k + if C (m + 1 + k) = true then 1 else 0)
    rw [count_segment C m k, show m + 1 + k = m + k + 1 by omega]; omega

def rows (C : Config) (r : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => rows C r j + segment C (r * 2 ^ j) (2 ^ j)

theorem rows_step (C : Config) (r : Nat) : ∀ j, rows C r (j + 1) =
    (if C r = true then 1 else 0) + rows C (2 * r) j + rows C (2 * r + 1) j
  | 0 => by simp [rows, segment]
  | j + 1 => by
    have e : segment C (r * 2 ^ (j + 1)) (2 ^ (j + 1)) = segment C (2 * r * 2 ^ j) (2 ^ j) + segment C ((2 * r + 1) * 2 ^ j) (2 ^ j) := by
      rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ]; omega, segment_add,
        show r * (2 ^ j + 2 ^ j) = 2 * r * 2 ^ j by rw [← Nat.two_mul, ← Nat.mul_assoc, Nat.mul_comm r 2],
        show 2 * r * 2 ^ j + 2 ^ j = (2 * r + 1) * 2 ^ j by rw [Nat.add_mul, Nat.one_mul]]
    show rows C r (j + 1) + segment C (r * 2 ^ (j + 1)) (2 ^ (j + 1)) = _ + (rows C (2 * r) j + _) + (rows C (2 * r + 1) j + _)
    rw [rows_step C r j, e]; omega

theorem weight_rows (C : Config) : ∀ j r, weight j r C = rows C r j
  | 0, _ => rfl
  | j + 1, r => by rw [rows_step]; simp only [weight, weight_rows C j]

theorem weight_root (C : Config) : ∀ h, weight h 1 C = count (2 ^ h - 1) C := by
  intro h
  rw [weight_rows]
  induction h with
  | zero => rfl
  | succ h ih =>
    have := Nat.two_pow_pos h
    show rows C 1 h + _ = _
    rw [ih, show 2 ^ (h + 1) - 1 = (2 ^ h - 1) + 2 ^ h by rw [Nat.pow_succ]; omega, count_segment, Nat.one_mul,
      show 2 ^ h - 1 + 1 = 2 ^ h by omega]

theorem weight_pos {C : Config} : ∀ {j r : Nat}, blocked j r C = true → 1 ≤ weight j r C
  | 0, _, h => by cases h
  | j + 1, r, h => by
    simp only [blocked, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [weight]
    rcases h with h | h
    · simp [h]; omega
    · have := weight_pos h.1; omega

section Climb
variable {G : Dag} {s e : Nat} {A B : Config} {σ : List Nat}

/-- Cut a run at the last moment a test fails; afterwards it always holds. -/
theorem Run.last_failure (P : Config → Bool) (h : Run G s A σ e B) (hA : P A = false) :
    ∃ σ₁ σ₂ e₁ e₂ D, σ = σ₂ ++ σ₁ ∧ Run G s A σ₁ e₁ D ∧ Run G s D σ₂ e₂ B ∧ P D = false ∧
      ∀ ρ₁ ρ₂ f X, σ₂ = ρ₂ ++ ρ₁ → ρ₁ ≠ [] → Run G s D ρ₁ f X → P X = true := by
  have step : ∀ {σ : List Nat} {e e' v : Nat} {B : Config}, Run G s A (v :: σ) e' (toggle B v) →
      (∀ {D : Config} {τ : List Nat} {g : Nat}, Run G s D τ g B → ∃ g', Run G s D (v :: τ) g' (toggle B v)) →
      (∃ σ₁ σ₂ e₁ e₂ D, σ = σ₂ ++ σ₁ ∧ Run G s A σ₁ e₁ D ∧ Run G s D σ₂ e₂ B ∧ P D = false ∧
        ∀ ρ₁ ρ₂ f X, σ₂ = ρ₂ ++ ρ₁ → ρ₁ ≠ [] → Run G s D ρ₁ f X → P X = true) →
      ∃ σ₁ σ₂ e₁ e₂ D, v :: σ = σ₂ ++ σ₁ ∧ Run G s A σ₁ e₁ D ∧ Run G s D σ₂ e₂ (toggle B v) ∧ P D = false ∧
        ∀ ρ₁ ρ₂ f X, σ₂ = ρ₂ ++ ρ₁ → ρ₁ ≠ [] → Run G s D ρ₁ f X → P X = true := by
    intro σ e e' v B whole ext ⟨σ₁, σ₂, e₁, e₂, D, q, r₁, r₂, hD, all⟩
    cases hP : P (toggle B v) with
    | false =>
      refine ⟨v :: σ, [], e', 0, _, rfl, whole, .start, hP, fun ρ₁ ρ₂ f X q ne => ?_⟩
      have := congrArg List.length q
      cases ρ₁ with
      | nil => exact absurd rfl ne
      | cons => simp at this
    | true =>
      obtain ⟨g', r₂'⟩ := ext r₂
      refine ⟨σ₁, v :: σ₂, e₁, g', D, by rw [q]; rfl, r₁, r₂', hD, fun ρ₁ ρ₂ f X q ne r => ?_⟩
      cases ρ₂ with
      | nil => 
        obtain rfl : v :: σ₂ = ρ₁ := q
        rw [r₂'.end_unique r]; exact hP
      | cons w ρ₂ =>
        rw [List.cons_append, List.cons.injEq] at q; obtain ⟨rfl, q⟩ := q
        exact all ρ₁ ρ₂ f X q ne r
  induction h with
  | start => 
    refine ⟨[], [], 0, 0, A, rfl, .start, .start, hA, fun ρ₁ ρ₂ f X q ne => ?_⟩
    exact absurd (List.append_eq_nil_iff.1 q.symm).2 ne
  | @move σ e B v h a b c ih => exact step (e := e) (.move v h a b c) (fun r => ⟨_, .move v r a b c⟩) ih
  | @erase σ e B v h a b c d ih => exact step (e := e) (.erase v h a b c d) (fun r => ⟨_, .erase v r a b c d⟩) ih

/-- The first time a node receives a pebble, all its predecessors carry one. -/
theorem Run.first_place (h : Run G s A σ e B) {r : Nat} (hA : A r = false) (hB : B r = true) :
    ∃ τ₁ τ₂ e₁ D, σ = τ₂ ++ r :: τ₁ ∧ Run G s A τ₁ e₁ D ∧ Run G s A (r :: τ₁) e₁ (toggle D r) ∧ D r = false ∧ G.Ready D r ∧
      ∀ ρ₁ ρ₂ f X, τ₁ = ρ₂ ++ ρ₁ → Run G s A ρ₁ f X → X r = false := by
  have main : (∀ ρ₁ ρ₂ f X, σ = ρ₂ ++ ρ₁ → Run G s A ρ₁ f X → X r = false) ∨
      ∃ τ₁ τ₂ e₁ D, σ = τ₂ ++ r :: τ₁ ∧ Run G s A τ₁ e₁ D ∧ Run G s A (r :: τ₁) e₁ (toggle D r) ∧ D r = false ∧ G.Ready D r ∧
      ∀ ρ₁ ρ₂ f X, τ₁ = ρ₂ ++ ρ₁ → Run G s A ρ₁ f X → X r = false := by
    clear hB
    induction h with
    | start =>
      refine .inl fun ρ₁ ρ₂ f X q k => ?_
      obtain rfl := (List.append_eq_nil_iff.1 q.symm).2
      cases k; exact hA
    | @move σ e B v h a b c ih =>
      rcases ih with ih | ⟨τ₁, τ₂, e₁, D, q, rest⟩
      · by_cases hv : r = v
        · subst hv
          exact .inr ⟨σ, [], e, B, rfl, h, .move r h a b c, ih σ [] e B rfl h, b, ih⟩
        · refine .inl fun ρ₁ ρ₂ f X q k => ?_
          cases ρ₂ with
          | nil =>
            obtain rfl : v :: σ = ρ₁ := q
            rw [(Run.move v h a b c).end_unique k, toggle_ne _ hv]; exact ih σ [] e B rfl h
          | cons w ρ₂ => rw [List.cons_append, List.cons.injEq] at q; obtain ⟨rfl, q⟩ := q; exact ih ρ₁ ρ₂ f X q k
      · exact .inr ⟨τ₁, v :: τ₂, e₁, D, by rw [q]; rfl, rest⟩
    | @erase σ e B v h a hv' b c ih =>
      rcases ih with ih | ⟨τ₁, τ₂, e₁, D, q, rest⟩
      · by_cases hv : r = v
        · subst hv; rw [ih σ [] e B rfl h] at hv'; cases hv'
        · refine .inl fun ρ₁ ρ₂ f X q k => ?_
          cases ρ₂ with
          | nil =>
            obtain rfl : v :: σ = ρ₁ := q
            rw [(Run.erase v h a hv' b c).end_unique k, toggle_ne _ hv]; exact ih σ [] e B rfl h
          | cons w ρ₂ => rw [List.cons_append, List.cons.injEq] at q; obtain ⟨rfl, q⟩ := q; exact ih ρ₁ ρ₂ f X q k
      · exact .inr ⟨τ₁, v :: τ₂, e₁, D, by rw [q]; rfl, rest⟩
  rcases main with m | m
  · rw [m σ [] e B rfl h] at hB; cases hB
  · exact m
end Climb

/-- While a subtree of `j` levels goes from open to pebbled at its head, at some moment it holds `j + 1` pebbles. -/
theorem tree_climb {h s : Nat} : ∀ {j d r e : Nat} {A B : Config} {σ : List Nat}, 2 ≤ j → Heads h d j r →
    Run (tree h) s A σ e B → blocked j r A = false → B r = true →
    ∃ σ₁ σ₂ e₁ D, σ = σ₂ ++ σ₁ ∧ Run (tree h) s A σ₁ e₁ D ∧ blocked j r D = true ∧ j + 1 ≤ weight j r D
  | 0, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (by omega)
  | 1, _, _, _, _, _, _, hj, _, _, _, _ => absurd hj (by omega)
  | j + 2, d, r, e, A, B, σ, _, k, run, hA, hB => by
    obtain ⟨σ₁, σ₂, e₁, e₂, A', q, r₁, r₂, hA', later⟩ := run.last_failure (blocked (j + 2) r) hA
    have low : A' r = false := by
      cases z : A' r with
      | false => rfl
      | true => simp [blocked, z] at hA'
    obtain ⟨τ₁, τ₂, g, D₀, q', s₁, s₂, hD, rd, before⟩ := r₂.first_place low hB
    have ⟨cl, cr⟩ := (k.ready (by omega)).1 rd
    have ⟨kl, kr⟩ := k.children (by omega)
    match j, k, hA', later, kl, kr with
    | 0, _, _, _, _, _ =>
      refine ⟨(r :: τ₁) ++ σ₁, τ₂, _, _, by rw [q, q']; simp, r₁.trans s₂, ?_, ?_⟩
      · simp [blocked, toggle_same, hD]
      · have := k.isNode.1
        simp only [weight]
        rw [toggle_same, hD, toggle_ne _ (by omega), toggle_ne _ (by omega), cl, cr]; simp
    | i + 1, k, hA', later, kl, kr =>
      have pick : ∀ c c', (c = 2 * r ∧ c' = 2 * r + 1 ∨ c = 2 * r + 1 ∧ c' = 2 * r) → Heads h (d + 1) (i + 2) c →
          D₀ c = true → blocked (i + 2) c A' = false →
          ∃ σ₁ σ₂ e₁ D, σ = σ₂ ++ σ₁ ∧ Run (tree h) s A σ₁ e₁ D ∧ blocked (i + 1 + 2) r D = true ∧
            i + 1 + 2 + 1 ≤ weight (i + 1 + 2) r D := by
        intro c c' cc hc hcD hcA
        obtain ⟨ρ₁, ρ₂, f, X, p, x, hb, hw⟩ := tree_climb (by omega) hc s₁ hcA hcD
        have ne : ρ₁ ≠ [] := by
          intro z; subst z; cases x; rw [hcA] at hb; cases hb
        have bX := later ρ₁ (τ₂ ++ r :: ρ₂) f X (by rw [q', p]; simp) ne x
        have rX := before ρ₁ ρ₂ f X p x
        have both : blocked (i + 2) (2 * r) X = true ∧ blocked (i + 2) (2 * r + 1) X = true := by
          rw [show i + 1 + 2 = (i + 2) + 1 by omega] at bX
          simpa only [blocked, rX, Bool.false_or, Bool.and_eq_true] using bX
        refine ⟨ρ₁ ++ σ₁, τ₂ ++ r :: ρ₂, _, X, by rw [q, q', p]; simp, r₁.trans x, bX, ?_⟩
        have w₁ := weight_pos both.1
        have w₂ := weight_pos both.2
        show _ ≤ _ + weight (i + 2) (2 * r) X + weight (i + 2) (2 * r + 1) X
        rcases cc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have opens : blocked (i + 2) (2 * r) A' = false ∨ blocked (i + 2) (2 * r + 1) A' = false := by
        have : (blocked (i + 2) (2 * r) A' && blocked (i + 2) (2 * r + 1) A') = false := by
          rw [show i + 1 + 2 = (i + 2) + 1 by omega] at hA'
          simpa only [blocked, low, Bool.false_or] using hA'
        cases z : blocked (i + 2) (2 * r) A' with
        | false => exact .inl rfl
        | true => rw [z] at this; exact .inr (by simpa using this)
      rcases opens with o | o
      · exact pick _ _ (.inl ⟨rfl, rfl⟩) kl cl o
      · exact pick _ _ (.inr ⟨rfl, rfl⟩) kr cr o

theorem blocked_empty : ∀ j r, blocked j r empty = false
  | 0, _ => rfl
  | j + 1, r => by simp [blocked, blocked_empty j, empty]

/-- **Trees, lower bound.** With or without erasing, a complete binary tree of `h ≥ 2` levels needs `h + 1` pebbles. -/
theorem tree_floor {h s e : Nat} {σ : List Nat} {C : Config} (k : 2 ≤ h) (r : Run (tree h) s empty σ e C)
    (hC : C 1 = true) : h + 1 ≤ s := by
  obtain ⟨σ₁, _, e₁, D, _, r', _, w⟩ := tree_climb k (heads_root (by omega)) r (blocked_empty h 1) hC
  have := r'.capacity (by rw [count_empty]; omega)
  rw [weight_root] at w
  exact Nat.le_trans w this

/-! ## 7. Sums and the margin certificate

From here on `K` is any linearly ordered field. The rational numbers are the case used by the checker. -/

section Thermo
attribute [local instance] Semiring.natCast
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem mul_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

theorem sq_nonneg (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact mul_nonneg h h
  · have := mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
    grind

theorem le_of_mul_le {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  rcases Std.le_total (a := a) (b := b) with k | k
  · exact k
  · by_cases q : a = b
    · grind
    · have := mul_pos (a := c) (b := a - b) hc (by grind)
      grind

theorem lt_of_mul_lt {a b c : K} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  rcases Std.le_total (a := b) (b := a) with k | k
  · have := mul_nonneg (a := c) (b := a - b) (by grind) (by grind)
    grind
  · grind

theorem mul_le_mul_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have := mul_nonneg (a := c) (b := b - a) hc (by grind)
  grind

theorem inv_pos {a : K} (h : 0 < a) : 0 < 1 / a := by
  refine lt_of_mul_lt h ?_
  have : a * (1 / a) = 1 := by grind
  rw [this]; grind

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have := mul_pos ha (inv_pos hb); grind

theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have := mul_nonneg ha (b := 1 / b) (by have := inv_pos hb; grind); grind

/-- `f 0 + ... + f (n - 1)`. -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    show sum n f + f n = sum n g + g n
    rw [sum_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sum_add (f g : Nat → K) (n : Nat) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => show (0 : K) = 0 + 0; grind
  | succ n ih => show sum n _ + (f n + g n) = (sum n f + f n) + (sum n g + g n); rw [ih]; grind

theorem sum_mul (a : K) (f : Nat → K) (n : Nat) : sum n (fun i => a * f i) = a * sum n f := by
  induction n with
  | zero => show (0 : K) = a * 0; grind
  | succ n ih => show sum n _ + a * f n = a * (sum n f + f n); rw [ih]; grind

theorem sum_const (a : K) (n : Nat) : sum n (fun _ => a) = (n : K) * a := by
  induction n with
  | zero => show (0 : K) = ((0 : Nat) : K) * a; rw [Semiring.natCast_zero]; grind
  | succ n ih => show sum n _ + a = _; rw [ih, Semiring.natCast_succ]; grind

theorem sum_nonneg {f : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ f i) → 0 ≤ sum n f
  | 0, _ => Std.le_refl 0
  | n + 1, h => by
    have a := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    show 0 ≤ sum n f + f n
    grind

theorem sum_le {f g : Nat → K} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  have := sum_nonneg (f := fun i => g i + (-1) * f i) (n := n) fun i hi => by have := h i hi; grind
  rw [sum_add, sum_mul] at this; grind

theorem sum_eq_zero {f : Nat → K} : ∀ {n : Nat}, (∀ i, i < n → 0 ≤ f i) → sum n f = 0 → ∀ i, i < n → f i = 0
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, e, i, hi => by
    have a := sum_nonneg fun i hi => h i (Nat.lt_succ_of_lt hi)
    have b := h n (Nat.lt_succ_self n)
    have e' : sum n f + f n = 0 := e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with k | k
    · exact sum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi)) (by grind) i k
    · rw [k]; grind

theorem sum_pos {f : Nat → K} {n : Nat} (hn : 1 ≤ n) (h : ∀ i, i < n → 0 < f i) : 0 < sum n f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have a := sum_nonneg (f := f) (n := m) fun i hi => by have := h i (by omega); grind
  have b := h m (by omega)
  show 0 < sum m f + f m
  grind

theorem sum_telescope (v : Nat → K) (n : Nat) : sum n (fun i => v (i + 1) - v i) = v n - v 0 := by
  induction n with
  | zero => show (0 : K) = v 0 - v 0; grind
  | succ n ih => show sum n _ + (v (n + 1) - v n) = _; rw [ih]; grind

/-- **Margin certificate:** `scale * (cost - floor) = sum of price * slack`, with a positive scale and nothing
negative on the right. -/
structure Margin (cost floor scale : K) (n : Nat) (price slack : Nat → K) : Prop where
  scale_pos : 0 < scale
  price_nonneg : ∀ i, i < n → 0 ≤ price i
  slack_nonneg : ∀ i, i < n → 0 ≤ slack i
  identity : scale * (cost - floor) = sum n fun i => price i * slack i

section
variable {cost floor scale : K} {n : Nat} {price slack : Nat → K}

theorem Margin.bound (h : Margin cost floor scale n price slack) : floor ≤ cost := by
  have := sum_nonneg (f := fun i => price i * slack i) (n := n) fun i hi =>
    mul_nonneg (h.price_nonneg i hi) (h.slack_nonneg i hi)
  rw [← h.identity] at this
  have := le_of_mul_le (a := 0) (b := cost - floor) h.scale_pos (by grind)
  grind

theorem Margin.tight (h : Margin cost floor scale n price slack) :
    cost = floor ↔ ∀ i, i < n → price i * slack i = 0 := by
  have hs := h.scale_pos
  constructor
  · intro e
    refine sum_eq_zero (fun i hi => mul_nonneg (h.price_nonneg i hi) (h.slack_nonneg i hi)) ?_
    rw [← h.identity, e]; grind
  · intro z
    have := h.identity
    rw [sum_congr (g := fun _ => (0 : K)) z, sum_const] at this
    grind

/-- With positive prices and squares as slacks, the floor is met only where every square vanishes. -/
theorem Margin.tight_square {x : Nat → K} (h : Margin cost floor scale n price fun i => x i * x i)
    (hp : ∀ i, i < n → 0 < price i) : cost = floor ↔ ∀ i, i < n → x i = 0 := by
  rw [h.tight]
  constructor
  · intro z i hi; have := z i hi; have := hp i hi; grind
  · intro z i hi; rw [z i hi]; grind
end

theorem sum_append (f : Nat → K) (m : Nat) : ∀ n, sum (m + n) f = sum m f + sum n fun i => f (m + i)
  | 0 => by show sum m f = sum m f + 0; grind
  | n + 1 => by show sum (m + n) f + f (m + n) = _ + (sum n _ + f (m + n)); rw [sum_append f m n]; grind

/-- **Certificates add up.** The parts keep their slacks; each price is multiplied by the scale of the other part. -/
theorem Margin.add {cost cost' floor floor' scale scale' : K} {n m : Nat} {price slack price' slack' : Nat → K}
    (h : Margin cost floor scale n price slack) (k : Margin cost' floor' scale' m price' slack') :
    Margin (cost + cost') (floor + floor') (scale * scale') (n + m)
      (fun i => if i < n then scale' * price i else scale * price' (i - n))
      fun i => if i < n then slack i else slack' (i - n) := by
  have hs := h.scale_pos
  have ks := k.scale_pos
  refine ⟨mul_pos hs ks, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · split
    · exact mul_nonneg (by grind) (h.price_nonneg i (by omega))
    · exact mul_nonneg (by grind) (k.price_nonneg (i - n) (by omega))
  · split
    · exact h.slack_nonneg i (by omega)
    · exact k.slack_nonneg (i - n) (by omega)
  · rw [sum_append, sum_congr (g := fun i => scale' * (price i * slack i)) (n := n) fun i hi => by simp only [hi, ite_true]; grind,
      sum_congr (g := fun i => scale * (price' i * slack' i)) (n := m) fun i _ => by
        have a : ¬ n + i < n := by omega
        simp only [a, ite_false, Nat.add_sub_cancel_left]; grind,
      sum_mul, sum_mul, ← h.identity, ← k.identity]
    grind

/-! ## 8. Charging in steps -/

/-- Energy on a capacitor `C` at voltage `v`. -/
def stored (C v : K) : K := C * v * v / 2

/-- The source at voltage `v (i+1)` delivers the charge `C * (v (i+1) - v i)`. -/
def supplied (C : K) (v : Nat → K) (i : Nat) : K := v (i + 1) * (C * (v (i + 1) - v i))

/-- Heat over `N` steps. -/
def heat (C : K) (v : Nat → K) (N : Nat) : K := sum N fun i => C / 2 * ((v (i + 1) - v i) * (v (i + 1) - v i))

/-- **Where the heat comes from.** Supplied energy minus the gain in stored energy is the heat; nothing is assumed. -/
theorem energy_balance (C : K) (v : Nat → K) (N : Nat) :
    sum N (supplied C v) = (stored C (v N) - stored C (v 0)) + heat C v N := by
  have h : ∀ i, supplied C v i = (stored C (v (i + 1)) - stored C (v i)) + C / 2 * ((v (i + 1) - v i) * (v (i + 1) - v i)) := by
    intro i; unfold supplied stored; grind
  rw [sum_congr fun i _ => h i, sum_add, sum_telescope fun i => stored C (v i)]; rfl

/-- **Equal steps** dissipate `C V ^ 2 / (2 N)`. -/
theorem equal_steps {C V : K} {N : Nat} (hN : 1 ≤ N) : heat C (fun i => (i : K) * (V / (N : K))) N = C * V * V / (2 * (N : K)) := by
  have hn : 0 < (N : K) := OrderedRing.pos_natCast_of_pos N hN
  unfold heat
  rw [sum_congr (g := fun _ => C / 2 * ((V / (N : K)) * (V / (N : K)))) fun i _ => by dsimp only; rw [Semiring.natCast_succ]; grind, sum_const]
  grind

/-- **Certificate for every schedule**, monotone or not. -/
theorem charging_margin {C V : K} {v : Nat → K} {N : Nat} (hC : 0 < C) (hN : 1 ≤ N) (h0 : v 0 = 0) (hV : v N = V) :
    Margin (heat C v N) (C * V * V / (2 * (N : K))) 1 N (fun _ => C / 2)
      fun i => (v (i + 1) - v i - V / (N : K)) * (v (i + 1) - v i - V / (N : K)) := by
  have hn : 0 < (N : K) := OrderedRing.pos_natCast_of_pos N hN
  refine ⟨by grind, fun _ _ => by grind, fun _ _ => sq_nonneg _, ?_⟩
  have e : sum N (fun i => C / 2 * ((v (i + 1) - v i - V / (N : K)) * (v (i + 1) - v i - V / (N : K)))) =
      heat C v N + (-(C * V / (N : K))) * (v N - v 0) + (N : K) * (C / 2 * (V / (N : K)) * (V / (N : K))) := by
    rw [← sum_telescope, ← sum_mul, ← sum_const, heat, ← sum_add, ← sum_add]
    exact sum_congr fun i _ => by grind
  rw [e, h0, hV]; grind

/-- **Equal steps are optimal** among all `N`-step schedules from `0` to `V`. -/
theorem charging_floor {C V : K} {v : Nat → K} {N : Nat} (hC : 0 < C) (hN : 1 ≤ N) (h0 : v 0 = 0) (hV : v N = V) :
    C * V * V / (2 * (N : K)) ≤ heat C v N := (charging_margin hC hN h0 hV).bound

/-- **They are the only optimum.** -/
theorem charging_unique {C V : K} {v : Nat → K} {N : Nat} (hC : 0 < C) (hN : 1 ≤ N) (h0 : v 0 = 0) (hV : v N = V) :
    heat C v N = C * V * V / (2 * (N : K)) ↔ ∀ i, i ≤ N → v i = (i : K) * (V / (N : K)) := by
  rw [(charging_margin hC hN h0 hV).tight_square fun _ _ => by grind]
  constructor
  · intro h i
    induction i with
    | zero => intro _; rw [h0, Semiring.natCast_zero]; grind
    | succ i ih => intro hi; have := h i hi; have := ih (by omega); rw [Semiring.natCast_succ]; grind
  · intro h i hi
    rw [h i (by omega), h (i + 1) hi, Semiring.natCast_succ]; grind

/-- One abrupt step loses `C V ^ 2 / 2`; `N` equal steps lose one `N`-th of it. -/
theorem abrupt_ratio {C V : K} {N : Nat} (hN : 1 ≤ N) :
    (N : K) * heat C (fun i => (i : K) * (V / (N : K))) N = heat C (fun i => (i : K) * (V / ((1 : Nat) : K))) 1 := by
  have hn : 0 < (N : K) := OrderedRing.pos_natCast_of_pos N hN
  rw [equal_steps hN, equal_steps (Nat.le_refl 1), Semiring.natCast_one]; grind

/-- **Escape.** Enough steps bring the heat below any target. -/
theorem charging_escape {C V δ : K} {N : Nat} (hN : 1 ≤ N) (h : C * V * V ≤ 2 * (N : K) * δ) :
    heat C (fun i => (i : K) * (V / (N : K))) N ≤ δ := by
  have hn : 0 < (N : K) := OrderedRing.pos_natCast_of_pos N hN
  rw [equal_steps hN]
  refine le_of_mul_le (c := 2 * (N : K)) (by grind) ?_
  have : 2 * (N : K) * (C * V * V / (2 * (N : K))) = C * V * V := by grind
  rw [this]; exact h

/-! ## 9. Charging in finite time -/

/-- Heat, charge and time of a current that is `I i` during `d i`, through a resistance `R`. -/
def drag (R : K) (I d : Nat → K) (n : Nat) : K := sum n fun i => R * I i * I i * d i
def charge (I d : Nat → K) (n : Nat) : K := sum n fun i => I i * d i

/-- **Certificate:** heat times duration against `R Q ^ 2`, for every current profile. -/
theorem drag_margin {R : K} {I d : Nat → K} {n : Nat} (hR : 0 < R) (hn : 1 ≤ n) (hd : ∀ i, i < n → 0 < d i) :
    Margin (drag R I d n * sum n d) (R * charge I d n * charge I d n) (sum n d) n (fun i => R * d i)
      fun i => (sum n d * I i - charge I d n) * (sum n d * I i - charge I d n) := by
  refine ⟨sum_pos hn hd, fun i hi => ?_, fun _ _ => sq_nonneg _, ?_⟩
  · have := mul_pos hR (hd i hi); grind
  · generalize hT : sum n d = T
    generalize hQ : charge I d n = Q
    have e : sum n (fun i => R * d i * ((T * I i - Q) * (T * I i - Q))) =
        T * T * drag R I d n + (-(2 * R * T * Q)) * charge I d n + R * Q * Q * sum n d := by
      rw [drag, charge, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
      exact sum_congr fun i _ => by grind
    rw [e, hT, hQ]; grind

/-- **Action floor:** heat times duration is at least `R Q ^ 2`. -/
theorem drag_floor {R : K} {I d : Nat → K} {n : Nat} (hR : 0 < R) (hn : 1 ≤ n) (hd : ∀ i, i < n → 0 < d i) :
    R * charge I d n * charge I d n ≤ drag R I d n * sum n d := (drag_margin hR hn hd).bound

/-- **Only a constant current meets it.** -/
theorem drag_unique {R : K} {I d : Nat → K} {n : Nat} (hR : 0 < R) (hn : 1 ≤ n) (hd : ∀ i, i < n → 0 < d i) :
    drag R I d n * sum n d = R * charge I d n * charge I d n ↔ ∀ i, i < n → I i = charge I d n / sum n d := by
  have hT := sum_pos hn hd
  rw [(drag_margin hR hn hd).tight_square fun i hi => mul_pos hR (hd i hi)]
  constructor
  · intro h i hi; have := h i hi; grind
  · intro h i hi; have := h i hi; grind

/-- What the continuous bound needs from an integral over the switching interval: linearity and positivity. -/
structure Integral (X K : Type) [Field K] [LE K] where
  dom : (X → K) → Prop
  int : (X → K) → K
  add : ∀ f g, dom f → dom g → dom (fun x => f x + g x) ∧ int (fun x => f x + g x) = int f + int g
  smul : ∀ a f, dom f → dom (fun x => a * f x) ∧ int (fun x => a * f x) = a * int f
  nonneg : ∀ f, dom f → (∀ x, 0 ≤ f x) → 0 ≤ int f

/-- **Action floor for any integral**, so for arbitrary square-integrable currents and not only stepwise ones. -/
theorem drag_integral {X : Type} (J : Integral X K) {R : K} {I : X → K} (hR : 0 ≤ R) (h1 : J.dom fun _ => 1)
    (hI : J.dom I) (hI2 : J.dom fun x => I x * I x) (hT : 0 < J.int fun _ => 1) :
    R * J.int I * J.int I ≤ R * J.int (fun x => I x * I x) * J.int fun _ => 1 := by
  generalize hT' : J.int (fun _ => 1) = T at *
  generalize hQ : J.int I = Q
  have a := J.smul (T * T) _ hI2
  have b := J.smul (-(2 * T * Q)) _ hI
  have c := J.smul (Q * Q) _ h1
  have ab := J.add _ _ a.1 b.1
  have abc := J.add _ _ ab.1 c.1
  have pos := J.nonneg _ abc.1 fun x => by have := sq_nonneg (T * I x - Q); grind
  rw [abc.2, ab.2, a.2, b.2, c.2, hT', hQ] at pos
  have := le_of_mul_le (a := Q * Q) (b := J.int (fun x => I x * I x) * T) hT (by grind)
  have := mul_le_mul_left hR this
  grind

/-! ## 10. Many gates in a fixed time -/

/-- Heat of `n` gates that each move the charge `Q` through `R`, gate `i` lasting `t i`. -/
def gates (R Q : K) (t : Nat → K) (n : Nat) : K := sum n fun i => R * Q * Q / t i

theorem gates_margin {R Q : K} {t : Nat → K} {n : Nat} (hR : 0 < R) (hn : 1 ≤ n) (ht : ∀ i, i < n → 0 < t i) :
    Margin (gates R Q t n * sum n t) (R * Q * Q * (n : K) * (n : K)) (sum n t) n (fun i => R * Q * Q / t i)
      fun i => (sum n t - (n : K) * t i) * (sum n t - (n : K) * t i) := by
  have hp : 0 ≤ R * Q * Q := by have := mul_nonneg (a := R) (by grind) (sq_nonneg Q); grind
  refine ⟨sum_pos hn ht, fun i hi => div_nonneg hp (ht i hi), fun _ _ => sq_nonneg _, ?_⟩
  generalize hT : sum n t = T
  have e : sum n (fun i => R * Q * Q / t i * ((T - (n : K) * t i) * (T - (n : K) * t i))) =
      T * T * gates R Q t n + (n : K) * (-(2 * (n : K) * T * (R * Q * Q))) + R * Q * Q * (n : K) * (n : K) * sum n t := by
    rw [gates, ← sum_const, ← sum_mul, ← sum_mul, ← sum_add, ← sum_add]
    exact sum_congr fun i hi => by have := ht i hi; grind
  rw [e, hT]; grind

/-- **Latency wall:** `n` gates within total time `T` lose at least `R Q ^ 2 n ^ 2 / T`. -/
theorem gates_floor {R Q : K} {t : Nat → K} {n : Nat} (hR : 0 < R) (hn : 1 ≤ n) (ht : ∀ i, i < n → 0 < t i) :
    R * Q * Q * (n : K) * (n : K) ≤ gates R Q t n * sum n t := (gates_margin hR hn ht).bound

theorem gates_unique {R Q : K} {t : Nat → K} {n : Nat} (hR : 0 < R) (hQ : Q ≠ 0) (hn : 1 ≤ n) (ht : ∀ i, i < n → 0 < t i) :
    gates R Q t n * sum n t = R * Q * Q * (n : K) * (n : K) ↔ ∀ i, i < n → t i = sum n t / (n : K) := by
  have hm : 0 < (n : K) := OrderedRing.pos_natCast_of_pos n hn
  have hq : 0 < Q * Q := by have := sq_nonneg Q; have : Q * Q ≠ 0 := fun z => hQ (by grind); grind
  rw [(gates_margin hR hn ht).tight_square fun i hi => div_pos (by have := mul_pos hR hq; grind) (ht i hi)]
  constructor
  · intro h i hi; have := h i hi; grind
  · intro h i hi; have := h i hi; grind

theorem gates_uniform {R Q T : K} {n : Nat} (hn : 1 ≤ n) (hT : 0 < T) :
    gates R Q (fun _ => T / (n : K)) n = R * Q * Q * (n : K) * (n : K) / T ∧ sum n (fun _ => T / (n : K)) = T := by
  have hm : 0 < (n : K) := OrderedRing.pos_natCast_of_pos n hn
  constructor
  · rw [gates, sum_const]; grind
  · rw [sum_const]; grind

theorem cast_sq_le {L M : Nat} (h : L ≤ M) : (L : K) * (L : K) ≤ (M : K) * (M : K) := by
  rw [← Semiring.natCast_mul, ← Semiring.natCast_mul]
  exact OrderedRing.natCast_le_natCast_of_le _ _ (Nat.mul_le_mul h h)

/-- **Pebbles, time and drag together.** `L` is the least number of moves for node `n` with `s` pebbles. Every
reversible strategy loses at least `R Q ^ 2 L ^ 2 / T` within total time `T`, although it erases nothing. -/
theorem pareto_wall {R Q : K} {n s L : Nat} (hR : 0 < R) (hn : 1 ≤ n) (c : Cost n s L) (least : ∀ L', Cost n s L' → L ≤ L')
    {σ : List Nat} (r : Run (path n) s empty σ 0 (single n)) {t : Nat → K} (ht : ∀ i, i < σ.length → 0 < t i) :
    R * Q * Q * (L : K) * (L : K) ≤ gates R Q t σ.length * sum σ.length t := by
  have hL := (least_moves hn c least).2 σ r
  have a := gates_floor (Q := Q) hR (Nat.le_trans c.pos.2.2 hL) ht
  have p : 0 ≤ R * (Q * Q) := mul_nonneg (by grind) (sq_nonneg Q)
  have b := mul_le_mul_left p (cast_sq_le (K := K) hL)
  grind

/-- The wall is met at every total time. -/
theorem pareto_wall_met {R Q T : K} {n s L : Nat} (hT : 0 < T) (c : Cost n s L) :
    ∃ σ, Run (path n) s empty σ 0 (single n) ∧ gates R Q (fun _ => T / (σ.length : K)) σ.length =
      R * Q * Q * (L : K) * (L : K) / T ∧ sum σ.length (fun _ => T / (σ.length : K)) = T := by
  obtain ⟨σ, r, l⟩ := c.run_empty
  subst l
  exact ⟨σ, r, gates_uniform c.pos.2.2 hT⟩

/-- Total loss: drag of every move plus at least `ε` for every erasure. -/
def loss (R Q ε : K) (t : Nat → K) (σ : List Nat) (e : Nat) : K := gates R Q t σ.length + ε * (e : K)

theorem gates_nonneg {R Q : K} {t : Nat → K} {n : Nat} (hR : 0 < R) (ht : ∀ i, i < n → 0 < t i) : 0 ≤ gates R Q t n :=
  sum_nonneg fun i hi => div_nonneg (by have := mul_nonneg (a := R) (by grind) (sq_nonneg Q); grind) (ht i hi)

/-- **Erasure part of the wall.** With `s ≥ 2` pebbles, no speed removes the loss `ε * (ceil(n / 2 ^ (s-2)) - 2)`. -/
theorem erasure_wall {R Q ε : K} {n s e : Nat} (hR : 0 < R) (hε : 0 ≤ ε) (hn : 1 ≤ n) (hs : 2 ≤ s) {σ : List Nat}
    (r : Run (path n) s empty σ e (single n)) {t : Nat → K} (ht : ∀ i, i < σ.length → 0 < t i) :
    ε * (minErasures n s : K) ≤ loss R Q ε t σ e := by
  have h : minErasures n s ≤ e := (erasures_exact hn hs).1 ⟨σ, e, Nat.le_refl e, r⟩
  have a := mul_le_mul_left hε (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ h)
  have b := gates_nonneg (Q := Q) hR ht
  unfold loss; grind

/-- Any strategy can be run slowly enough for its drag to fall below a given target. -/
theorem slow_enough {R Q δ : K} (hR : 0 < R) (hδ : 0 < δ) {n : Nat} (hn : 1 ≤ n) :
    ∃ T, 0 < T ∧ gates R Q (fun _ => T / (n : K)) n ≤ δ := by
  have p : 0 ≤ R * (Q * Q) := mul_nonneg (by grind) (sq_nonneg Q)
  have q : 0 ≤ R * (Q * Q) * ((n : K) * (n : K)) := mul_nonneg p (sq_nonneg _)
  have hT : 0 < R * (Q * Q) * ((n : K) * (n : K)) / δ + 1 := by have := div_nonneg q hδ; grind
  refine ⟨_, hT, ?_⟩
  rw [(gates_uniform hn hT).1]
  refine le_of_mul_le hT ?_
  have h₁ : (R * (Q * Q) * ((n : K) * (n : K)) / δ + 1) * (R * Q * Q * (n : K) * (n : K) / (R * (Q * Q) * ((n : K) * (n : K)) / δ + 1)) =
      R * (Q * Q) * ((n : K) * (n : K)) := by grind
  have h₂ : (R * (Q * Q) * ((n : K) * (n : K)) / δ + 1) * δ = R * (Q * Q) * ((n : K) * (n : K)) + δ := by grind
  rw [h₁, h₂]; grind

/-- **The slow limit is exactly the erasure count.** -/
theorem slow_limit {R Q ε δ : K} {n s : Nat} (hR : 0 < R) (hε : 0 ≤ ε) (hδ : 0 < δ) (hn : 1 ≤ n) (hs : 2 ≤ s) :
    ∃ σ e t, Run (path n) s empty σ e (single n) ∧ (∀ i, i < σ.length → 0 < t i) ∧
      loss R Q ε t σ e ≤ ε * (minErasures n s : K) + δ := by
  obtain ⟨σ, e, he, r⟩ := (erasures_exact hn hs).2 (Nat.le_refl (minErasures n s))
  have hl := path_time_floor hn r
  obtain ⟨T, hT, h⟩ := slow_enough (Q := Q) hR hδ (n := σ.length) (by omega)
  have hm : 0 < (σ.length : K) := OrderedRing.pos_natCast_of_pos _ (by omega)
  refine ⟨σ, e, _, r, fun _ _ => div_pos hT hm, ?_⟩
  have a := mul_le_mul_left hε (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ he)
  unfold loss; grind

/-- **Dichotomy.** If each erasure costs `ε > 0`, the loss can be made arbitrarily small exactly when
`n ≤ 2 ^ (s - 1)`. Otherwise it never falls below `ε`. -/
theorem vanishing_iff {R Q ε : K} {n s : Nat} (hR : 0 < R) (hε : 0 < ε) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (∀ δ : K, 0 < δ → ∃ σ e t, Run (path n) s empty σ e (single n) ∧ (∀ i, i < σ.length → 0 < t i) ∧ loss R Q ε t σ e ≤ δ) ↔
      n ≤ 2 ^ (s - 1) := by
  constructor
  · intro h
    obtain ⟨σ, e, t, r, ht, hl⟩ := h (ε / 2) (div_pos hε (by grind))
    cases e with
    | zero => exact reversible_ceiling hn r
    | succ e =>
      have a := gates_nonneg (Q := Q) hR ht
      have b := mul_le_mul_left (c := ε) (by grind) (OrderedRing.natCast_le_natCast_of_le (R := K) 1 (e + 1) (by omega))
      rw [Semiring.natCast_one] at b
      unfold loss at hl; grind
  · intro h δ hδ
    obtain ⟨σ, r⟩ := (reversible_iff hn hs).2 h
    have hl := path_time_floor hn r
    obtain ⟨T, hT, h⟩ := slow_enough (Q := Q) hR hδ (n := σ.length) (by omega)
    have hm : 0 < (σ.length : K) := OrderedRing.pos_natCast_of_pos _ (by omega)
    refine ⟨σ, 0, _, r, fun _ _ => div_pos hT hm, ?_⟩
    unfold loss; rw [Semiring.natCast_zero]; grind

/-- **Crossover.** A strategy with more drag `q / T` but no erasure beats one with drag `p / T` and erasure cost `w`
exactly when the total time exceeds `(q - p) / w`. -/
theorem crossover {p q w T : K} (hT : 0 < T) (hw : 0 < w) : q / T < p / T + w ↔ (q - p) / w < T := by
  have e₁ : T * (q / T) = q := by grind
  have e₂ : T * (p / T + w) = p + T * w := by grind
  have e₃ : w * ((q - p) / w) = q - p := by grind
  constructor
  · intro h
    refine lt_of_mul_lt hw ?_
    have := mul_pos hT (b := p / T + w - q / T) (by grind)
    grind
  · intro h
    refine lt_of_mul_lt hT ?_
    have := mul_pos hw (b := T - (q - p) / w) (by grind)
    grind

/-! ## 11. Noise: two walls and one best speed -/

/-- Drag `A / t` plus a cost `B t` that grows with exposure. -/
def dual (A B t : K) : K := A / t + B * t

theorem dual_square {A B t : K} (ht : 0 < t) : dual A B t * dual A B t - 4 * A * B = (A / t - B * t) * (A / t - B * t) := by
  unfold dual; grind

/-- **Floor at every speed:** the square of the loss is at least `4 A B`. -/
theorem dual_floor {A B t : K} (ht : 0 < t) : 4 * A * B ≤ dual A B t * dual A B t := by
  have := dual_square (A := A) (B := B) ht
  have := sq_nonneg (A / t - B * t); grind

/-- **Certificate:** `t * (loss - 2 B t0) = B * (t - t0) ^ 2` when `A = B t0 ^ 2`. -/
theorem dual_margin {A B t t0 : K} (hB : 0 ≤ B) (ht : 0 < t) (h : A = B * t0 * t0) :
    Margin (dual A B t) (2 * B * t0) t 1 (fun _ => B) fun _ => (t - t0) * (t - t0) := by
  refine ⟨ht, fun _ _ => hB, fun _ _ => sq_nonneg _, ?_⟩
  show _ = 0 + _
  unfold dual; subst h; grind

/-- **One best speed.** -/
theorem dual_unique {A B t t0 : K} (hB : 0 < B) (ht : 0 < t) (h : A = B * t0 * t0) :
    2 * B * t0 ≤ dual A B t ∧ (dual A B t = 2 * B * t0 ↔ t = t0) := by
  have m := dual_margin (by grind) ht h
  refine ⟨m.bound, ?_⟩
  rw [m.tight_square fun _ _ => hB]
  constructor
  · intro z; have := z 0 (by omega); grind
  · intro z _ _; grind

/-- **At the best speed drag and reset cost are equal.** -/
theorem dual_balance {A B t : K} (ht : 0 < t) : A / t = B * t ↔ A = B * t * t := by
  constructor <;> intro h <;> grind

/-- The floor is sharp even where its square root is irrational: every `c` with `c ^ 2 > 4 A B` is beaten. -/
theorem dual_sharp {A B c : K} (hB : 0 < B) (hc : 0 < c) (h : 4 * A * B < c * c) : ∃ t, 0 < t ∧ dual A B t < c := by
  have hb2 : 0 < 2 * B := by grind
  refine ⟨c / (2 * B), div_pos hc hb2, ?_⟩
  refine lt_of_mul_lt (c := 2 * B * c) (mul_pos hb2 hc) ?_
  have : 2 * B * c * dual A B (c / (2 * B)) = 4 * A * B * B + B * c * c := by unfold dual; grind
  rw [this]
  have := mul_pos hB (b := c * c - 4 * A * B) (by grind)
  grind

/-- Nothing below the floor is reached at any speed. -/
theorem dual_below {A B c t : K} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) (h : c * c < 4 * A * B) (ht : 0 < t) : c < dual A B t := by
  have f := dual_floor (A := A) (B := B) ht
  have p : 0 ≤ dual A B t := by have := div_nonneg hA ht; have := mul_nonneg hB (b := t) (by grind); unfold dual; grind
  rcases Std.le_total (a := dual A B t) (b := c) with k | k
  · have a := mul_le_mul_left p k
    have b := mul_le_mul_left hc k
    grind
  · grind

/-- **Without noise the loss vanishes** in the slow limit. -/
theorem noise_free {A δ t : K} (ht : 0 < t) (h : A ≤ δ * t) : dual A 0 t ≤ δ := by
  refine le_of_mul_le ht ?_
  have : t * dual A 0 t = A := by unfold dual; grind
  rw [this]; grind

theorem noise_free_escape {A δ : K} (hA : 0 ≤ A) (hδ : 0 < δ) : ∃ t0, 0 < t0 ∧ ∀ t, t0 ≤ t → dual A 0 t ≤ δ := by
  have q := div_nonneg hA hδ
  refine ⟨A / δ + 1, by grind, fun t ht => noise_free (by grind) ?_⟩
  have := mul_le_mul_left (c := δ) (by grind) ht
  have : δ * (A / δ + 1) = A + δ := by grind
  grind

/-- If the linear law only holds up to `T` and the optimum lies beyond, the loss is smallest at `T`. -/
theorem dual_window {A B t T : K} (hB : 0 ≤ B) (ht : 0 < t) (hT : t ≤ T) (h : B * T * T ≤ A) : dual A B T ≤ dual A B t := by
  have hT0 : 0 < T := by grind
  refine le_of_mul_le (c := t * T) (mul_pos ht hT0) ?_
  have e : t * T * dual A B t - t * T * dual A B T = (T - t) * (A - B * t * T) := by unfold dual; grind
  have a := mul_nonneg (a := B * T) (b := T - t) (mul_nonneg hB (by grind)) (by grind)
  have := mul_nonneg (a := T - t) (b := A - B * t * T) (by grind) (by grind)
  grind

/-- `4 p (1 - p)`, a rational lower bound for the binary entropy in bits. -/
def entropyFloor (p : K) : K := 4 * p * (1 - p)

theorem entropyFloor_linear {p : K} (h0 : 0 ≤ p) (h1 : 2 * p ≤ 1) : 2 * p ≤ entropyFloor p := by
  have := mul_nonneg h0 (b := 1 - 2 * p) (by grind)
  unfold entropyFloor; grind

/-- **Reset cost grows with exposure.** `s` cells flip at rate `rate`, each reset bit costs `ε`. If the reset cost
covers the entropy floor of the flips, it is at least `2 ε s rate t` as long as `rate * t ≤ 1 / 2`. -/
theorem syndrome_floor {ε rate t cells cost : K} (hε : 0 ≤ ε) (hr : 0 ≤ rate) (hc : 0 ≤ cells) (ht : 0 ≤ t)
    (window : 2 * (rate * t) ≤ 1) (h : ε * cells * entropyFloor (rate * t) ≤ cost) : 2 * ε * cells * rate * t ≤ cost := by
  have := mul_le_mul_left (mul_nonneg hε hc) (entropyFloor_linear (mul_nonneg hr ht) window)
  grind

/-- **Floor without a window.** Flips that saturate give an entropy of at least `b t / (1 + b t)`. Then at every
speed the loss stays above every number that is below both `ε` and `A b`. -/
theorem saturating_floor {A b ε t φ : K} (hA : 0 < A) (hb : 0 < b) (ht : 0 < t) (h₁ : φ ≤ ε) (h₂ : φ ≤ A * b) :
    φ ≤ A / t + ε * (b * t / (1 + b * t)) := by
  have hbt := mul_pos hb ht
  have hD : 0 < 1 + b * t := by grind
  refine le_of_mul_le (c := t * (1 + b * t)) (mul_pos ht hD) ?_
  have e : t * (1 + b * t) * (A / t + ε * (b * t / (1 + b * t))) = A * (1 + b * t) + ε * b * t * t := by grind
  rw [e]
  have a := mul_nonneg (a := t) (b := A * b - φ) (by grind) (by grind)
  have c := mul_nonneg (a := b * t * t) (b := ε - φ) (by have := mul_pos hbt ht; grind) (by grind)
  grind

/-- The exact floor in the same model: `(loss + A b) ^ 2 ≥ 4 A ε b`. -/
theorem saturating_square {A b ε t : K} (hb : 0 < b) (ht : 0 < t) :
    4 * A * ε * b ≤ (A / t + ε * (b * t / (1 + b * t)) + A * b) * (A / t + ε * (b * t / (1 + b * t)) + A * b) := by
  have hD : 0 < 1 + b * t := by have := mul_pos hb ht; grind
  have := sq_nonneg (A * (1 + b * t) / t - ε * b * t / (1 + b * t))
  have e : A / t + ε * (b * t / (1 + b * t)) + A * b = A * (1 + b * t) / t + ε * b * t / (1 + b * t) := by grind
  have p : A * (1 + b * t) / t * (ε * b * t / (1 + b * t)) = A * ε * b := by grind
  rw [e]; grind

/-- Loss of a protected run: drag, exposure of all gates at rate `B`, and erasures. -/
def protectedLoss (R Q B ε : K) (t : Nat → K) (σ : List Nat) (e : Nat) : K :=
  (sum σ.length fun i => dual (R * Q * Q) B (t i)) + ε * (e : K)

/-- **Fault-tolerant wall.** With `R Q ^ 2 = B t0 ^ 2`, every reversible strategy for node `n` with `s` pebbles loses at
least `2 B t0` per move, so `2 B t0 L` in all, at any choice of speeds. -/
theorem fault_tolerant_wall {R Q B ε t0 : K} {n s L : Nat} (hB : 0 < B) (ht0 : 0 < t0) (hA : R * Q * Q = B * t0 * t0)
    (hn : 1 ≤ n) (c : Cost n s L) (least : ∀ L', Cost n s L' → L ≤ L') {σ : List Nat}
    (r : Run (path n) s empty σ 0 (single n)) {t : Nat → K} (ht : ∀ i, i < σ.length → 0 < t i) :
    2 * B * t0 * (L : K) ≤ protectedLoss R Q B ε t σ 0 := by
  have hL := (least_moves hn c least).2 σ r
  have a := sum_le (n := σ.length) (f := fun _ => 2 * B * t0) fun i hi => (dual_unique hB (ht i hi) hA).1
  rw [sum_const] at a
  have b := mul_le_mul_left (c := 2 * B * t0) (by have := mul_pos hB ht0; grind) (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ hL)
  unfold protectedLoss; rw [Semiring.natCast_zero]; grind

/-- The wall is met by the shortest strategy with every gate lasting `t0`. -/
theorem fault_tolerant_met {R Q B ε t0 : K} {n s L : Nat} (hB : 0 < B) (ht0 : 0 < t0) (hA : R * Q * Q = B * t0 * t0)
    (c : Cost n s L) : ∃ σ, Run (path n) s empty σ 0 (single n) ∧ protectedLoss R Q B ε (fun _ => t0) σ 0 = 2 * B * t0 * (L : K) := by
  obtain ⟨σ, r, l⟩ := c.run_empty
  refine ⟨σ, r, ?_⟩
  unfold protectedLoss
  rw [sum_congr (g := fun _ => 2 * B * t0) fun i _ => ((dual_unique hB ht0 hA).2).2 rfl, sum_const, l, Semiring.natCast_zero]
  grind

/-- **Noise closes the escape.** With `A, B > 0` every run, erasing or not, loses more than `c` per move for each
`c` with `c ^ 2 < 4 A B`. -/
theorem noisy_no_escape {R Q B ε c : K} {n s e : Nat} (hA : 0 ≤ R * Q * Q) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (h : c * c < 4 * (R * Q * Q) * B) (hn : 1 ≤ n) {σ : List Nat} (r : Run (path n) s empty σ e (single n)) {t : Nat → K}
    (ht : ∀ i, i < σ.length → 0 < t i) : c * ((2 * n - 1 : Nat) : K) ≤ protectedLoss R Q B ε t σ e := by
  have a := sum_le (n := σ.length) (f := fun _ => c) fun i hi => by
    have := dual_below hA hB hc h (ht i hi); show c ≤ dual (R * Q * Q) B (t i); grind
  rw [sum_const] at a
  have b := mul_le_mul_left hc (OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (path_time_floor hn r))
  have d := mul_nonneg hε (OrderedRing.natCast_nonneg (R := K) (a := e))
  unfold protectedLoss; grind
end Thermo

/-! ## 12. A finite supply of fresh bits only postpones the reset -/

/-- **Ledger.** `bank` fresh bits at the start, `need` used per cycle, `reset i` bits erased and returned in cycle `i`. -/
theorem ledger {bank need : Nat} {fresh reset : Nat → Nat} (h0 : fresh 0 = bank)
    (step : ∀ i, fresh (i + 1) + need = fresh i + reset i) : ∀ c, fresh c + c * need = bank + (List.range c).foldl (fun a i => a + reset i) 0
  | 0 => by simp [h0]
  | c + 1 => by
    have := ledger h0 step c
    have := step c
    rw [List.range_succ, List.foldl_append, Nat.add_mul]; simp; omega

/-- Without any reset the bank lasts at most `bank / need` cycles. -/
theorem bank_lifetime {bank need c : Nat} {fresh : Nat → Nat} (hn : 0 < need) (h0 : fresh 0 = bank)
    (step : ∀ i, i < c → fresh (i + 1) + need = fresh i) : c ≤ bank / need := by
  rw [Nat.le_div_iff_mul_le hn]
  have : ∀ k, k ≤ c → fresh k + k * need = bank := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih => intro hk; have := ih (by omega); have := step k (by omega); rw [Nat.add_mul]; omega
  have := this c (Nat.le_refl c); omega

/-- The bound is met. -/
theorem bank_lifetime_met (bank need : Nat) : ∃ fresh : Nat → Nat, fresh 0 = bank ∧
    ∀ i, i < bank / need → fresh (i + 1) + need = fresh i := by
  refine ⟨fun i => bank - i * need, by simp, fun i hi => ?_⟩
  have : (i + 1) * need ≤ bank := Nat.le_trans (Nat.mul_le_mul_right _ hi) (Nat.div_mul_le_self bank need)
  rw [Nat.add_mul] at this
  show bank - (i + 1) * need + need = bank - i * need
  rw [Nat.add_mul]; omega

theorem pigeonhole : ∀ {N m : Nat} {f : Nat → Nat}, (∀ i, i < m → f i < N) → (∀ i j, i < m → j < m → f i = f j → i = j) → m ≤ N
  | 0, m, f, b, _ => by
    refine Classical.byContradiction fun h => ?_
    have := b 0 (by omega); omega
  | N + 1, m, f, b, inj => by
    by_cases h : ∃ i, i < m ∧ f i = N
    · obtain ⟨k, hk, fk⟩ := h
      have := pigeonhole (N := N) (m := m - 1) (f := fun i => if i = k then f (m - 1) else f i)
        (fun i hi => by
          by_cases q : i = k
          · simp only [q, ite_true]
            have : f (m - 1) ≠ N := fun z => by have := inj (m - 1) k (by omega) hk (by omega); omega
            have := b (m - 1) (by omega); omega
          · simp only [q, ite_false]
            have : f i ≠ N := fun z => q (inj i k (by omega) hk (by omega))
            have := b i (by omega); omega)
        (fun i j hi hj e => by
          by_cases q : i = k <;> by_cases p : j = k <;> simp only [q, p, ite_true, ite_false] at e
          · omega
          · have := inj _ _ (by omega) (by omega) e; omega
          · have := inj _ _ (by omega) (by omega) e; omega
          · exact inj _ _ (by omega) (by omega) e)
      omega
    · have := pigeonhole (N := N) (m := m) (f := f) (fun i hi => by
        have : f i ≠ N := fun z => h ⟨i, hi, z⟩
        have := b i hi; omega) inj
      omega

/-- The machine after `c` cycles. Cycle `i` takes the state and a syndrome in `0..q-1` to a new state; the number
`m` lists the syndromes in base `q`. -/
def history (step : Nat → Nat → Nat → Nat) (q x : Nat) : Nat → Nat → Nat
  | 0, _ => x
  | c + 1, m => step c (history step q x c (m / q)) (m % q)

/-- Logically reversible cycles keep every syndrome history apart. -/
theorem history_injective {step : Nat → Nat → Nat → Nat} {q : Nat} (hq : 0 < q)
    (rev : ∀ c x y a b, a < q → b < q → step c x a = step c y b → x = y ∧ a = b) (x : Nat) :
    ∀ c m m', m < q ^ c → m' < q ^ c → history step q x c m = history step q x c m' → m = m'
  | 0, m, m', h, h', _ => by simp at h h'; omega
  | c + 1, m, m', h, h', e => by
    rw [Nat.pow_succ] at h h'
    obtain ⟨a, b⟩ := rev c _ _ _ _ (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) e
    have := history_injective hq rev x c (m / q) (m' / q) ((Nat.div_lt_iff_lt_mul hq).2 h) ((Nat.div_lt_iff_lt_mul hq).2 h') a
    rw [← Nat.div_add_mod m q, ← Nat.div_add_mod m' q, this, b]

/-- **No reversible bookkeeping beats the count.** If every cycle is logically reversible, can absorb each of the
`2 ^ need` syndromes and all states fit into `bank` bits, then there are at most `bank / need` cycles. -/
theorem bank_exhausted {step : Nat → Nat → Nat → Nat} {bank need c x : Nat} (hn : 0 < need)
    (rev : ∀ c x y a b, a < 2 ^ need → b < 2 ^ need → step c x a = step c y b → x = y ∧ a = b)
    (fits : ∀ m, m < (2 ^ need) ^ c → history step (2 ^ need) x c m < 2 ^ bank) : c ≤ bank / need := by
  have := pigeonhole fits (history_injective (Nat.two_pow_pos need) rev x c)
  rw [← Nat.pow_mul] at this
  rw [Nat.le_div_iff_mul_le hn, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (by omega)).1 this

/-! ## 13. A checker with proofs behind every verdict -/

section Checker
attribute [local instance] Semiring.natCast

inductive Tag where
  | accepted | badNode | noSupport | lockedRemoval | overBudget | garbage | noOutput | wrongMoves | wrongErasures
  | pricesTooHigh | notLeast | withinReach | enoughPebbles | tooFewErasures | tooManyErasures
  | badData | badEndpoints | wrongEnergy | unequalSteps | wrongCharge | wrongTime | offBalance | notBelowFloor | tooFast
  | outsideWindow | wrongReset | bankOverdrawn | bankNotEmptied | badScale | negativePrice | negativeSlack | brokenIdentity
  deriving DecidableEq, Repr

inductive Shape where
  | path (n : Nat) | tree (h : Nat) | graph (preds : List (List Nat))

def Shape.dag : Shape → Dag
  | .path n => ReversiblePebblingThermo.path n
  | .tree h => ReversiblePebblingThermo.tree h
  | .graph ps => ⟨ps.length, fun v => ps.getD (v - 1) []⟩

/-- Play the moves in order; stop at the first illegal one. -/
def play (G : Dag) (s : Nat) (erasing : Bool) : Config → Nat → List Nat → Sum Tag (Config × Nat)
  | C, e, [] => .inr (C, e)
  | C, e, v :: rest =>
    if ¬ (1 ≤ v ∧ v ≤ G.size) then .inl .badNode
    else if (G.pred v).all C = true then
      if count G.size (toggle C v) ≤ s then play G s erasing (toggle C v) e rest else .inl .overBudget
    else if C v = true then
      if erasing = true then
        if count G.size (toggle C v) ≤ s then play G s erasing (toggle C v) (e + 1) rest else .inl .overBudget
      else .inl .lockedRemoval
    else .inl .noSupport

def checkSchedule (g : Shape) (erasing : Bool) (s out : Nat) (moves : List Nat) (m e : Nat) : Tag :=
  if ¬ (1 ≤ out ∧ out ≤ g.dag.size) then .badNode else
  match play g.dag s erasing empty 0 moves with
  | .inl t => t
  | .inr (C, f) =>
    if C out = false then .noOutput
    else if count g.dag.size C ≠ 1 then .garbage
    else if moves.length ≠ m then .wrongMoves
    else if f ≠ e then .wrongErasures
    else .accepted

theorem play_run {G : Dag} {s : Nat} {b : Bool} {A : Config} : ∀ (l : List Nat) {σ : List Nat} {C D : Config} {e f : Nat},
    Run G s A σ e C → play G s b C e l = .inr (D, f) → Run G s A (l.reverse ++ σ) f D ∧ (b = false → f = e)
  | [], _, _, _, _, _, r, h => by
    simp only [play, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨r, fun _ => rfl⟩
  | v :: l, σ, C, D, e, f, r, h => by
    unfold play at h
    split at h
    · cases h
    · rename_i hv
      have hv : G.IsNode v := Classical.not_not.1 hv
      split at h
      · rename_i rd
        split at h
        · rename_i cap
          have := play_run l (.move v r hv (fun u hu => List.all_eq_true.1 rd u hu) cap) h
          simpa using this
        · cases h
      · rename_i rd
        split at h
        · rename_i on
          split at h
          · rename_i hb
            split at h
            · rename_i cap
              have := play_run l (.erase v r hv on (fun q => rd (List.all_eq_true.2 q)) cap) h
              refine ⟨by simpa using this.1, fun z => ?_⟩
              rw [hb] at z; cases z
            · cases h
          · cases h
        · cases h

theorem eq_single {n out : Nat} {C : Config} (ho : 1 ≤ out ∧ out ≤ n) (on : C out = true) (one : count n C = 1)
    (off : ∀ v, ¬ (1 ≤ v ∧ v ≤ n) → C v = false) : C = single out := by
  funext v
  by_cases h : v = out
  · subst h; rw [on]; simp [single]
  · rw [show single out v = false by simp [single, h]]
    by_cases k : 1 ≤ v ∧ v ≤ n
    · cases q : C v with
      | false => rfl
      | true =>
        rcases Nat.lt_or_ge v out with z | z
        · have := count_two k.1 z ho.2 q on; omega
        · have := count_two ho.1 (by omega : out < v) k.2 on q; omega
    · exact off v k

/-- **Accepted schedules are valid runs** that end with exactly one pebble, on the output. -/
theorem schedule_sound {g : Shape} {b : Bool} {s out : Nat} {moves : List Nat} {m e : Nat}
    (h : checkSchedule g b s out moves m e = .accepted) :
    Run g.dag s empty moves.reverse e (single out) ∧ moves.length = m ∧ (b = false → e = 0) := by
  unfold checkSchedule at h
  split at h
  · cases h
  · rename_i ho
    have ho := Classical.not_not.1 ho
    split at h
    · rename_i t hp
      exfalso
      -- `play` never reports success as a failure
      have : ∀ (l : List Nat) (C : Config) (f : Nat), play g.dag s b C f l ≠ .inl .accepted := by
        intro l
        induction l with
        | nil => intro C f q; cases q
        | cons v l ih =>
          intro C f q; unfold play at q
          (repeat' split at q) <;> first | cases q | exact ih _ _ q
      rw [h] at hp; exact this _ _ _ hp
    · rename_i C f hp
      (repeat' split at h) <;> try cases h
      rename_i on one len er
      have on : C out = true := by simpa using on
      have one : count g.dag.size C = 1 := Classical.not_not.1 one
      have len : moves.length = m := Classical.not_not.1 len
      have er : f = e := Classical.not_not.1 er
      obtain ⟨r, z⟩ := play_run moves .start hp
      subst er
      rw [List.append_nil] at r
      rw [eq_single ho on one fun v hv => r.outside hv] at r
      exact ⟨r, len, z⟩

/-- **Valid runs are accepted:** nothing correct is turned away. -/
theorem schedule_complete {g : Shape} {s out e : Nat} {σ : List Nat} (ho : 1 ≤ out ∧ out ≤ g.dag.size)
    (r : Run g.dag s empty σ e (single out)) : checkSchedule g true s out σ.reverse σ.length e = .accepted := by
  have key : ∀ {τ : List Nat} {f : Nat} {C : Config}, Run g.dag s empty τ f C → ∀ l,
      play g.dag s true empty 0 (τ.reverse ++ l) = play g.dag s true C f l := by
    intro τ f C k
    induction k with
    | start => intro l; rfl
    | @move τ f B v k a b c ih =>
      intro l
      rw [List.reverse_cons, List.append_assoc, ih, List.singleton_append]
      conv => lhs; unfold play
      rw [ite_eq_right (fun q => q a), ite_eq_left (List.all_eq_true.2 b), ite_eq_left c]
    | @erase τ f B v k a hv b c ih =>
      intro l
      rw [List.reverse_cons, List.append_assoc, ih, List.singleton_append]
      conv => lhs; unfold play
      rw [ite_eq_right (fun q => q a), ite_eq_right (fun q => b (List.all_eq_true.1 q)), ite_eq_left hv, ite_eq_left rfl, ite_eq_left c]
  have := key r []
  rw [List.append_nil] at this
  unfold checkSchedule
  rw [ite_eq_right (fun q => q ho), this]
  simp [play, single, count_single ho.1 ho.2]

/-- The entry of a price table in row `s`, column `n`. -/
def entry (table : List (List Nat)) (s n : Nat) : Nat := (table.getD s []).getD n 0

def pricesOk (table : List (List Nat)) (N S : Nat) : Bool :=
  (List.range S).all fun s => decide (entry table (s + 1) 1 ≤ 1) &&
    (List.range (N + 1)).all fun n => (List.range n).all fun m =>
      decide (m = 0 ∨ entry table (s + 1) n ≤ entry table (s + 1) m + entry table s m + entry table s (n - m))

theorem pricesOk_sound {table : List (List Nat)} {N S : Nat} (h : pricesOk table N S = true) : PriceTable N S (entry table) := by
  simp only [pricesOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun s hs => (h s hs).1, fun s n m hs hn m1 hm => by
    rcases (h s hs).2 n (by omega) m hm with q | q
    · omega
    · exact q⟩

/-- A schedule together with a price table that proves it shortest. -/
def checkLeast (n s : Nat) (moves : List Nat) (table : List (List Nat)) : Tag :=
  match checkSchedule (.path n) false s n moves moves.length 0 with
  | .accepted =>
    if pricesOk table n s = false then .pricesTooHigh else if entry table s n ≠ moves.length then .notLeast else .accepted
  | t => t

theorem least_sound {n s : Nat} {moves : List Nat} {table : List (List Nat)} (h : checkLeast n s moves table = .accepted) :
    1 ≤ n ∧ Run (path n) s empty moves.reverse 0 (single n) ∧
      ∀ σ, Run (path n) s empty σ 0 (single n) → moves.length ≤ σ.length := by
  unfold checkLeast at h
  split at h
  · rename_i ok
    have hn : 1 ≤ n := by
      refine Classical.byContradiction fun q => ?_
      unfold checkSchedule at ok
      rw [ite_eq_left (fun z => q z.1)] at ok; cases ok
    split at h
    · cases h
    · rename_i p
      split at h
      · cases h
      · rename_i l
        have l : entry table s n = moves.length := Classical.not_not.1 l
        refine ⟨hn, (schedule_sound ok).1, fun σ r => ?_⟩
        rw [← l]
        exact (pricesOk_sound (by simpa using p)).bound hn (Nat.le_refl n) (Nat.le_refl s) r
  · rename_i t; exact absurd h t

/-- What can be certified. -/
inductive Cert where
  /-- A schedule on a graph: budget, output, moves in order, claimed number of moves and of erasures. -/
  | schedule (g : Shape) (erasing : Bool) (s out : Nat) (moves : List Nat) (m e : Nat)
  /-- A shortest reversible schedule on a path. -/
  | least (n s : Nat) (moves : List Nat) (table : List (List Nat))
  /-- Node `n` is out of reach for `s` pebbles without erasing. -/
  | ceiling (n s : Nat)
  /-- `e` is the least number of erasures for node `n` with `s` pebbles. -/
  | erasures (n s e : Nat)
  /-- `s` pebbles are too few for a tree of `h` levels. -/
  | treeFloor (h s : Nat)
  /-- Heat of a charging schedule, given by its voltages. -/
  | charging (C V : Rat) (v : List Rat) (E : Rat)
  /-- A charging schedule that is the only optimum for its number of steps. -/
  | bestCharging (C V : Rat) (v : List Rat) (E : Rat)
  /-- Heat, charge and duration of a stepwise current `(I, d)`. -/
  | drag (R Q T : Rat) (profile : List (Rat × Rat)) (E : Rat)
  /-- Least drag of any reversible strategy within total time `T`. -/
  | wall (R Q T : Rat) (n s : Nat) (moves : List Nat) (table : List (List Nat)) (E : Rat)
  /-- Least loss of any reversible strategy at any speeds under noise. -/
  | noisyWall (R Q B t0 : Rat) (n s : Nat) (moves : List Nat) (table : List (List Nat)) (E : Rat)
  /-- The one best duration `t0` for the loss `A / t + B t`. -/
  | speed (A B t0 E : Rat)
  /-- A loss `c` that no speed reaches. -/
  | unreachable (A B c : Rat)
  /-- Without noise, every duration from `t` on keeps the loss below `δ`. -/
  | slow (A δ t : Rat)
  /-- Reset cost of `cells` cells exposed for time `t`. -/
  | reset (ε rate t cells cost : Rat)
  /-- Longest life of a bank of fresh bits. -/
  | bank (size need cycles : Nat)
  /-- `scale * (cost - floor) = sum of price * slack`. -/
  | margin (scale cost floor : Rat) (terms : List (Rat × Rat))

def volts (v : List Rat) : Nat → Rat := fun i => v.getD i 0
def firsts (l : List (Rat × Rat)) : Nat → Rat := fun i => (l.getD i (0, 0)).1
def seconds (l : List (Rat × Rat)) : Nat → Rat := fun i => (l.getD i (0, 0)).2

/-- The meaning of an accepted certificate. -/
def Cert.Claim : Cert → Prop
  | .schedule g b s out moves m e =>
    Run g.dag s empty moves.reverse e (single out) ∧ moves.length = m ∧ (b = false → e = 0)
  | .least n s moves _ => Run (path n) s empty moves.reverse 0 (single n) ∧
      ∀ σ, Run (path n) s empty σ 0 (single n) → moves.length ≤ σ.length
  | .ceiling n s => ∀ σ, ¬ Run (path n) s empty σ 0 (single n)
  | .erasures n s e => (∃ σ, Run (path n) s empty σ e (single n)) ∧ ∀ σ e', Run (path n) s empty σ e' (single n) → e ≤ e'
  | .treeFloor h s => ∀ σ e C, Run (tree h) s empty σ e C → C 1 = false
  | .charging C V v E => heat C (volts v) (v.length - 1) = E ∧ C * V * V / (2 * ((v.length - 1 : Nat) : Rat)) ≤ E
  | .bestCharging C V v E => heat C (volts v) (v.length - 1) = E ∧ ∀ w : Nat → Rat, w 0 = 0 → w (v.length - 1) = V →
      E ≤ heat C w (v.length - 1) ∧ (heat C w (v.length - 1) = E → ∀ i, i ≤ v.length - 1 → w i = volts v i)
  | .drag R Q T l E => ReversiblePebblingThermo.drag R (firsts l) (seconds l) l.length = E ∧ R * Q * Q ≤ E * T
  | .wall R Q T n s _ _ E => (∀ σ t, Run (path n) s empty σ 0 (single n) → (∀ i, i < σ.length → 0 < t i) → sum σ.length t = T →
      E ≤ gates R Q t σ.length) ∧ ∃ σ t, Run (path n) s empty σ 0 (single n) ∧ sum σ.length t = T ∧ gates R Q t σ.length = E
  | .noisyWall R Q B t0 n s _ _ E => (∀ σ t, Run (path n) s empty σ 0 (single n) → (∀ i, i < σ.length → 0 < t i) →
      E ≤ protectedLoss R Q B 0 t σ 0) ∧ ∃ σ, Run (path n) s empty σ 0 (single n) ∧ protectedLoss R Q B 0 (fun _ => t0) σ 0 = E
  | .speed A B t0 E => dual A B t0 = E ∧ ∀ t, 0 < t → E ≤ dual A B t ∧ (dual A B t = E → t = t0)
  | .unreachable A B c => ∀ t, 0 < t → c < dual A B t
  | .slow A δ t => ∀ t', t ≤ t' → dual A 0 t' ≤ δ
  | .reset ε rate t cells cost => ∀ paid, ε * cells * entropyFloor (rate * t) ≤ paid → cost ≤ paid
  | .bank size need cycles => (∀ (c : Nat) (fresh : Nat → Nat), fresh 0 = size → (∀ i, i < c → fresh (i + 1) + need = fresh i) → c ≤ cycles) ∧
      ∃ fresh : Nat → Nat, fresh 0 = size ∧ ∀ i, i < cycles → fresh (i + 1) + need = fresh i
  | .margin _ cost floor _ => floor ≤ cost

def check : Cert → Tag
  | .schedule g b s out moves m e => checkSchedule g b s out moves m e
  | .least n s moves table => checkLeast n s moves table
  | .ceiling n s => if n ≤ 2 ^ (s - 1) then .withinReach else .accepted
  | .erasures n s e => if ¬ (1 ≤ n ∧ 2 ≤ s) then .badData else if e < minErasures n s then .tooFewErasures
      else if minErasures n s < e then .tooManyErasures else .accepted
  | .treeFloor h s => if h < 2 then .badData else if h + 1 ≤ s then .enoughPebbles else .accepted
  | .charging C V v E => if ¬ (0 < C ∧ 2 ≤ v.length) then .badData else if ¬ (volts v 0 = 0 ∧ volts v (v.length - 1) = V) then .badEndpoints
      else if heat C (volts v) (v.length - 1) ≠ E then .wrongEnergy else .accepted
  | .bestCharging C V v E => if ¬ (0 < C ∧ 2 ≤ v.length) then .badData else if ¬ (volts v 0 = 0 ∧ volts v (v.length - 1) = V) then .badEndpoints
      else if ¬ (∀ i, i < v.length → volts v i = (i : Rat) * (V / ((v.length - 1 : Nat) : Rat))) then .unequalSteps
      else if heat C (volts v) (v.length - 1) ≠ E then .wrongEnergy else .accepted
  | .drag R Q T l E => if ¬ (0 < R ∧ 1 ≤ l.length ∧ ∀ i, i < l.length → 0 < seconds l i) then .badData
      else if charge (firsts l) (seconds l) l.length ≠ Q then .wrongCharge else if sum l.length (seconds l) ≠ T then .wrongTime
      else if ReversiblePebblingThermo.drag R (firsts l) (seconds l) l.length ≠ E then .wrongEnergy else .accepted
  | .wall R Q T n s moves table E => if ¬ (0 < R ∧ 0 < T) then .badData else
      match checkLeast n s moves table with
      | .accepted => if E * T ≠ R * Q * Q * (moves.length : Rat) * (moves.length : Rat) then .wrongEnergy else .accepted
      | t => t
  | .noisyWall R Q B t0 n s moves table E => if ¬ (0 < B ∧ 0 < t0) then .badData else if R * Q * Q ≠ B * t0 * t0 then .offBalance else
      match checkLeast n s moves table with
      | .accepted => if E ≠ 2 * B * t0 * (moves.length : Rat) then .wrongEnergy else .accepted
      | t => t
  | .speed A B t0 E => if ¬ (0 < B ∧ 0 < t0) then .badData else if A ≠ B * t0 * t0 then .offBalance
      else if E ≠ 2 * B * t0 then .wrongEnergy else .accepted
  | .unreachable A B c => if ¬ (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ c) then .badData else if ¬ c * c < 4 * A * B then .notBelowFloor else .accepted
  | .slow A δ t => if ¬ (0 ≤ A ∧ 0 < δ ∧ 0 < t) then .badData else if ¬ A ≤ δ * t then .tooFast else .accepted
  | .reset ε rate t cells cost => if ¬ (0 ≤ ε ∧ 0 ≤ rate ∧ 0 ≤ t ∧ 0 ≤ cells) then .badData else if ¬ 2 * (rate * t) ≤ 1 then .outsideWindow
      else if cost ≠ 2 * ε * cells * rate * t then .wrongReset else .accepted
  | .bank size need cycles => if need = 0 then .badData else if size < cycles * need then .bankOverdrawn
      else if (cycles + 1) * need ≤ size then .bankNotEmptied else .accepted
  | .margin scale cost floor l => if ¬ 0 < scale then .badScale else if ¬ (∀ i, i < l.length → 0 ≤ firsts l i) then .negativePrice
      else if ¬ (∀ i, i < l.length → 0 ≤ seconds l i) then .negativeSlack
      else if scale * (cost - floor) ≠ sum l.length (fun i => firsts l i * seconds l i) then .brokenIdentity else .accepted

/-- **Soundness.** Whatever the checker accepts is true. -/
theorem check_sound (c : Cert) (h : check c = .accepted) : c.Claim := by
  cases c with
  | schedule g b s out moves m e => exact schedule_sound h
  | least n s moves table => exact (least_sound h).2
  | ceiling n s =>
    simp only [check] at h; split at h
    · cases h
    · rename_i q; intro σ r
      have := Nat.two_pow_pos (s - 1)
      exact q (reversible_ceiling (by omega) r)
  | erasures n s e =>
    simp only [check] at h; split at h
    · cases h
    · rename_i q
      have ⟨hn, hs⟩ := Classical.not_not.1 q
      split at h
      · cases h
      · split at h
        · cases h
        · have he : e = minErasures n s := by omega
          have low : ∀ σ e', Run (path n) s empty σ e' (single n) → e ≤ e' := fun σ e' r => by
            rw [he]; exact (erasures_exact hn hs).1 ⟨σ, e', Nat.le_refl _, r⟩
          obtain ⟨σ, e', h', r⟩ := (erasures_exact hn hs).2 (Nat.le_refl (minErasures n s))
          have := low σ e' r
          obtain rfl : e' = e := by omega
          exact ⟨⟨σ, r⟩, low⟩
  | treeFloor h' s =>
    simp only [check] at h; split at h
    · cases h
    · split at h
      · cases h
      · rename_i a b; intro σ e C r
        cases q : C 1 with
        | false => rfl
        | true => exact absurd (tree_floor (by omega) r q) b
  | charging C V v E =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c
    exact ⟨c, c ▸ charging_floor a.1 (by omega) b.1 b.2⟩
  | bestCharging C V v E =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b u c
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c; have u := Classical.not_not.1 u
    have hN : 1 ≤ v.length - 1 := by omega
    have e : E = C * V * V / (2 * ((v.length - 1 : Nat) : Rat)) := by
      rw [← c]; exact (charging_unique a.1 hN b.1 b.2).2 fun i hi => u i (by omega)
    refine ⟨c, fun w w0 wN => ⟨by rw [e]; exact charging_floor a.1 hN w0 wN, fun q i hi => ?_⟩⟩
    rw [e] at q
    rw [(charging_unique a.1 hN w0 wN).1 q i hi, u i (by omega)]
  | drag R Q T l E =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c d
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c; have d := Classical.not_not.1 d
    refine ⟨d, ?_⟩
    have := drag_floor (I := firsts l) a.1 a.2.1 a.2.2
    rwa [b, c, d] at this
  | wall R Q T n s moves table E =>
    simp only [check] at h; split at h
    · cases h
    · rename_i a
      have ⟨hR, hT⟩ := Classical.not_not.1 a
      split at h
      · rename_i ok
        split at h
        · cases h
        · rename_i e
          have e := Classical.not_not.1 e
          obtain ⟨hn, r, low⟩ := least_sound ok
          have hl : 1 ≤ moves.reverse.length := by have := path_time_floor hn r; omega
          constructor
          · intro σ t r' ht hsum
            have k := low σ r'
            rw [List.length_reverse] at hl
            have f := gates_floor (Q := Q) hR (Nat.le_trans hl k) ht
            rw [hsum] at f
            have p : 0 ≤ R * (Q * Q) := mul_nonneg (by grind) (sq_nonneg Q)
            have g := mul_le_mul_left p (cast_sq_le (K := Rat) k)
            exact le_of_mul_le hT (by grind)
          · refine ⟨_, _, r, (gates_uniform (R := R) (Q := Q) hl hT).2, ?_⟩
            rw [(gates_uniform hl hT).1, List.length_reverse, ← e]; grind
      · rename_i t; exact absurd h t
  | noisyWall R Q B t0 n s moves table E =>
    simp only [check] at h; split at h
    · cases h
    · rename_i a
      have ⟨hB, ht0⟩ := Classical.not_not.1 a
      split at h
      · cases h
      · rename_i bal
        have bal := Classical.not_not.1 bal
        split at h
        · rename_i ok
          split at h
          · cases h
          · rename_i e
            have e := Classical.not_not.1 e
            obtain ⟨hn, r, low⟩ := least_sound ok
            constructor
            · intro σ t r' ht
              have a := sum_le (n := σ.length) (f := fun _ => 2 * B * t0) fun i hi => (dual_unique hB (ht i hi) bal).1
              rw [sum_const] at a
              have b := mul_le_mul_left (c := 2 * B * t0) (by have := mul_pos hB ht0; grind)
                (OrderedRing.natCast_le_natCast_of_le (R := Rat) _ _ (low σ r'))
              unfold protectedLoss; rw [Semiring.natCast_zero]; grind
            · refine ⟨_, r, ?_⟩
              unfold protectedLoss
              rw [sum_congr (g := fun _ => 2 * B * t0) fun i _ => ((dual_unique hB ht0 bal).2).2 rfl, sum_const,
                List.length_reverse, Semiring.natCast_zero]
              grind
        · rename_i t; exact absurd h t
  | speed A B t0 E =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c
    subst c
    exact ⟨((dual_unique a.1 a.2 b).2).2 rfl, fun t ht => ⟨(dual_unique a.1 ht b).1, ((dual_unique a.1 ht b).2).1⟩⟩
  | unreachable A B c =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b
    exact fun t ht => dual_below a.1 a.2.1 a.2.2 b ht
  | slow A δ t =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b
    intro t' ht'
    have := mul_le_mul_left (c := δ) (by grind) ht'
    exact noise_free (by grind) (by grind)
  | reset ε rate t cells cost =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c
    intro paid hp
    rw [c]; exact syndrome_floor a.1 a.2.1 a.2.2.2 a.2.2.1 b hp
  | bank size need cycles =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c
    have hn : 0 < need := Nat.pos_of_ne_zero a
    have e : cycles = size / need := by
      refine Nat.le_antisymm ((Nat.le_div_iff_mul_le hn).2 (by omega)) ?_
      have := (Nat.div_lt_iff_lt_mul hn).2 (show size < (cycles + 1) * need by omega)
      omega
    subst e
    exact ⟨fun c fresh h0 st => bank_lifetime hn h0 st, bank_lifetime_met size need⟩
  | margin scale cost floor l =>
    simp only [check] at h; (repeat' split at h) <;> try cases h
    rename_i a b c d
    have a := Classical.not_not.1 a; have b := Classical.not_not.1 b; have c := Classical.not_not.1 c; have d := Classical.not_not.1 d
    exact (Margin.mk a b c d).bound
end Checker

/-! ## 14. The certificates

The block between the marks is written by `verify_reversible_thermo.py --emit`. The harness stops if it differs from
the certificates it checks itself, so both checkers judge the same data. -/

-- GENERATED BEGIN
def genuine : List Cert := [
  /- pathTwoPebbles -/ .schedule (.path 12) true 2 12 [1, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9, 8, 10, 9, 11, 10, 12, 11] 23 10,
  /- pathBennett -/ .schedule (.path 8) false 4 8 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] 27 0,
  /- pathFullSpace -/ .schedule (.path 9) false 9 9 [1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 6, 5, 4, 3, 2, 1] 17 0,
  /- pathThreeErasures -/ .schedule (.path 20) true 4 20 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1, 9, 10, 9, 11, 12, 11, 9, 10, 9, 8, 13, 14, 13, 15, 16, 15, 13, 14, 13, 12, 17, 18, 17, 19, 20, 19, 17, 18, 17, 16] 55 3,
  /- treeErasing -/ .schedule (.tree 4) true 5 1 [8, 9, 4, 8, 9, 10, 11, 5, 10, 11, 2, 4, 5, 12, 13, 6, 12, 13, 14, 15, 7, 14, 15, 3, 6, 7, 1, 2, 3] 29 6,
  /- treeReversible -/ .schedule (.tree 3) false 5 1 [4, 5, 2, 5, 4, 6, 7, 3, 7, 6, 1, 6, 7, 3, 7, 6, 4, 5, 2, 5, 4] 21 0,
  /- graphFullSpace -/ .schedule (.graph [[], [1], [1], [2, 3], [1, 4], [3, 5]]) false 6 6 [1, 2, 3, 4, 5, 6, 5, 4, 3, 2, 1] 11 0,
  /- leastEight -/ .least 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]],
  /- leastSixteen -/ .least 16 5 [1, 2, 3, 4, 3, 2, 5, 6, 5, 7, 8, 7, 5, 6, 5, 2, 3, 4, 3, 2, 1, 9, 10, 11, 12, 11, 10, 9, 13, 14, 13, 15, 16, 15, 13, 14, 13, 9, 10, 9, 11, 12, 11, 9, 10, 9, 1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 3, 4, 3, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 9, 13, 17, 21, 25, 29, 33, 39, 45, 53, 61, 71]],
  /- leastNoOverhead -/ .least 9 9 [1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 7, 6, 5, 4, 3, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25, 1000], [0, 1, 3, 5, 7, 9, 13, 17, 21, 25], [0, 1, 3, 5, 7, 9, 11, 15, 19, 23], [0, 1, 3, 5, 7, 9, 11, 13, 17, 21], [0, 1, 3, 5, 7, 9, 11, 13, 15, 19], [0, 1, 3, 5, 7, 9, 11, 13, 15, 17]],
  /- ceilingFive -/ .ceiling 5 3,
  /- ceilingSeventeen -/ .ceiling 17 5,
  /- erasuresHundred -/ .erasures 100 5 11,
  /- erasuresNone -/ .erasures 1024 11 0,
  /- treeFloorSix -/ .treeFloor 6 6,
  /- chargingUneven -/ .charging 2 3 [0, (1/2), 1, (5/2), 3] 3,
  /- chargingBack -/ .charging 1 1 [0, (3/2), 1] (5/4),
  /- chargingEqual -/ .bestCharging 2 3 [0, (1/2), 1, (3/2), 2, (5/2), 3] (3/2),
  /- dragPulse -/ .drag 2 6 6 [(2, 1), (1, 3), ((1/2), 2)] 15,
  /- dragConstant -/ .drag 3 5 4 [((5/4), 1), ((5/4), 3)] (75/4),
  /- wallEight -/ .wall 2 3 100 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] (225/2),
  /- noisyWallEight -/ .noisyWall 2 3 (1/2) 6 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] 150,
  /- speedBalanced -/ .speed 18 (1/2) 6 6,
  /- belowIrrationalFloor -/ .unreachable 1 2 (14/5),
  /- slowEnough -/ .slow 18 (1/1000) 18000,
  /- resetSevenCells -/ .reset 1 (1/100) 5 7 (7/10),
  /- bankSteane -/ .bank 1000 6 166,
  /- bankTooSmall -/ .bank 5 6 0,
  /- marginCharging -/ .margin 1 3 (9/4) [(1, (1/16)), (1, (1/16)), (1, (9/16)), (1, (1/16))],
  /- marginSpeed -/ .margin 4 (13/2) 6 [((1/2), 4)]]

def tampered : List (Cert × Tag) := [
  /- skipANode -/ (.schedule (.path 8) false 4 8 [1, 3, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] 27 0, .noSupport),
  /- removeWithoutSupport -/ (.schedule (.path 12) false 2 12 [1, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9, 8, 10, 9, 11, 10, 12, 11] 23 10, .lockedRemoval),
  /- onePebbleFewer -/ (.schedule (.path 8) false 3 8 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] 27 0, .overBudget),
  /- garbageLeft -/ (.schedule (.path 4) false 4 4 [1, 2, 3, 4] 4 0, .garbage),
  /- outputCleared -/ (.schedule (.path 3) false 3 3 [1, 2, 3, 3, 2, 1] 6 0, .noOutput),
  /- nodeOutsidePath -/ (.schedule (.path 3) false 3 3 [1, 2, 3, 4] 4 0, .badNode),
  /- outputOutsidePath -/ (.schedule (.path 8) false 4 9 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] 27 0, .badNode),
  /- movesUnderstated -/ (.schedule (.path 8) false 4 8 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] 25 0, .wrongMoves),
  /- erasuresHidden -/ (.schedule (.path 12) true 2 12 [1, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 7, 6, 8, 7, 9, 8, 10, 9, 11, 10, 12, 11] 23 0, .wrongErasures),
  /- erasuresHiddenTree -/ (.schedule (.tree 4) true 5 1 [8, 9, 4, 8, 9, 10, 11, 5, 10, 11, 2, 4, 5, 12, 13, 6, 12, 13, 14, 15, 7, 14, 15, 3, 6, 7, 1, 2, 3] 29 5, .wrongErasures),
  /- treeMissingChild -/ (.schedule (.tree 2) true 3 1 [2, 1, 2] 3 0, .noSupport),
  /- treeOverBudget -/ (.schedule (.tree 3) false 4 1 [4, 5, 2, 5, 4, 6, 7, 3, 7, 6, 1, 6, 7, 3, 7, 6, 4, 5, 2, 5, 4] 21 0, .overBudget),
  /- treeCalledReversible -/ (.schedule (.tree 4) false 5 1 [8, 9, 4, 8, 9, 10, 11, 5, 10, 11, 2, 4, 5, 12, 13, 6, 12, 13, 14, 15, 7, 14, 15, 3, 6, 7, 1, 2, 3] 29 6, .lockedRemoval),
  /- graphMissingInput -/ (.schedule (.graph [[], [1], [1], [2, 3], [1, 4], [3, 5]]) false 6 6 [1, 2, 4, 4, 5, 6, 5, 4, 3, 2, 1] 11 0, .noSupport),
  /- bennettCalledLeast -/ (.least 8 4 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]], .notLeast),
  /- raisedPrice -/ (.least 8 4 [1, 2, 1, 3, 4, 3, 1, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 27]], .pricesTooHigh),
  /- loweredPrice -/ (.least 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 24]], .notLeast),
  /- leastOverBudget -/ (.least 8 3 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]], .overBudget),
  /- ceilingTooLow -/ (.ceiling 4 3, .withinReach),
  /- erasuresTooFew -/ (.erasures 100 5 10, .tooFewErasures),
  /- erasuresTooMany -/ (.erasures 100 5 12, .tooManyErasures),
  /- erasuresOnePebble -/ (.erasures 3 1 1, .badData),
  /- treeFloorTooHigh -/ (.treeFloor 6 7, .enoughPebbles),
  /- heatUnderstated -/ (.charging 2 3 [0, (1/2), 1, (5/2), 3] (9/4), .wrongEnergy),
  /- chargeStopsShort -/ (.charging 2 (7/2) [0, (1/2), 1, (5/2), 3] 3, .badEndpoints),
  /- negativeCapacitance -/ (.charging (-2) 3 [0, (1/2), 1, (5/2), 3] 3, .badData),
  /- unevenCalledBest -/ (.bestCharging 2 3 [0, (1/2), 1, (5/2), 3] 3, .unequalSteps),
  /- bestHeatTooLow -/ (.bestCharging 2 3 [0, (1/2), 1, (3/2), 2, (5/2), 3] 1, .wrongEnergy),
  /- dragChargeWrong -/ (.drag 2 7 6 [(2, 1), (1, 3), ((1/2), 2)] 15, .wrongCharge),
  /- dragTimeStretched -/ (.drag 2 6 12 [(2, 1), (1, 3), ((1/2), 2)] 15, .wrongTime),
  /- dragHeatWrong -/ (.drag 2 6 6 [(2, 1), (1, 3), ((1/2), 2)] 12, .wrongEnergy),
  /- dragZeroDuration -/ (.drag 2 6 6 [(2, 1), (1, 3), ((1/2), 2), (1, 0)] 15, .badData),
  /- wallLinearInMoves -/ (.wall 2 3 100 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] (9/2), .wrongEnergy),
  /- wallBelowPebbles -/ (.wall 2 3 100 8 3 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] (225/2), .overBudget),
  /- noisyWallOffSpeed -/ (.noisyWall 2 3 (1/2) 5 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] 150, .offBalance),
  /- noisyWallTooLow -/ (.noisyWall 2 3 (1/2) 6 8 4 [1, 2, 3, 4, 3, 2, 1, 5, 6, 5, 7, 8, 7, 5, 6, 5, 1, 2, 1, 3, 4, 3, 1, 2, 1] [[0, 1000, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 1000, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 1000, 1000, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 9, 1000, 1000, 1000, 1000], [0, 1, 3, 5, 7, 11, 15, 19, 25]] 149, .wrongEnergy),
  /- speedOffBalance -/ (.speed 18 (1/2) 5 6, .offBalance),
  /- speedFloorTooLow -/ (.speed 18 (1/2) 6 5, .wrongEnergy),
  /- noiseLeftOut -/ (.speed 18 0 6 6, .badData),
  /- aboveIrrationalFloor -/ (.unreachable 1 2 3, .notBelowFloor),
  /- tooFastForTarget -/ (.slow 18 (1/1000) 17999, .tooFast),
  /- exposurePastHalf -/ (.reset 1 (1/100) 51 7 (357/50), .outsideWindow),
  /- resetForFree -/ (.reset 1 (1/100) 5 7 0, .wrongReset),
  /- bankOneCycleMore -/ (.bank 1000 6 167, .bankOverdrawn),
  /- bankOneCycleLess -/ (.bank 1000 6 165, .bankNotEmptied),
  /- bankForFree -/ (.bank 1000 0 166, .badData),
  /- scaleNegative -/ (.margin (-4) (13/2) 6 [((1/2), 4)], .badScale),
  /- priceNegative -/ (.margin 4 (13/2) 6 [((-1/2), 4)], .negativePrice),
  /- slackNegative -/ (.margin 4 (13/2) 6 [((1/2), (-4))], .negativeSlack),
  /- floorRaised -/ (.margin 4 (13/2) (25/4) [((1/2), 4)], .brokenIdentity)]
-- GENERATED END

/-- The kernel accepts every genuine certificate. -/
theorem genuine_accepted : genuine.all (fun c => decide (check c = .accepted)) = true := by decide +kernel

/-- So all their claims hold. -/
theorem genuine_true : ∀ c, c ∈ genuine → c.Claim := fun c h =>
  check_sound c (by simpa using List.all_eq_true.1 genuine_accepted c h)

/-- The kernel rejects every tampered certificate for the reason named in advance. -/
theorem tampered_rejected : tampered.all (fun p => decide (check p.1 = p.2 ∧ p.2 ≠ .accepted)) = true := by decide +kernel

theorem suite_size : 20 ≤ genuine.length ∧ 24 ≤ tampered.length := by decide

end ReversiblePebblingThermo
