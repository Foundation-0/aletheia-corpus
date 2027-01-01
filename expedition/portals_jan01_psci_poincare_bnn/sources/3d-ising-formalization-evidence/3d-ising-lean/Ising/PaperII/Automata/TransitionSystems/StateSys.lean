import Ising.PaperII.Automata.TransitionSystems.Kernel

/-!
# Finite transition systems with output, and the finite-kernel criterion

Stage AL, part 2: `manuscript/cubic_ising_ams.tex`, the paragraph after Definition
`mod:def-kernel` (tex 2448-2457).

A transition system with output on digit vectors (`cubAL_StateSys d S R`) has a state set `S`,
one transition `trans ε : S → S` for every digit vector `ε ∈ {0,1}^d` and an output map
`out : S → R`. `cubAL_run δ ℓ n s` reads the `ℓ` least significant simultaneous binary digits of
the index tuple `n`, least significant first, starting from the state `s`.

* `cubAL_Gen sys s f`: the system started at `s` produces `f`, for every common word length
  `ℓ` that contains the binary expansions of the indices (zero-digit padding invariance is built
  into this notion).
* `cubAL_PadInv sys`: appending a zero digit vector does not change an output,
  `out (trans 0 s) = out s`.
* `cubAL_kernelSys f`: the kernel elements as states, `Λ_ε` as the transition labelled `ε`, and
  `g ↦ g 0` as output (`cubAL_kernelSys_gen`, `cubAL_kernelSys_padInv`).
* `cubAL_isAuto_of_gen`: conversely a finite system that produces `f` gives a finite binary
  kernel, with at most as many elements as states (`cubAL_kernel_ncard_le`).
* `cubAL_isAuto_iff_sys`: the claim of tex 2448-2457, a finite binary kernel exists if and
  only if a finite, padding-invariant, LSD-first transition system with output produces `f`.
-/

set_option autoImplicit false

namespace Ising3D

universe u v

/-- A transition system with output reading simultaneous binary digit vectors `ε ∈ {0,1}^d`
(paper, tex 2448-2457): state set `S`, transitions and output map. -/
structure cubAL_StateSys (d : ℕ) (S : Type u) (R : Type v) where
  /-- The transition labelled by the digit vector `ε`. -/
  trans : (Fin d → Fin 2) → S → S
  /-- The output of a state. -/
  out : S → R

/-- The least significant binary digit vector `(n_i mod 2)_i` of an index tuple. -/
def cubAL_digit {d : ℕ} (n : Fin d → ℕ) : Fin d → Fin 2 :=
  fun i ↦ ⟨n i % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The index tuple `(⌊n_i / 2⌋)_i` with the least significant digits removed. -/
def cubAL_half {d : ℕ} (n : Fin d → ℕ) : Fin d → ℕ :=
  fun i ↦ n i / 2

/-- Reading the `ℓ` least significant simultaneous binary digits of `n`, least significant
first, from the state `s`, with transitions `δ`. -/
def cubAL_run {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) :
    ℕ → (Fin d → ℕ) → S → S
  | 0, _, s => s
  | ℓ + 1, n, s => cubAL_run δ ℓ (cubAL_half n) (δ (cubAL_digit n) s)

/-- The system `sys` started at `s` produces the array `f`: for every word length `ℓ` that
contains the binary expansions of all indices (`n_i < 2^ℓ`), the output after reading the `ℓ`
digit vectors of `n`, least significant first, is `f n`. -/
def cubAL_Gen {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s : S)
    (f : (Fin d → ℕ) → R) : Prop :=
  ∀ ℓ : ℕ, ∀ n : Fin d → ℕ, (∀ i, n i < 2 ^ ℓ) → sys.out (cubAL_run sys.trans ℓ n s) = f n

/-- Zero-digit padding invariance: appending the zero digit vector does not change an output,
`out (trans 0 s) = out s` for every state. -/
def cubAL_PadInv {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) : Prop :=
  ∀ s, sys.out (sys.trans 0 s) = sys.out s

/-- The digit vector of `2n + ε` is `ε`. -/
theorem cubAL_digit_two_mul_add {d : ℕ} (n : Fin d → ℕ) (ε : Fin d → Fin 2) :
    cubAL_digit (fun i ↦ 2 * n i + (ε i : ℕ)) = ε := by
  funext i
  apply Fin.ext
  simp only [cubAL_digit]
  have := (ε i).isLt
  omega

/-- Removing the digit vector of `2n + ε` gives `n`. -/
theorem cubAL_half_two_mul_add {d : ℕ} (n : Fin d → ℕ) (ε : Fin d → Fin 2) :
    cubAL_half (fun i ↦ 2 * n i + (ε i : ℕ)) = n := by
  funext i
  simp only [cubAL_half]
  have := (ε i).isLt
  omega

/-- Every index tuple is `2 ⌊n/2⌋ + (n mod 2)`. -/
theorem cubAL_two_mul_half_add_digit {d : ℕ} (n : Fin d → ℕ) :
    (fun i ↦ 2 * cubAL_half n i + (cubAL_digit n i : ℕ)) = n := by
  funext i
  simp only [cubAL_half, cubAL_digit]
  omega

/-- Reading `a + b` digits is reading `a` digits and then the `b` digits of `⌊n / 2^a⌋`. -/
theorem cubAL_run_add {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (a b : ℕ)
    (n : Fin d → ℕ) (s : S) :
    cubAL_run δ (a + b) n s = cubAL_run δ b (fun i ↦ n i / 2 ^ a) (cubAL_run δ a n s) := by
  induction a generalizing n s with
  | zero => simp [cubAL_run]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, cubAL_run, ih, cubAL_run]
    congr 2
    funext i
    simp only [cubAL_half, Nat.div_div_eq_div_mul, pow_succ, mul_comm]

/-- Reading `ℓ` digits depends only on the residues of the indices modulo `2^ℓ`. -/
theorem cubAL_run_congr {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (ℓ : ℕ)
    {n n' : Fin d → ℕ} (h : ∀ i, n i % 2 ^ ℓ = n' i % 2 ^ ℓ) (s : S) :
    cubAL_run δ ℓ n s = cubAL_run δ ℓ n' s := by
  induction ℓ generalizing n n' s with
  | zero => rfl
  | succ ℓ ih =>
    have key : ∀ i, n i % 2 = n' i % 2 ∧ n i / 2 % 2 ^ ℓ = n' i / 2 % 2 ^ ℓ := by
      intro i
      have hi := h i
      rw [pow_succ', Nat.mod_mul, Nat.mod_mul] at hi
      have h1 : n i % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have h2 : n' i % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
    have hd : cubAL_digit n = cubAL_digit n' := by
      funext i
      exact Fin.ext (key i).1
    simp only [cubAL_run, hd]
    exact ih (fun i ↦ (key i).2) _

/-- Reading the digits of `2^a m + r` with `r < 2^a`: first the `a` digits of `r`, then those of
`m`. -/
theorem cubAL_run_shift {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (a ℓ : ℕ)
    (m r : Fin d → ℕ) (hr : ∀ i, r i < 2 ^ a) (s : S) :
    cubAL_run δ (a + ℓ) (fun i ↦ 2 ^ a * m i + r i) s = cubAL_run δ ℓ m (cubAL_run δ a r s) := by
  rw [cubAL_run_add]
  have h1 : (fun i ↦ (2 ^ a * m i + r i) / 2 ^ a) = m := by
    funext i
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (hr i), add_zero]
  have h2 : cubAL_run δ a (fun i ↦ 2 ^ a * m i + r i) s = cubAL_run δ a r s := by
    apply cubAL_run_congr
    intro i
    rw [Nat.mul_add_mod]
  rw [h1, h2]

/-- A word length that contains the binary expansions of all indices of `n`. -/
def cubAL_len {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  ∑ i, n i

/-- The word length `cubAL_len n` contains the binary expansions of all indices of `n`. -/
theorem cubAL_lt_two_pow_len {d : ℕ} (n : Fin d → ℕ) (i : Fin d) : n i < 2 ^ cubAL_len n :=
  lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (Finset.mem_univ i)))

/-- The array computed by a state: `n ↦ out (run (len n) n s)`. -/
def cubAL_stateFun {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s : S) :
    (Fin d → ℕ) → R :=
  fun n ↦ sys.out (cubAL_run sys.trans (cubAL_len n) n s)

/-- If the system started at `s₀` produces `f`, then every element `n ↦ f(2^e n + r)` of the
binary kernel is the array computed by the state reached after reading the `e` digits of `r`. -/
theorem cubAL_kernel_subset_range {d : ℕ} {S : Type u} {R : Type v}
    (sys : cubAL_StateSys d S R) (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    cubAL_kernel f ⊆ Set.range (cubAL_stateFun sys) := by
  rintro k ⟨e, r, hr, rfl⟩
  refine ⟨cubAL_run sys.trans e r s₀, ?_⟩
  funext m
  simp only [cubAL_stateFun]
  rw [← cubAL_run_shift sys.trans e (cubAL_len m) m r hr s₀]
  apply hf
  intro i
  have h1 := hr i
  have h2 := cubAL_lt_two_pow_len m i
  have h3 : 2 ^ e * m i + r i < 2 ^ e * (m i + 1) := by nlinarith
  calc 2 ^ e * m i + r i < 2 ^ e * (m i + 1) := h3
    _ ≤ 2 ^ e * 2 ^ cubAL_len m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (e + cubAL_len m) := (pow_add _ _ _).symm

/-- A finite transition system that produces `f` gives `f` a finite binary kernel (paper,
tex 2456-2457). -/
theorem cubAL_isAuto_of_gen {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    cubAL_IsAuto f :=
  (Set.finite_range _).subset (cubAL_kernel_subset_range sys s₀ hf)

/-- The binary kernel has at most as many elements as a finite system that produces `f` has
states. -/
theorem cubAL_kernel_ncard_le {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    (cubAL_kernel f).ncard ≤ Nat.card S :=
  by
    refine le_trans (Set.ncard_le_ncard (cubAL_kernel_subset_range sys s₀ hf)
      (Set.finite_range _)) ?_
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (Set.ncard_univ S).le

/-- The kernel transition system of `f`: the elements of the binary kernel are the states, the
section `Λ_ε` is the transition labelled `ε`, and `g ↦ g 0` is the output (paper,
tex 2448-2451). -/
def cubAL_kernelSys {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) :
    cubAL_StateSys d (cubAL_kernel f) R where
  trans ε g := ⟨cubAL_section ε g.1, cubAL_section_mem_kernel ε g.2⟩
  out g := g.1 0

/-- Running the kernel system for `ℓ` digits of `n` from the state `g` reaches the section
`m ↦ g(2^ℓ m + (n mod 2^ℓ))`. -/
theorem cubAL_kernelSys_run {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) (ℓ : ℕ)
    (n : Fin d → ℕ) (g : cubAL_kernel f) :
    (cubAL_run (cubAL_kernelSys f).trans ℓ n g).1 =
      fun m ↦ g.1 (fun i ↦ 2 ^ ℓ * m i + n i % 2 ^ ℓ) := by
  induction ℓ generalizing n g with
  | zero =>
    funext m
    simp [cubAL_run, Nat.mod_one]
  | succ ℓ ih =>
    rw [cubAL_run, ih]
    funext m
    simp only [cubAL_kernelSys, cubAL_section, cubAL_half, cubAL_digit]
    refine congrArg g.1 (funext fun i ↦ ?_)
    rw [pow_succ', Nat.mod_mul]
    ring

/-- The kernel system started at any kernel element `g` produces `g`. -/
theorem cubAL_kernelSys_gen {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) (g : cubAL_kernel f) :
    cubAL_Gen (cubAL_kernelSys f) g g.1 := by
  intro ℓ n hn
  change (cubAL_run (cubAL_kernelSys f).trans ℓ n g).1 0 = g.1 n
  rw [cubAL_kernelSys_run]
  refine congrArg g.1 (funext fun i ↦ ?_)
  simp [Nat.mod_eq_of_lt (hn i)]

/-- The kernel system is padding-invariant: `(Λ_0 g)(0) = g(0)` (paper, tex 2452-2453). -/
theorem cubAL_kernelSys_padInv {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) :
    cubAL_PadInv (cubAL_kernelSys f) := by
  intro g
  simp only [cubAL_kernelSys, cubAL_section]
  refine congrArg g.1 (funext fun i ↦ ?_)
  simp

/-- The finite-kernel criterion (paper, tex 2448-2457): `f` has a finite binary kernel if and
only if some finite, zero-digit padding-invariant transition system with output, reading
simultaneous binary digits least significant first, produces `f` for every sufficient common
word length. -/
theorem cubAL_isAuto_iff_sys {d : ℕ} {R : Type v} (f : (Fin d → ℕ) → R) :
    cubAL_IsAuto f ↔ ∃ (S : Type v) (_ : Finite S) (sys : cubAL_StateSys d S R) (s₀ : S),
      cubAL_PadInv sys ∧ cubAL_Gen sys s₀ f := by
  constructor
  · intro hf
    have : Finite (cubAL_kernel f) := hf.to_subtype
    exact ⟨cubAL_kernel f, inferInstance, cubAL_kernelSys f, ⟨f, cubAL_self_mem_kernel f⟩,
      cubAL_kernelSys_padInv f, cubAL_kernelSys_gen f _⟩
  · rintro ⟨S, hS, sys, s₀, -, hgen⟩
    exact cubAL_isAuto_of_gen sys s₀ hgen

end Ising3D
