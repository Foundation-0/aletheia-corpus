import Ising.PaperII.Automata.Carries.Main

/-!
# Recognizable relations with finite fibres: the linear bound (pumping)

Stage ExAD, part 4: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`,
tex 4128, the generic statement "a synchronized binary recognizable relation in two nonnegative
indices with finite fibers over the first index must have a bound `n ≤ C (m + 1)`".

Index `0` of an array on `ℕ^2` is the paper's first index `m`, index `1` the second index `n`.
A relation is given as `{z | f z ∈ A}` for an array `f : ℕ^2 → R` and a set `A` of accepted
outputs; it is recognizable when `f` has a finite binary kernel (`cubAL_IsAuto f`, equivalently a
finite transition system reading the paired binary digits least significant digit first produces
`f`, `cubAL_isAuto_iff_sys`).

* `exAD_fibre_lt`: explicit bound `n < 2^N (m + 1)`, `N` the number of kernel elements. The proof
  is the pumping argument of the paper, read on binary sections: after the digits of `m` are
  exhausted, `N` further digits of `n` repeat a kernel element, and the repeated block maps the
  finite fibre of that element into itself by a strictly increasing map.
* `exAD_fibre_sys_lt`: the same with the number of states of a finite system producing `f`.
* `exAD_finite_fibre`: the support form used later (`f z ≠ 0`), with some constant `C`.
* `exAD_not_isAuto_of_unbounded`: finite fibres and unbounded ratio exclude a finite kernel;
  `exAD_not_isAuto_of_map`: the same through a map of the outputs (reduction modulo two).
* `exAD_runMsd`, `exAD_GenMsd`, `exAD_isAuto_of_genMsd`: a finite automaton reading the padded
  binary words most significant digit first also gives a finite binary kernel (reversal of the
  language), so the bound holds for that reading of "recognizable" as well
  (`exAD_fibre_msd`).
-/

set_option autoImplicit false

namespace Ising3D

universe u v

/-! ### The explicit bound -/

/-- Affine substitution on pairs: `2^e (a, b) + (c, d) = (2^e a + c, 2^e b + d)`. -/
theorem exAD_fib_vec (e a b c d : ℕ) :
    (fun t : Fin 2 ↦ 2 ^ e * ![a, b] t + ![c, d] t) = ![2 ^ e * a + c, 2 ^ e * b + d] := by
  funext t
  fin_cases t <;> rfl

/-- The binary length `ℓ` of `m` satisfies `2^ℓ ≤ 2 (m + 1)`. -/
theorem exAD_fib_two_pow_size_le (m : ℕ) : 2 ^ Nat.size m ≤ 2 * (m + 1) := by
  rcases Nat.eq_zero_or_pos (Nat.size m) with h | h
  · rw [h]
    omega
  · obtain ⟨p, hp⟩ : ∃ p, Nat.size m = p + 1 := ⟨Nat.size m - 1, by omega⟩
    have h1 : 2 ^ p ≤ m := Nat.lt_size.mp (by omega)
    rw [hp, pow_succ]
    omega

/-- A finite set of natural numbers which is mapped into itself by a map `φ` with `k < φ(k)` for
every `k ≥ 1` has no positive element. -/
theorem exAD_fib_no_pos (F : Set ℕ) (hF : F.Finite) (φ : ℕ → ℕ) (hφ : ∀ k ∈ F, φ k ∈ F)
    (hlt : ∀ k, 1 ≤ k → k < φ k) (k : ℕ) (hk : k ∈ F) : k = 0 := by
  by_contra hk0
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image F id hF ⟨k, hk⟩
  have h1 : 1 ≤ M := le_trans (Nat.one_le_iff_ne_zero.mpr hk0) (hmax k hk)
  have h2 : φ M ≤ M := hmax (φ M) (hφ M hM)
  have h3 := hlt M h1
  omega

/-- The fibre over `0` of a kernel element is finite: if every fibre `{n : f(m, n) ∈ A}` is
finite and `g(m, n) = f(2^e m + r_0, 2^e n + r_1)` is an element of the binary kernel of `f`,
then `{k : g(0, k) ∈ A}` is finite (it embeds into the fibre of `f` over `r_0`). -/
theorem exAD_fib_finite {R : Type v} (f : (Fin 2 → ℕ) → R) (A : Set R)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) {g : (Fin 2 → ℕ) → R}
    (hg : g ∈ cubAL_kernel f) : {k : ℕ | g ![0, k] ∈ A}.Finite := by
  obtain ⟨e, r, -, rfl⟩ := hg
  refine Set.Finite.of_injOn (f := fun k ↦ 2 ^ e * k + r 1) ?_ ?_ (hfib (r 0))
  · intro k hk
    have h : (fun i ↦ 2 ^ e * ![0, k] i + r i) = ![r 0, 2 ^ e * k + r 1] := by
      funext t
      fin_cases t <;> simp
    have hk2 : f (fun i ↦ 2 ^ e * ![0, k] i + r i) ∈ A := hk
    rw [h] at hk2
    exact hk2
  · intro a _ b _ hab
    have h2 : 0 < 2 ^ e := by positivity
    have h3 : 2 ^ e * a = 2 ^ e * b := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_left h2 h3

/-- Pumping step. Write `g_i(z) = g(2^i z + (0, k mod 2^i))`. If `g_i = g_j` for some
`i < j` with `2^i ≤ k`, and the fibre `{q : g_i(0, q) ∈ A}` is finite, then `g(0, k) ∉ A`:
otherwise `q ↦ 2^(j-i) q + ρ` would map this fibre, which contains `⌊k / 2^i⌋ ≥ 1`, into
itself. -/
theorem exAD_fib_pump {R : Type v} (g : (Fin 2 → ℕ) → R) (A : Set R) (k i j : ℕ) (hij : i < j)
    (hik : 2 ^ i ≤ k)
    (heq : (fun z : Fin 2 → ℕ ↦ g (fun t ↦ 2 ^ i * z t + ![0, k % 2 ^ i] t)) =
      fun z : Fin 2 → ℕ ↦ g (fun t ↦ 2 ^ j * z t + ![0, k % 2 ^ j] t))
    (hfin : {q : ℕ | g ![0, 2 ^ i * q + k % 2 ^ i] ∈ A}.Finite) (hk : g ![0, k] ∈ A) :
    False := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hstep : ∀ q : ℕ, g ![0, 2 ^ i * (2 ^ (d + 1) * q + k / 2 ^ i % 2 ^ (d + 1)) + k % 2 ^ i] =
      g ![0, 2 ^ i * q + k % 2 ^ i] := by
    intro q
    have h1 := congrFun heq ![0, q]
    simp only [exAD_fib_vec, mul_zero, add_zero] at h1
    have h2 : 2 ^ (i + d + 1) = 2 ^ i * 2 ^ (d + 1) := by rw [add_assoc, pow_add]
    have h3 : 2 ^ i * (2 ^ (d + 1) * q + k / 2 ^ i % 2 ^ (d + 1)) + k % 2 ^ i =
        2 ^ (i + d + 1) * q + k % 2 ^ (i + d + 1) := by
      rw [h2, Nat.mod_mul]
      ring
    rw [h1, h3]
  have hpow : 2 ≤ 2 ^ (d + 1) := by
    have := Nat.one_le_two_pow (n := d)
    rw [pow_succ]
    omega
  have h0 := exAD_fib_no_pos _ hfin (fun q ↦ 2 ^ (d + 1) * q + k / 2 ^ i % 2 ^ (d + 1))
    (fun q hq ↦ by
      have hk2 : g ![0, 2 ^ i * q + k % 2 ^ i] ∈ A := hq
      rw [← hstep q] at hk2
      exact hk2)
    (fun q hq ↦ by
      have := Nat.mul_le_mul_right q hpow
      omega)
    (k / 2 ^ i) (by
      show g ![0, 2 ^ i * (k / 2 ^ i) + k % 2 ^ i] ∈ A
      rw [Nat.div_add_mod]
      exact hk)
  have h1 : 0 < k / 2 ^ i := Nat.div_pos hik (by positivity)
  omega

/-- Pumping bound. Let `g : ℕ^2 → R` have a finite binary kernel with `N` elements, and let
every kernel element `h` have a finite fibre `{k : h(0, k) ∈ A}`. Then `g(0, k) ∈ A` implies
that the binary length of `k` is less than `N`. -/
theorem exAD_fib_size_lt {R : Type v} (g : (Fin 2 → ℕ) → R) (hg : cubAL_IsAuto g) (A : Set R)
    (hfin : ∀ h ∈ cubAL_kernel g, {k : ℕ | h ![0, k] ∈ A}.Finite) (k : ℕ) (hk : g ![0, k] ∈ A) :
    Nat.size k < (cubAL_kernel g).ncard := by
  by_contra hcon
  push Not at hcon
  have hmem : ∀ i : ℕ, (fun z : Fin 2 → ℕ ↦ g (fun t ↦ 2 ^ i * z t + ![0, k % 2 ^ i] t)) ∈
      cubAL_kernel g := by
    intro i
    refine ⟨i, ![0, k % 2 ^ i], fun t ↦ ?_, rfl⟩
    have h1 : 0 < 2 ^ i := by positivity
    have h2 : k % 2 ^ i < 2 ^ i := Nat.mod_lt _ h1
    fin_cases t
    · exact h1
    · exact h2
  have key : ∀ i j : ℕ, i < j → j < Nat.size k + 1 →
      (fun z : Fin 2 → ℕ ↦ g (fun t ↦ 2 ^ i * z t + ![0, k % 2 ^ i] t)) =
        (fun z : Fin 2 → ℕ ↦ g (fun t ↦ 2 ^ j * z t + ![0, k % 2 ^ j] t)) → False := by
    intro i j hij hj heq
    have hik : 2 ^ i ≤ k := Nat.lt_size.mp (by omega)
    refine exAD_fib_pump g A k i j hij hik heq ?_ hk
    have h := hfin _ (hmem i)
    simp only [exAD_fib_vec, mul_zero, add_zero] at h
    exact h
  have hcard : hg.toFinset.card < (Finset.range (Nat.size k + 1)).card := by
    rw [Finset.card_range, ← Set.ncard_eq_toFinset_card _ hg]
    omega
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun (i : ℕ) (z : Fin 2 → ℕ) ↦ g (fun t ↦ 2 ^ i * z t + ![0, k % 2 ^ i] t))
    (fun i _ ↦ hg.mem_toFinset.mpr (hmem i))
  rw [Finset.mem_range] at hx hy
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · exact key x y h hy heq
  · exact key y x h hx heq.symm

/-- Finite fibres force a linear bound, explicit form (paper, tex 4128). Let `f : ℕ^2 → R` have a
finite binary kernel with `N` elements and let `A` be a set of outputs such that every fibre
`{n : f(m, n) ∈ A}` over the first index is finite. Then `f(m, n) ∈ A` implies
`n < 2^N (m + 1)`. -/
theorem exAD_fibre_lt {R : Type v} (f : (Fin 2 → ℕ) → R) (hf : cubAL_IsAuto f) (A : Set R)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) (z : Fin 2 → ℕ) (hz : f z ∈ A) :
    z 1 < 2 ^ (cubAL_kernel f).ncard * (z 0 + 1) := by
  have hN : 0 < (cubAL_kernel f).ncard := (Set.ncard_pos hf).mpr ⟨f, cubAL_self_mem_kernel f⟩
  have hgmem : (fun y : Fin 2 → ℕ ↦ f (fun t ↦ 2 ^ Nat.size (z 0) * y t +
      ![z 0, z 1 % 2 ^ Nat.size (z 0)] t)) ∈ cubAL_kernel f := by
    refine ⟨Nat.size (z 0), _, fun t ↦ ?_, rfl⟩
    have h1 : z 0 < 2 ^ Nat.size (z 0) := Nat.lt_size_self _
    have h2 : z 1 % 2 ^ Nat.size (z 0) < 2 ^ Nat.size (z 0) := Nat.mod_lt _ (by positivity)
    fin_cases t
    · exact h1
    · exact h2
  have hzeq : (fun t ↦ 2 ^ Nat.size (z 0) * ![0, z 1 / 2 ^ Nat.size (z 0)] t +
      ![z 0, z 1 % 2 ^ Nat.size (z 0)] t) = z := by
    funext t
    fin_cases t
    · simp
    · exact Nat.div_add_mod _ _
  have hsize := exAD_fib_size_lt _ (cubAL_isAuto_of_mem_kernel hf hgmem) A
    (fun h hh ↦ exAD_fib_finite f A hfib (cubAL_kernel_subset hgmem hh))
    (z 1 / 2 ^ Nat.size (z 0)) (by
      show f _ ∈ A
      rw [hzeq]
      exact hz)
  have hle := Set.ncard_le_ncard (cubAL_kernel_subset hgmem) hf
  have h1 : z 1 / 2 ^ Nat.size (z 0) < 2 ^ ((cubAL_kernel f).ncard - 1) :=
    Nat.size_le.mp (by omega)
  have h2 := exAD_fib_two_pow_size_le (z 0)
  have h3 : z 1 < 2 ^ Nat.size (z 0) * (z 1 / 2 ^ Nat.size (z 0) + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h4 : 2 ^ (cubAL_kernel f).ncard = 2 * 2 ^ ((cubAL_kernel f).ncard - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc z 1 < 2 ^ Nat.size (z 0) * (z 1 / 2 ^ Nat.size (z 0) + 1) := h3
    _ ≤ 2 ^ Nat.size (z 0) * 2 ^ ((cubAL_kernel f).ncard - 1) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 * (z 0 + 1) * 2 ^ ((cubAL_kernel f).ncard - 1) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (cubAL_kernel f).ncard * (z 0 + 1) := by
      rw [h4]
      ring

/-- Finite fibres force a linear bound, system form: if a system with finitely many states,
reading the paired binary digits least significant digit first, produces `f`, and every fibre
`{n : f(m, n) ∈ A}` is finite, then `f(m, n) ∈ A` implies `n < 2^{|S|} (m + 1)`. -/
theorem exAD_fibre_sys_lt {R : Type v} {S : Type u} [Finite S] (sys : cubAL_StateSys 2 S R)
    (s₀ : S) {f : (Fin 2 → ℕ) → R} (hgen : cubAL_Gen sys s₀ f) (A : Set R)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) (z : Fin 2 → ℕ) (hz : f z ∈ A) :
    z 1 < 2 ^ Nat.card S * (z 0 + 1) := by
  have h := exAD_fibre_lt f (cubAL_isAuto_of_gen sys s₀ hgen) A hfib z hz
  have hle := cubAL_kernel_ncard_le sys s₀ hgen
  exact lt_of_lt_of_le h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hle))

/-- Finite fibres force a linear bound (paper, tex 4128; plan name `exAD_finite_fibre`): if
`f : ℕ^2 → R` has a finite binary kernel and its support `{(m, n) : f(m, n) ≠ 0}` has finite
fibres over the first index, then there is `C` with `n ≤ C (m + 1)` on the support. -/
theorem exAD_finite_fibre {R : Type v} [Zero R] (f : (Fin 2 → ℕ) → R) (hf : cubAL_IsAuto f)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ≠ 0}.Finite) :
    ∃ C : ℕ, ∀ z : Fin 2 → ℕ, f z ≠ 0 → z 1 ≤ C * (z 0 + 1) := by
  exact ⟨2 ^ (cubAL_kernel f).ncard, fun z hz ↦ (exAD_fibre_lt f hf {r | r ≠ 0} hfib z hz).le⟩

/-- The contrapositive used for non-automaticity (paper, tex 4128): an array on `ℕ^2` whose
support has finite fibres over the first index and unbounded ratio `n / (m + 1)` has no finite
binary kernel. -/
theorem exAD_not_isAuto_of_unbounded {R : Type v} [Zero R] (f : (Fin 2 → ℕ) → R)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ≠ 0}.Finite)
    (hunb : ∀ C : ℕ, ∃ z : Fin 2 → ℕ, f z ≠ 0 ∧ C * (z 0 + 1) < z 1) : ¬ cubAL_IsAuto f := by
  intro hf
  obtain ⟨C, hC⟩ := exAD_finite_fibre f hf hfib
  obtain ⟨z, hz, hlt⟩ := hunb C
  exact absurd (hC z hz) (not_le.mpr hlt)

/-- Non-automaticity through a map of the outputs (paper, tex 4128, last sentence: a reduction
of the outputs, such as reduction modulo two, that is not automatic excludes automaticity
before the reduction): if `φ ∘ f` has a support with finite fibres over the first index and
unbounded ratio `n / (m + 1)`, then `f` has no finite binary kernel. -/
theorem exAD_not_isAuto_of_map {R : Type v} {T : Type u} [Zero T] (φ : R → T)
    (f : (Fin 2 → ℕ) → R) (hfib : ∀ m : ℕ, {n : ℕ | φ (f ![m, n]) ≠ 0}.Finite)
    (hunb : ∀ C : ℕ, ∃ z : Fin 2 → ℕ, φ (f z) ≠ 0 ∧ C * (z 0 + 1) < z 1) : ¬ cubAL_IsAuto f :=
  fun hf ↦ exAD_not_isAuto_of_unbounded (fun z ↦ φ (f z)) hfib hunb (cubAL_isAuto_comp φ hf)

/-! ### Automata reading the most significant digit first -/

/-- Reading the `ℓ` least significant simultaneous binary digits of `n` most significant digit
first: the padded binary word of length `ℓ` is read from its leading digit vector (possibly
zero padding) down to the least significant one. -/
def exAD_runMsd {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) : ℕ → (Fin d → ℕ) → S → S
  | 0, _, s => s
  | ℓ + 1, n, s => δ (cubAL_digit n) (exAD_runMsd δ ℓ (cubAL_half n) s)

/-- The system `sys` started at `s` recognizes `f` on padded binary words read most significant
digit first: for every word length `ℓ` containing the binary expansions of the indices, the
output after reading the padded word of `n` is `f n` (leading zero digits are allowed). -/
def exAD_GenMsd {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s : S)
    (f : (Fin d → ℕ) → R) : Prop :=
  ∀ ℓ : ℕ, ∀ n : Fin d → ℕ, (∀ i, n i < 2 ^ ℓ) → sys.out (exAD_runMsd sys.trans ℓ n s) = f n

/-- Reading a word of digit vectors with its last letter split off: reading `w_0 ⋯ w_ℓ` is
reading `w_0 ⋯ w_{ℓ-1}` and then applying the transition labelled `w_ℓ`. -/
theorem exAD_fib_runWord_last {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) {ℓ : ℕ}
    (w : Fin (ℓ + 1) → Fin d → Fin 2) (s : S) :
    cubAM_runWord δ w s =
      δ (w (Fin.last ℓ)) (cubAM_runWord δ (fun t : Fin ℓ ↦ w t.castSucc) s) := by
  induction ℓ generalizing s with
  | zero => rfl
  | succ ℓ ih =>
    change cubAM_runWord δ (fun t : Fin (ℓ + 1) ↦ w t.succ) (δ (w 0) s) =
      δ (w (Fin.last (ℓ + 1)))
        (cubAM_runWord δ (fun t : Fin ℓ ↦ w t.castSucc.succ) (δ (w 0) s))
    rw [ih]
    rfl

/-- Reading most significant digit first is reading the reversed word of digit vectors
(`cubAM_word ℓ n` lists the digit vectors least significant first). -/
theorem exAD_runMsd_eq_runWord {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (ℓ : ℕ)
    (n : Fin d → ℕ) (s : S) :
    exAD_runMsd δ ℓ n s = cubAM_runWord δ (fun t : Fin ℓ ↦ cubAM_word ℓ n (Fin.rev t)) s := by
  induction ℓ generalizing n s with
  | zero => rfl
  | succ ℓ ih =>
    rw [exAD_fib_runWord_last, Fin.rev_last, cubAM_word_succ_zero, exAD_runMsd, ih]
    congr 2
    funext t
    rw [Fin.rev_castSucc, cubAM_word_succ_succ]

/-- Reading the padded word of `2^e m + r` (`r < 2^e`) most significant digit first: first the
`ℓ` digits of `m`, then the `e` digits of `r`. -/
theorem exAD_runMsd_shift {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (e ℓ : ℕ)
    (m r : Fin d → ℕ) (hr : ∀ i, r i < 2 ^ e) (s : S) :
    exAD_runMsd δ (e + ℓ) (fun i ↦ 2 ^ e * m i + r i) s =
      exAD_runMsd δ e r (exAD_runMsd δ ℓ m s) := by
  induction e generalizing r with
  | zero =>
    have h : (fun i ↦ 2 ^ 0 * m i + r i) = m := by
      funext i
      have := hr i
      simp only [pow_zero, Nat.lt_one_iff] at this
      simp [this]
    rw [h, zero_add]
    rfl
  | succ e ih =>
    have hd : cubAL_digit (fun i ↦ 2 ^ (e + 1) * m i + r i) = cubAL_digit r := by
      funext i
      apply Fin.ext
      simp only [cubAL_digit, pow_succ', mul_assoc]
      omega
    have hh : cubAL_half (fun i ↦ 2 ^ (e + 1) * m i + r i) =
        fun i ↦ 2 ^ e * m i + cubAL_half r i := by
      funext i
      simp only [cubAL_half, pow_succ', mul_assoc]
      omega
    have hr2 : ∀ i, cubAL_half r i < 2 ^ e := by
      intro i
      have := hr i
      simp only [cubAL_half]
      rw [pow_succ] at this
      omega
    rw [show e + 1 + ℓ = (e + ℓ) + 1 by omega, exAD_runMsd, hd, hh, ih (cubAL_half r) hr2,
      exAD_runMsd]

/-- Reversal: a finite automaton recognizing `f` on padded binary words read most significant
digit first gives `f` a finite binary kernel (every kernel element `n ↦ f(2^e n + r)` is
determined by the map `s ↦ run_e(r, s)` of the finite state set into itself). -/
theorem exAD_isAuto_of_genMsd {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) {f : (Fin d → ℕ) → R} (hf : exAD_GenMsd sys s₀ f) :
    cubAL_IsAuto f := by
  have hsub : cubAL_kernel f ⊆ Set.range (fun φ : S → S ↦ fun m : Fin d → ℕ ↦
      sys.out (φ (exAD_runMsd sys.trans (cubAL_len m) m s₀))) := by
    rintro k ⟨e, r, hr, rfl⟩
    refine ⟨exAD_runMsd sys.trans e r, ?_⟩
    funext m
    simp only
    rw [← exAD_runMsd_shift sys.trans e (cubAL_len m) m r hr s₀]
    apply hf
    intro i
    have h1 := hr i
    have h2 := cubAL_lt_two_pow_len m i
    have h3 : 2 ^ e * m i + r i < 2 ^ e * (m i + 1) := by nlinarith
    calc 2 ^ e * m i + r i < 2 ^ e * (m i + 1) := h3
      _ ≤ 2 ^ e * 2 ^ cubAL_len m := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (e + cubAL_len m) := (pow_add _ _ _).symm
  exact (Set.finite_range _).subset hsub

/-- Finite fibres force a linear bound, for a deterministic finite automaton reading the padded
binary words of the two indices most significant digit first (the automaton used in the
paper's proof, tex 4128): if it recognizes `f` and every fibre `{n : f(m, n) ∈ A}` is finite,
then there is `C` with `n ≤ C (m + 1)` whenever `f(m, n) ∈ A`. -/
theorem exAD_fibre_msd {R : Type v} {S : Type u} [Finite S] (sys : cubAL_StateSys 2 S R)
    (s₀ : S) {f : (Fin 2 → ℕ) → R} (hgen : exAD_GenMsd sys s₀ f) (A : Set R)
    (hfib : ∀ m : ℕ, {n : ℕ | f ![m, n] ∈ A}.Finite) :
    ∃ C : ℕ, ∀ z : Fin 2 → ℕ, f z ∈ A → z 1 ≤ C * (z 0 + 1) := by
  exact ⟨2 ^ (cubAL_kernel f).ncard, fun z hz ↦
    (exAD_fibre_lt f (exAD_isAuto_of_genMsd sys s₀ hgen) A hfib z hz).le⟩

end Ising3D
