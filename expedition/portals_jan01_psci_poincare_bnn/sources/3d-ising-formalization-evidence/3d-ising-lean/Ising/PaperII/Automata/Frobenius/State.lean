import Ising.Shared.Foundations.Prelude

/-!
# Stage AP, part 1: finite state equations and their uniqueness (tex 2997-3138)

Generic finite transition systems over `{0,1}` with outputs, as in Section 15 of
`manuscript/cubic_ising_ams.tex` ("Finite state equations and uniqueness") and the first part
of Section 16. No Ising content: the distinguished sequence (in the paper `E_n mod 2^p`) is a
parameter.

* Data: a state type `S`, transitions `δ : Fin 2 → S → S` (`δ b = δ_{p,b}`), outputs
  `c : S → R` (`c = c_p`, with `R = R_p = ZMod (2^p)` in the paper) and a start state.
* `cubAP_section`, `cubAP_kernel`: the binary sections `Λ_b` and the binary kernel `K_2(f)` of
  a sequence `f : ℕ → R` (Definition `mod:def-kernel`, one-dimensional case).
* `cubAP_run`, `cubAP_digitVal`, `cubAP_bits`: reading a digit word least significant digit
  first, the value of a digit word, and the canonical binary expansion.
* `cubAP_stateFun δ c s n = c(δ_{b_{ℓ-1}} ⋯ δ_{b_0} s)` for the binary expansion
  `n = b_0 + 2 b_1 + ⋯`: the state functions `e_{p,s}` of Proposition `mod:prop-state-uniqueness`.
* `cubAP_stateSeries`: the state series `𝓕_{p,s}(z) = Σ e_{p,s}(n) zⁿ`.
* `cubAP_transMat δ b`: the matrix `T_{p,b}` (row `s` has a single one, in column `δ_b(s)`);
  `cubAP_mahlerFactor δ m = T_{p,0} + z^m T_{p,1}` over `R⟦z⟧`; `cubAP_finiteProd δ a` is the
  ordered product `∏_{i<a} (T_{p,0} + z^{2^i} T_{p,1})`.
* `cubAP_digit p j`: the binary digit map `ε_{p,j} : ZMod (2^p) → F₂`; `cubAP_digitSeries`: the
  digit series `B_{p,s,j}(z) ∈ F₂⟦z⟧`.

Final statements: `cubAP_setup_output_zero` (I77, tex 3000-3015),
`cubAP_prop_state_uniqueness` (I78, tex 3017-3068), `cubAP_matrix_mahler` (I79, tex 3070-3096),
`cubAP_digit_system` (I80, tex 3106-3138).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries
open scoped Matrix

section Kernel

variable {R : Type*}

/-- The binary section `(Λ_b f)(n) = f(2n + b)` of a sequence `f : ℕ → R`
(Definition `mod:def-kernel`, tex 2427-2446, case `d = 1`). -/
def cubAP_section (b : Fin 2) (f : ℕ → R) : ℕ → R := fun n ↦ f (2 * n + b)

/-- The binary kernel `K_2(f) = {n ↦ f(2^e n + r) : e ≥ 0, 0 ≤ r < 2^e}` of a sequence
(Definition `mod:def-kernel`, tex 2427-2446, case `d = 1`). -/
def cubAP_kernel (f : ℕ → R) : Set (ℕ → R) :=
  {g | ∃ e r : ℕ, r < 2 ^ e ∧ g = fun n ↦ f (2 ^ e * n + r)}

end Kernel

section Run

variable {S : Type*}

/-- Reading a digit word least significant digit first: `cubAP_run δ [b₀, …, b_{ℓ-1}] s` is
`s^{(ℓ)}`, where `s^{(0)} = s` and `s^{(i+1)} = δ_{b_i}(s^{(i)})` (tex 3049-3053). -/
def cubAP_run (δ : Fin 2 → S → S) : List (Fin 2) → S → S
  | [], s => s
  | b :: l, s => cubAP_run δ l (δ b s)

/-- The value `b₀ + 2 b₁ + ⋯ + 2^{ℓ-1} b_{ℓ-1}` of a digit word read least significant digit
first. -/
def cubAP_digitVal : List (Fin 2) → ℕ
  | [] => 0
  | b :: l => (b : ℕ) + 2 * cubAP_digitVal l

/-- The canonical binary expansion of `n`, least significant digit first, without leading
zeros (empty for `n = 0`). -/
def cubAP_bits (n : ℕ) : List (Fin 2) :=
  if h : n = 0 then [] else ⟨n % 2, Nat.mod_lt _ two_pos⟩ :: cubAP_bits (n / 2)
termination_by n
decreasing_by omega

end Run

section State

variable {S R : Type*}

/-- The state functions `e_{p,s}(n) = c_p(s^{(ℓ)})` of Proposition `mod:prop-state-uniqueness`
(tex 3017-3068): read the binary digits of `n` from `s`, least significant first, and output.
Under `c(δ₀ s) = c(s)` this is the unique solution of the state recursion
(`cubAP_prop_state_uniqueness`). -/
def cubAP_stateFun (δ : Fin 2 → S → S) (c : S → R) (s : S) (n : ℕ) : R :=
  c (cubAP_run δ (cubAP_bits n) s)

/-- The state series `𝓕_{p,s}(z) = Σ_{n ≥ 0} e_{p,s}(n) zⁿ ∈ R⟦z⟧` (tex 3034-3038). -/
noncomputable def cubAP_stateSeries [Semiring R] (δ : Fin 2 → S → S) (c : S → R) (s : S) :
    PowerSeries R :=
  PowerSeries.mk (cubAP_stateFun δ c s)

/-- The transition matrix `T_{p,b}` (tex 3070-3074): the row indexed by `s` has a single entry
one, in the column indexed by `δ_b(s)`, and zeros elsewhere. -/
def cubAP_transMat [DecidableEq S] [Zero R] [One R] (δ : Fin 2 → S → S) (b : Fin 2) :
    Matrix S S R :=
  Matrix.of fun s t ↦ if t = δ b s then 1 else 0

/-- The matrix `T_{p,0} + z^m T_{p,1}` over `R⟦z⟧`; for `m = 1` it is the matrix of the Mahler
system (equation `mod:eq-matrix-mahler`), for `m = 2^i` a factor of the finite product
(equation `mod:eq-finite-product`). -/
noncomputable def cubAP_mahlerFactor [DecidableEq S] [CommSemiring R] (δ : Fin 2 → S → S)
    (m : ℕ) : Matrix S S (PowerSeries R) :=
  cubAP_transMat δ 0 + (PowerSeries.X : PowerSeries R) ^ m • cubAP_transMat δ 1

/-- The ordered product `∏_{i=0}^{a-1} (T_{p,0} + z^{2^i} T_{p,1})`, factors from left to right
in increasing `i`, the empty product being the identity (tex 3080-3088). -/
noncomputable def cubAP_finiteProd [Fintype S] [DecidableEq S] [CommSemiring R]
    (δ : Fin 2 → S → S) (a : ℕ) : Matrix S S (PowerSeries R) :=
  (List.ofFn fun i : Fin a ↦ cubAP_mahlerFactor (R := R) δ (2 ^ (i : ℕ))).prod

end State

section Digit

variable {S : Type*}

/-- The binary digit map `ε_{p,j}(a) = ⌊⟨a⟩_p / 2^j⌋ mod 2 ∈ F₂` (equation `mod:eq-digit-map`,
tex 3106-3118), where `⟨a⟩_p = a.val ∈ {0, …, 2^p - 1}` is the representative of
`a ∈ ZMod (2^p)`. -/
def cubAP_digit (p j : ℕ) (a : ZMod (2 ^ p)) : ZMod 2 :=
  ((a.val / 2 ^ j : ℕ) : ZMod 2)

/-- The digit series `B_{p,s,j}(z) = Σ_{n ≥ 0} ε_{p,j}(e_{p,s}(n)) zⁿ ∈ F₂⟦z⟧`
(equation `mod:eq-state-digit`, tex 3119-3124). -/
noncomputable def cubAP_digitSeries {p : ℕ} (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p))
    (j : ℕ) (s : S) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ cubAP_digit p j (cubAP_stateFun δ c s n)

end Digit

/-! ## Auxiliary lemmas -/

section StHelpers

/-- The canonical binary expansion of `0` is the empty word. -/
theorem cubAP_st_bits_zero : cubAP_bits 0 = [] := by
  rw [cubAP_bits]
  simp

/-- For `n ≠ 0` the canonical binary expansion of `n` is the digit `n mod 2` followed by the
expansion of `⌊n / 2⌋`. -/
theorem cubAP_st_bits_ne_zero (n : ℕ) (hn : n ≠ 0) :
    cubAP_bits n = ⟨n % 2, Nat.mod_lt _ two_pos⟩ :: cubAP_bits (n / 2) := by
  rw [cubAP_bits]
  simp only [hn, ↓reduceDIte]

variable {S R : Type*}

/-- The state function at `0` is the output: `e_s(0) = c(s)`. -/
theorem cubAP_st_stateFun_zero (δ : Fin 2 → S → S) (c : S → R) (s : S) :
    cubAP_stateFun δ c s 0 = c s := by
  simp [cubAP_stateFun, cubAP_st_bits_zero, cubAP_run]

/-- For `n ≠ 0`, `e_s(n) = e_{δ_b s}(⌊n/2⌋)` with `b = n mod 2` (no hypothesis on `c`). -/
theorem cubAP_st_stateFun_ne_zero (δ : Fin 2 → S → S) (c : S → R) (s : S) (n : ℕ)
    (hn : n ≠ 0) :
    cubAP_stateFun δ c s n =
      cubAP_stateFun δ c (δ ⟨n % 2, Nat.mod_lt _ two_pos⟩ s) (n / 2) := by
  simp only [cubAP_stateFun, cubAP_st_bits_ne_zero n hn, cubAP_run]

/-- The state recursion `e_s(2n+b) = e_{δ_b s}(n)`, valid when `c(δ₀ s) = c(s)`. -/
theorem cubAP_st_stateFun_rec (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s)
    (s : S) (n : ℕ) (b : Fin 2) :
    cubAP_stateFun δ c s (2 * n + b) = cubAP_stateFun δ c (δ b s) n := by
  have hb := b.isLt
  by_cases h : 2 * n + (b : ℕ) = 0
  · have hn : n = 0 := by omega
    have hb0 : b = 0 := Fin.ext (by simp; omega)
    subst hn hb0
    simp [cubAP_st_stateFun_zero, h0]
  · rw [cubAP_st_stateFun_ne_zero δ c s _ h]
    have h1 : (⟨(2 * n + b) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b := Fin.ext (by simp; omega)
    have h2 : (2 * n + (b : ℕ)) / 2 = n := by omega
    rw [h1, h2]

/-- Any family `e` with `e_s(0) = c(s)` and `e_s(2n+b) = e_{δ_b s}(n)` is the family of state
functions. -/
theorem cubAP_st_unique (δ : Fin 2 → S → S) (c : S → R) (e : S → ℕ → R)
    (he0 : ∀ s, e s 0 = c s) (hrec : ∀ s n (b : Fin 2), e s (2 * n + b) = e (δ b s) n) :
    e = cubAP_stateFun δ c := by
  funext s n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [he0, cubAP_st_stateFun_zero]
    · rw [cubAP_st_stateFun_ne_zero δ c s n hn]
      have hn2 : n = 2 * (n / 2) + ((⟨n % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) : ℕ) := by
        simp only
        omega
      conv_lhs => rw [hn2]
      rw [hrec]
      exact ih _ (by omega) _

/-- Reading any digit word `l` of value `n` from `s` outputs `e_s(n)`, when `c(δ₀ s) = c(s)`. -/
theorem cubAP_st_stateFun_digitVal (δ : Fin 2 → S → S) (c : S → R)
    (h0 : ∀ s, c (δ 0 s) = c s) (l : List (Fin 2)) (s : S) :
    cubAP_stateFun δ c s (cubAP_digitVal l) = c (cubAP_run δ l s) := by
  induction l generalizing s with
  | nil => simp [cubAP_digitVal, cubAP_run, cubAP_st_stateFun_zero]
  | cons b l ih =>
    rw [cubAP_digitVal, add_comm, cubAP_st_stateFun_rec δ c h0, ih]
    rfl

/-- Every `n < 2^ℓ` is the value of a digit word of length exactly `ℓ`. -/
theorem cubAP_st_exists_word (ℓ : ℕ) :
    ∀ n : ℕ, n < 2 ^ ℓ → ∃ l : List (Fin 2), l.length = ℓ ∧ cubAP_digitVal l = n := by
  induction ℓ with
  | zero =>
    intro n hn
    refine ⟨[], rfl, ?_⟩
    simp only [pow_zero] at hn
    simp [cubAP_digitVal]
    omega
  | succ ℓ ih =>
    intro n hn
    rw [pow_succ] at hn
    obtain ⟨l, hl, hv⟩ := ih (n / 2) (by omega)
    refine ⟨⟨n % 2, Nat.mod_lt _ two_pos⟩ :: l, by simp [hl], ?_⟩
    simp only [cubAP_digitVal, hv]
    omega

/-- The binary kernel of `f` contains `f` itself (`e = 0`, `r = 0`). -/
theorem cubAP_st_mem_kernel_self (f : ℕ → R) : f ∈ cubAP_kernel f :=
  ⟨0, 0, by simp, by funext n; simp⟩

/-- The binary kernel is closed under the sections: the section `b` of `n ↦ f(2^e n + r)` is
`n ↦ f(2^{e+1} n + (2^e b + r))`, with `2^e b + r < 2^{e+1}`. -/
theorem cubAP_st_section_mem_kernel (f : ℕ → R) (g : ℕ → R) (hg : g ∈ cubAP_kernel f)
    (b : Fin 2) : cubAP_section b g ∈ cubAP_kernel f := by
  obtain ⟨e, r, hr, rfl⟩ := hg
  refine ⟨e + 1, 2 ^ e * b + r, ?_, ?_⟩
  · have hb : 2 ^ e * (b : ℕ) ≤ 2 ^ e * 1 := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    omega
  · funext n
    simp only [cubAP_section]
    congr 1
    ring

/-- A state whose representative lies in the binary kernel keeps this property along any run. -/
theorem cubAP_st_run_mem_kernel (δ : Fin 2 → S → S) (f : ℕ → R) (rep : S → ℕ → R)
    (hδ : ∀ s b, rep (δ b s) = cubAP_section b (rep s)) (l : List (Fin 2)) :
    ∀ s, rep s ∈ cubAP_kernel f → rep (cubAP_run δ l s) ∈ cubAP_kernel f := by
  induction l with
  | nil => intro s hs; exact hs
  | cons b l ih =>
    intro s hs
    exact ih (δ b s) (by rw [hδ]; exact cubAP_st_section_mem_kernel f _ hs b)

end StHelpers

section StSeries

variable {S R : Type*} [CommRing R]

/-- Expansion by `p` depends only on the value of `p`: if `p = q` then `φ(z^p) = φ(z^q)`. -/
theorem cubAP_st_expand_eq (p q : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (h : p = q) (φ : R⟦X⟧) :
    expand p hp φ = expand q hq φ := by
  subst h
  rfl

/-- The even coefficients of `G₀(z²) + z G₁(z²)` are those of `G₀`. -/
theorem cubAP_st_coeff_even (G0 G1 : R⟦X⟧) (n : ℕ) :
    coeff (2 * n) (expand 2 two_ne_zero G0 + X * expand 2 two_ne_zero G1) = coeff n G0 := by
  rw [map_add, coeff_expand_mul]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have h : 2 * n = (2 * n - 1) + 1 := by omega
    rw [h, coeff_succ_X_mul, coeff_expand_of_not_dvd _ _ _ (by omega), add_zero]

/-- The odd coefficients of `G₀(z²) + z G₁(z²)` are those of `G₁`. -/
theorem cubAP_st_coeff_odd (G0 G1 : R⟦X⟧) (n : ℕ) :
    coeff (2 * n + 1) (expand 2 two_ne_zero G0 + X * expand 2 two_ne_zero G1) =
      coeff n G1 := by
  rw [map_add, coeff_succ_X_mul, coeff_expand_mul, coeff_expand_of_not_dvd _ _ _ (by omega),
    zero_add]

/-- The coefficients of the state series are the state functions. -/
theorem cubAP_st_coeff_stateSeries (δ : Fin 2 → S → S) (c : S → R) (s : S) (n : ℕ) :
    coeff n (cubAP_stateSeries δ c s) = cubAP_stateFun δ c s n := by
  simp [cubAP_stateSeries, coeff_mk]

/-- The Mahler equations `𝓕_s(z) = 𝓕_{δ₀ s}(z²) + z 𝓕_{δ₁ s}(z²)`, when `c(δ₀ s) = c(s)`. -/
theorem cubAP_st_mahler (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s) (s : S) :
    cubAP_stateSeries δ c s =
      expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 0 s)) +
        X * expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 1 s)) := by
  ext n
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [cubAP_st_coeff_even, cubAP_st_coeff_stateSeries, cubAP_st_coeff_stateSeries]
    simpa using cubAP_st_stateFun_rec δ c h0 s k 0
  · rw [cubAP_st_coeff_odd, cubAP_st_coeff_stateSeries, cubAP_st_coeff_stateSeries]
    simpa using cubAP_st_stateFun_rec δ c h0 s k 1

/-- A family of series with constant terms `c(s)` satisfying the Mahler equations is the family
of state series. -/
theorem cubAP_st_series_unique (δ : Fin 2 → S → S) (c : S → R) (G : S → R⟦X⟧)
    (hG0 : ∀ s, constantCoeff (G s) = c s)
    (hG : ∀ s, G s = expand 2 two_ne_zero (G (δ 0 s)) + X * expand 2 two_ne_zero (G (δ 1 s))) :
    G = cubAP_stateSeries δ c := by
  have he := cubAP_st_unique δ c (fun s n ↦ coeff n (G s))
    (fun s ↦ by simpa using hG0 s)
    (fun s n b ↦ by
      fin_cases b
      · simpa using (congrArg (coeff (2 * n)) (hG s)).trans (cubAP_st_coeff_even _ _ n)
      · simpa using (congrArg (coeff (2 * n + 1)) (hG s)).trans (cubAP_st_coeff_odd _ _ n))
  funext s
  ext n
  rw [cubAP_st_coeff_stateSeries, ← he]

/-- `𝓕_s(z^{2^a}) ≡ c(s) (mod z^{2^a})`. -/
theorem cubAP_st_expand_dvd (δ : Fin 2 → S → S) (c : S → R) (a : ℕ) (s : S) :
    (X : R⟦X⟧) ^ (2 ^ a) ∣
      expand (2 ^ a) (pow_ne_zero a two_ne_zero) (cubAP_stateSeries δ c s) - C (c s) := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_C]
  by_cases hm0 : m = 0
  · subst hm0
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
      ← coeff_zero_eq_constantCoeff_apply, cubAP_st_coeff_stateSeries, cubAP_st_stateFun_zero]
    simp
  · have hnd : ¬ 2 ^ a ∣ m := fun h ↦ hm0 (Nat.eq_zero_of_dvd_of_lt h hm)
    rw [coeff_expand_of_not_dvd _ _ _ hnd]
    simp [hm0]

end StSeries

section StMatrix

variable {S R : Type*} [Fintype S] [DecidableEq S]

/-- The transition matrix acts on columns by `(T_b v)_s = v_{δ_b s}`. -/
theorem cubAP_st_transMat_mulVec [CommSemiring R] (δ : Fin 2 → S → S) (b : Fin 2)
    (v : S → R) (s : S) : (cubAP_transMat δ b *ᵥ v) s = v (δ b s) := by
  simp [cubAP_transMat, Matrix.mulVec, dotProduct]

/-- The matrix `T₀ + z^m T₁` acts on columns by `v ↦ (v_{δ₀ s} + z^m v_{δ₁ s})_s`. -/
theorem cubAP_st_mahlerFactor_mulVec [CommSemiring R] (δ : Fin 2 → S → S) (m : ℕ)
    (v : S → R⟦X⟧) (s : S) :
    (cubAP_mahlerFactor δ m *ᵥ v) s = v (δ 0 s) + X ^ m * v (δ 1 s) := by
  rw [cubAP_mahlerFactor, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cubAP_st_transMat_mulVec, cubAP_st_transMat_mulVec]

/-- The finite product with `a + 1` factors is the product with `a` factors times the factor
`T₀ + z^{2^a} T₁` on the right. -/
theorem cubAP_st_finiteProd_succ [CommSemiring R] (δ : Fin 2 → S → S) (a : ℕ) :
    cubAP_finiteProd (R := R) δ (a + 1) =
      cubAP_finiteProd δ a * cubAP_mahlerFactor δ (2 ^ a) := by
  rw [cubAP_finiteProd, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton]
  rfl

variable [CommRing R]

/-- Unrolling the Mahler system `a` times:
`𝓕(z) = (∏_{i<a} (T₀ + z^{2^i} T₁)) 𝓕(z^{2^a})`, when `c(δ₀ s) = c(s)`. -/
theorem cubAP_st_unroll (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s)
    (a : ℕ) :
    cubAP_stateSeries δ c = cubAP_finiteProd δ a *ᵥ
      fun s ↦ expand (2 ^ a) (pow_ne_zero a two_ne_zero) (cubAP_stateSeries δ c s) := by
  induction a with
  | zero =>
    rw [cubAP_finiteProd, List.ofFn_zero, List.prod_nil, Matrix.one_mulVec]
    funext s
    rw [cubAP_st_expand_eq _ 1 _ one_ne_zero (pow_zero 2), expand_one_apply]
  | succ a ih =>
    rw [cubAP_st_finiteProd_succ, ← Matrix.mulVec_mulVec]
    conv_lhs => rw [ih]
    congr 1
    funext s
    rw [cubAP_st_mahlerFactor_mulVec, cubAP_st_mahler δ c h0 s, map_add, map_mul, expand_X,
      cubAP_st_expand_eq (2 ^ (a + 1)) (2 ^ a * 2) _ (mul_ne_zero (pow_ne_zero a two_ne_zero)
        two_ne_zero) (pow_succ 2 a), expand_mul, cubAP_st_expand_eq (2 ^ (a + 1)) (2 ^ a * 2) _
        (mul_ne_zero (pow_ne_zero a two_ne_zero) two_ne_zero) (pow_succ 2 a), expand_mul]

/-- The finite product congruence `𝓕(z) ≡ (∏_{i<a} (T₀ + z^{2^i} T₁)) c (mod z^{2^a})`,
coefficientwise for `n < 2^a`, when `c(δ₀ s) = c(s)`. -/
theorem cubAP_st_finite_product (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s)
    (a n : ℕ) (hn : n < 2 ^ a) (s : S) :
    coeff n (cubAP_stateSeries δ c s) =
      coeff n ((cubAP_finiteProd δ a *ᵥ fun t ↦ C (c t)) s) := by
  have hd : (X : R⟦X⟧) ^ (2 ^ a) ∣
      cubAP_stateSeries δ c s - (cubAP_finiteProd δ a *ᵥ fun t ↦ C (c t)) s := by
    rw [congrFun (cubAP_st_unroll δ c h0 a) s, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    exact Finset.dvd_sum fun t _ ↦ Dvd.dvd.mul_left (cubAP_st_expand_dvd δ c a t) _
  rw [X_pow_dvd_iff] at hd
  have h := hd n hn
  rwa [map_sub, sub_eq_zero] at h

end StMatrix

section StDigit

variable {S : Type*}

/-- The digit series `B_{p,s,j}` is the state series of the system with outputs `ε_{p,j} ∘ c`. -/
theorem cubAP_st_digitSeries_eq {p : ℕ} (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p)) (j : ℕ) :
    cubAP_digitSeries δ c j = cubAP_stateSeries δ (fun t ↦ cubAP_digit p j (c t)) := rfl

/-- Over `F₂`, expansion by `2` is squaring: `f(z²) = f(z)²`. -/
theorem cubAP_st_expand_two (f : PowerSeries (ZMod 2)) : expand 2 two_ne_zero f = f ^ 2 := by
  rw [cubAP_st_expand_eq 2 (Fintype.card (ZMod 2)) two_ne_zero Fintype.card_ne_zero
    (ZMod.card 2).symm, FiniteField.PowerSeries.expand_card, ZMod.card]

end StDigit

/-! ## Final statements -/

/-- **Setup of Section 15 (I77, tex 3000-3015), equation `mod:eq-output-zero`.**
Let a transition system `(S, δ, c, s₀)` with outputs in `R` represent binary sections of a
distinguished sequence `f`: a map `rep : S → (ℕ → R)` with `rep s₀ = f`,
`rep (δ_b s) = Λ_b (rep s)` and `c(s) = (rep s)(0)`. Then
* every state reachable from `s₀` represents an element of the binary kernel `K_2(f)`;
* `c(δ₀ s) = c(s)` for every state `s`.
Conversely the kernel itself, with `Λ_b` as transitions and evaluation at `0` as output, is such
a system (`f ∈ K_2(f)` and `K_2(f)` is closed under the sections). -/
theorem cubAP_setup_output_zero {S R : Type*} (δ : Fin 2 → S → S) (c : S → R) (s₀ : S)
    (f : ℕ → R) (rep : S → ℕ → R) (hstart : rep s₀ = f)
    (hδ : ∀ s b, rep (δ b s) = cubAP_section b (rep s)) (hc : ∀ s, c s = rep s 0) :
    (∀ l : List (Fin 2), rep (cubAP_run δ l s₀) ∈ cubAP_kernel f) ∧
    (∀ s, c (δ 0 s) = c s) ∧
    (f ∈ cubAP_kernel f ∧ ∀ g ∈ cubAP_kernel f, ∀ b, cubAP_section b g ∈ cubAP_kernel f) := by
  refine ⟨fun l ↦ cubAP_st_run_mem_kernel δ f rep hδ l s₀ ?_, fun s ↦ ?_,
    cubAP_st_mem_kernel_self f, fun g hg b ↦ cubAP_st_section_mem_kernel f g hg b⟩
  · rw [hstart]
    exact cubAP_st_mem_kernel_self f
  · rw [hc, hc, hδ]
    simp [cubAP_section]

/-- **Proposition `mod:prop-state-uniqueness` (I78, tex 3017-3068).** Let `δ : Fin 2 → S → S`
and `c : S → R` satisfy `c(δ₀ s) = c(s)` (equation `mod:eq-output-zero`). Then:
1. there is a unique family `e_s : ℕ → R` with `e_s(0) = c(s)` and `e_s(2n+b) = e_{δ_b s}(n)`
   (equation `mod:eq-state-recursion`);
2. it is `cubAP_stateFun δ c`, and for every digit word `b₀ ⋯ b_{ℓ-1}` (any length, zero digits
   appended allowed) of value `n`, `e_s(n) = c(s^{(ℓ)})`; every `n < 2^ℓ` has such a word of
   length exactly `ℓ`;
3. the distinguished sequence is the sequence computed by the system: if reading the binary
   digits of every `n` from `s₀` outputs `f(n)`, or if `s₀` represents `f` through binary
   sections, then `e_{s₀} = f` (in the paper `f(n) = E_n mod 2^p`);
4. the state series satisfy the Mahler equations
   `𝓕_s(z) = 𝓕_{δ₀ s}(z²) + z 𝓕_{δ₁ s}(z²)` (equation `mod:eq-mahler`), and any family of
   series with constant terms `c(s)` satisfying these equations is the family `𝓕_s`.
Finiteness of `S` is not needed. -/
theorem cubAP_prop_state_uniqueness {S R : Type*} [CommRing R] (δ : Fin 2 → S → S)
    (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s) :
    (∃! e : S → ℕ → R, (∀ s, e s 0 = c s) ∧
        ∀ s n (b : Fin 2), e s (2 * n + b) = e (δ b s) n) ∧
    ((∀ s, cubAP_stateFun δ c s 0 = c s) ∧
      (∀ s n (b : Fin 2), cubAP_stateFun δ c s (2 * n + b) = cubAP_stateFun δ c (δ b s) n) ∧
      (∀ (l : List (Fin 2)) s, cubAP_stateFun δ c s (cubAP_digitVal l) = c (cubAP_run δ l s)) ∧
      (∀ n ℓ : ℕ, n < 2 ^ ℓ → ∃ l : List (Fin 2), l.length = ℓ ∧ cubAP_digitVal l = n)) ∧
    (∀ (s₀ : S) (f : ℕ → R),
      ((∀ n, c (cubAP_run δ (cubAP_bits n) s₀) = f n) → cubAP_stateFun δ c s₀ = f) ∧
      (∀ rep : S → ℕ → R, rep s₀ = f → (∀ s b, rep (δ b s) = cubAP_section b (rep s)) →
        (∀ s, c s = rep s 0) → cubAP_stateFun δ c s₀ = f)) ∧
    ((∀ s, cubAP_stateSeries δ c s =
        expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 0 s)) +
          X * expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 1 s))) ∧
      ∀ G : S → PowerSeries R, (∀ s, constantCoeff (G s) = c s) →
        (∀ s, G s = expand 2 two_ne_zero (G (δ 0 s)) + X * expand 2 two_ne_zero (G (δ 1 s))) →
        G = cubAP_stateSeries δ c) := by
  refine ⟨⟨cubAP_stateFun δ c, ⟨cubAP_st_stateFun_zero δ c, cubAP_st_stateFun_rec δ c h0⟩,
      fun e he ↦ cubAP_st_unique δ c e he.1 he.2⟩,
    ⟨cubAP_st_stateFun_zero δ c, cubAP_st_stateFun_rec δ c h0,
      cubAP_st_stateFun_digitVal δ c h0, fun n ℓ hn ↦ cubAP_st_exists_word ℓ n hn⟩,
    fun s₀ f ↦ ⟨fun hf ↦ funext hf, fun rep hstart hδ hc ↦ ?_⟩,
    cubAP_st_mahler δ c h0, cubAP_st_series_unique δ c⟩
  have hrep : rep = cubAP_stateFun δ c :=
    cubAP_st_unique δ c rep (fun s ↦ (hc s).symm)
      (fun s n b ↦ by rw [hδ]; rfl)
  rw [← hrep, hstart]

/-- **Equations `mod:eq-matrix-mahler` and `mod:eq-finite-product` (I79, tex 3070-3096).**
For a finite system with `c(δ₀ s) = c(s)`, the column `𝓕` of state series satisfies
`𝓕(z) = (T₀ + z T₁) 𝓕(z²)`, and for every `a ≥ 0`
`𝓕(z) ≡ (∏_{i=0}^{a-1} (T₀ + z^{2^i} T₁)) c  (mod z^{2^a})` coefficientwise, the factors
ordered from left to right in increasing `i`. -/
theorem cubAP_matrix_mahler {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s) :
    cubAP_stateSeries δ c =
      cubAP_mahlerFactor δ 1 *ᵥ (fun s ↦ expand 2 two_ne_zero (cubAP_stateSeries δ c s)) ∧
    ∀ a n : ℕ, n < 2 ^ a → ∀ s,
      coeff n (cubAP_stateSeries δ c s) =
        coeff n ((cubAP_finiteProd δ a *ᵥ fun t ↦ PowerSeries.C (c t)) s) := by
  refine ⟨?_, cubAP_st_finite_product δ c h0⟩
  funext s
  rw [cubAP_st_mahlerFactor_mulVec, pow_one]
  exact cubAP_st_mahler δ c h0 s

/-- **Digit system, equation `mod:eq-digit-system` (I80, tex 3106-3138).** Let `S` be finite,
`c : S → ZMod (2^p)` with `c(δ₀ s) = c(s)`, and `j` a digit position. Then:
1. the digit outputs satisfy the same state recursion: `ε_{p,j}(e_s(n))` is the state function
   of the system with outputs `ε_{p,j} ∘ c`;
2. `f(z²) = f(z)²` for every `f ∈ F₂⟦z⟧`;
3. the column `B_{p,j}` of digit series satisfies `B_{p,j} = (T₀ + z T₁) B_{p,j}^{[2]}`
   (componentwise squaring);
4. its constant column is `(ε_{p,j}(c(s)))_s`;
5. it is the unique solution of this system in `F₂⟦z⟧^S` with that constant column. -/
theorem cubAP_digit_system {S : Type*} [Fintype S] [DecidableEq S] {p : ℕ}
    (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p)) (h0 : ∀ s, c (δ 0 s) = c s) (j : ℕ) :
    (∀ s n, cubAP_digit p j (cubAP_stateFun δ c s n) =
      cubAP_stateFun δ (fun t ↦ cubAP_digit p j (c t)) s n) ∧
    (∀ f : PowerSeries (ZMod 2), expand 2 two_ne_zero f = f ^ 2) ∧
    cubAP_digitSeries δ c j = cubAP_mahlerFactor δ 1 *ᵥ (cubAP_digitSeries δ c j) ^ 2 ∧
    (∀ s, constantCoeff (cubAP_digitSeries δ c j s) = cubAP_digit p j (c s)) ∧
    ∀ G : S → PowerSeries (ZMod 2), (∀ s, constantCoeff (G s) = cubAP_digit p j (c s)) →
      G = cubAP_mahlerFactor δ 1 *ᵥ G ^ 2 → G = cubAP_digitSeries δ c j := by
  have h0j : ∀ s, cubAP_digit p j (c (δ 0 s)) = cubAP_digit p j (c s) := fun s ↦ by rw [h0]
  refine ⟨fun _ _ ↦ rfl, cubAP_st_expand_two, ?_, fun s ↦ ?_, fun G hG0 hG ↦ ?_⟩
  · rw [cubAP_st_digitSeries_eq]
    funext s
    rw [cubAP_st_mahlerFactor_mulVec, pow_one, Pi.pow_apply, Pi.pow_apply,
      ← cubAP_st_expand_two, ← cubAP_st_expand_two]
    exact cubAP_st_mahler δ _ h0j s
  · rw [cubAP_st_digitSeries_eq, ← coeff_zero_eq_constantCoeff_apply,
      cubAP_st_coeff_stateSeries, cubAP_st_stateFun_zero]
  · rw [cubAP_st_digitSeries_eq]
    refine cubAP_st_series_unique δ _ G hG0 fun s ↦ ?_
    rw [cubAP_st_expand_two, cubAP_st_expand_two]
    conv_lhs => rw [hG]
    rw [cubAP_st_mahlerFactor_mulVec, pow_one, Pi.pow_apply, Pi.pow_apply]

end Ising3D
