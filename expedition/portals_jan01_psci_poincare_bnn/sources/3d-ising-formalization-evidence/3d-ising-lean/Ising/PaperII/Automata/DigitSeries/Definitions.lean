import Ising.PaperII.Automata.Energy.Main
import Ising.PaperII.Automata.Frobenius.Main

/-!
# Stage AQ, part 1: the binary digit series of `H₃` and the residue data

Definitions of Sections 16-17 of `manuscript/cubic_ising_ams.tex` that concern the physical
sequence `h_n` (tex 3339-3410, 3475-3486), with their elementary arithmetic:

* `cubAQ_rep m a = ⟨a⟩_m`, the representative of an integer `a` modulo `2^m` in
  `{0, …, 2^m - 1}`; `cubAQ_digitZ j a = ⌊⟨a⟩_{j+1} / 2^j⌋ ∈ {0, 1}`, its `j`-th binary digit;
* `cubAQ_beta j n = β_j(n) = ⌊⟨h_n⟩_{j+1} / 2^j⌋` (eq. `mod:eq-physical-digit`), where `h_n` is
  the integer `cubAO_hint n` (stage AO: `cubAB_h n = cubAO_hint n`);
* the digit series `B_j(z) = Σ β_j(n) zⁿ ∈ F₂⟦z⟧` (`cubAQ_B`), its zero-one lift
  `B̃_j(z) ∈ ℤ⟦z⟧` (`cubAQ_Btilde`), its image in `F₂((z))` (`cubAQ_BL`);
* `H₃` with integer coefficients (`cubAQ_H3Z`, bridge `cubAQ_map_H3Z`);
* the digit fields `K_p = K(B_0, …, B_{p-1}) ⊆ F₂((z))` (`cubAQ_Kp`, Corollary
  `mod:cor-digit-tower`);
* the matrix `M = T_{p,0} + z T_{p,1}` of the state system of stage AO (`cubAQ_M`);
* the residues `r_p(n)` (`cubAQ_r`), the balanced residue `bal_{2^p}` (`cubAQ_bal`) and the
  precision `π(n) = 6n + 6` (`cubAQ_pi`) of Section `bulk:exact-reconstruction`.

Arithmetic: `β_j(n) = ε_{p,j}(h_n mod 2^p)` for `p > j` (`cubAQ_digit_intCast`), the binary
expansion `Σ_{j<p} 2^j ⌊⟨a⟩_{j+1}/2^j⌋ = ⟨a⟩_p` (`cubAQ_sum_digitZ`), and for every finite
state representation of `n ↦ E_n mod 2^p` the shift `B_{p,s_p,j} = z B_j` for `j < p`
(`cubAQ_digitSeries_shift`, eq. `mod:eq-digit-shift`).

Nothing is evaluated: every statement is quantified over `p`, `j` and `n`.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-! ## Definitions -/

/-- `⟨a⟩_m`: the representative of the integer `a` modulo `2^m` in `{0, …, 2^m - 1}`
(tex 3339-3341). -/
def cubAQ_rep (m : ℕ) (a : ℤ) : ℕ :=
  (a % 2 ^ m).toNat

/-- The `j`-th binary digit `⌊⟨a⟩_{j+1} / 2^j⌋ ∈ {0, 1}` of an integer `a`
(eq. `mod:eq-physical-digit`, tex 3342-3345, for a general integer). -/
def cubAQ_digitZ (j : ℕ) (a : ℤ) : ℕ :=
  cubAQ_rep (j + 1) a / 2 ^ j

/-- The physical binary digits `β_j(n) = ⌊⟨h_n⟩_{j+1} / 2^j⌋ ∈ {0, 1}` of the energy
coefficients `h_n` (eq. `mod:eq-physical-digit`, tex 3342-3348); `h_n` is the integer
`cubAO_hint n` (`cubAB_h n = cubAO_hint n`, `cubAO_hint_spec`). -/
noncomputable def cubAQ_beta (j n : ℕ) : ℕ :=
  cubAQ_digitZ j (cubAO_hint n)

/-- The binary digit series `B_j(z) = Σ_{n ≥ 0} β_j(n) zⁿ ∈ F₂⟦z⟧` of `H₃`
(eq. `mod:eq-physical-digit`, tex 3346-3347). -/
noncomputable def cubAQ_B (j : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n ↦ (cubAQ_beta j n : ZMod 2)

/-- The coefficientwise zero-one lift `B̃_j(z) = Σ_{n ≥ 0} β_j(n) zⁿ ∈ ℤ⟦z⟧`
(Proposition `mod:prop-adic-reconstruction`, tex 3479-3482). -/
noncomputable def cubAQ_Btilde (j : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (cubAQ_beta j n : ℤ)

/-- The digit series `B_j` as an element of the Laurent field `F₂((z))`. -/
noncomputable def cubAQ_BL (j : ℕ) : LaurentSeries (ZMod 2) :=
  HahnSeries.ofPowerSeries ℤ (ZMod 2) (cubAQ_B j)

/-- `H₃(z) = Σ h_n zⁿ` with its integer coefficients, as an element of `ℤ⟦z⟧`. -/
noncomputable def cubAQ_H3Z : PowerSeries ℤ :=
  PowerSeries.mk cubAO_hint

/-- The digit field `K_p = K(B_0(z), …, B_{p-1}(z))` with `K = F₂(z)`, inside `F₂((z))`
(Corollary `mod:cor-digit-tower`, tex 3361-3365). -/
noncomputable def cubAQ_Kp (p : ℕ) :
    IntermediateField (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
  IntermediateField.adjoin (RatFunc (ZMod 2)) (cubAQ_BL '' Set.Iio p)

/-- The matrix `M = T_{p,0} + z T_{p,1} ∈ M_{d_p}(F₂(z))` of the finite state system of
`n ↦ E_n mod 2^p` constructed in stage AO (states `S_p = cubAO_EState p`, `d_p = |S_p|`;
clause (4) of Theorem `mod:galois`, tex 3262-3266). -/
noncomputable def cubAQ_M (p : ℕ) :
    Matrix (cubAO_EState p) (cubAO_EState p) (RatFunc (ZMod 2)) :=
  cubAP_mahlerMatK (cubAO_delta (cubAO_ESys p))

/-- `r_p(n)`: the least nonnegative integer representative of the distinguished output
`e_{p,s_p}(n) ∈ R_p = ℤ/2^pℤ` of the finite state system of stage AO (tex 3393-3398). -/
noncomputable def cubAQ_r (p n : ℕ) : ℕ :=
  (cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) n).val

/-- The balanced residue `bal_{2^p}(r)`: `r` if `r < 2^{p-1}`, and `r - 2^p` otherwise
(tex 3402-3410; the paper defines it for `0 ≤ r < 2^p`, where this is its case formula). -/
def cubAQ_bal (p : ℕ) (r : ℤ) : ℤ :=
  if r < 2 ^ (p - 1) then r else r - 2 ^ p

/-- The precision `π(n) = 6n + 6` of Theorem `bulk:recovery` (tex 3413). -/
def cubAQ_pi (n : ℕ) : ℕ :=
  6 * n + 6

/-! ## Integer digits -/

/-- `⟨a⟩_m < 2^m`. -/
theorem cubAQ_rep_lt (m : ℕ) (a : ℤ) : cubAQ_rep m a < 2 ^ m := by
  have h1 : 0 ≤ a % 2 ^ m := Int.emod_nonneg _ (by positivity)
  have h2 : a % 2 ^ m < 2 ^ m := Int.emod_lt_of_pos _ (by positivity)
  have : ((a % 2 ^ m).toNat : ℤ) < ((2 ^ m : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h1]
    exact_mod_cast h2
  exact_mod_cast this

/-- `⟨a⟩_m = a mod 2^m` as an integer. -/
theorem cubAQ_rep_cast (m : ℕ) (a : ℤ) : (cubAQ_rep m a : ℤ) = a % 2 ^ m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- The representative in `ZMod (2^m)` of an integer `a` has value `⟨a⟩_m`. -/
theorem cubAQ_val_intCast (m : ℕ) (a : ℤ) : (a : ZMod (2 ^ m)).val = cubAQ_rep m a := by
  have h := ZMod.val_intCast (n := 2 ^ m) a
  have h2 : ((cubAQ_rep m a : ℕ) : ℤ) = a % 2 ^ m := cubAQ_rep_cast m a
  push_cast at h
  exact_mod_cast h.trans h2.symm

/-- Reduction from `2^m` to `2^k` (`k ≤ m`) preserves the lower digits:
`⟨a⟩_m mod 2^k = ⟨a⟩_k`. -/
theorem cubAQ_rep_mod (a : ℤ) {k m : ℕ} (h : k ≤ m) :
    cubAQ_rep m a % 2 ^ k = cubAQ_rep k a := by
  have hd : (2 : ℤ) ^ k ∣ 2 ^ m := pow_dvd_pow 2 h
  have : ((cubAQ_rep m a % 2 ^ k : ℕ) : ℤ) = (cubAQ_rep k a : ℤ) := by
    push_cast
    rw [cubAQ_rep_cast, cubAQ_rep_cast, Int.emod_emod_of_dvd _ hd]
  exact_mod_cast this

/-- The digit is `⌊⟨a⟩_m / 2^j⌋ mod 2` for every `m > j`. -/
theorem cubAQ_digitZ_eq (j : ℕ) (a : ℤ) {m : ℕ} (hj : j < m) :
    cubAQ_digitZ j a = cubAQ_rep m a / 2 ^ j % 2 := by
  rw [cubAQ_digitZ, ← cubAQ_rep_mod a (show j + 1 ≤ m by omega), pow_succ,
    Nat.mod_mul_right_div_self]

/-- The digits are `0` or `1`. -/
theorem cubAQ_digitZ_le_one (j : ℕ) (a : ℤ) : cubAQ_digitZ j a ≤ 1 := by
  rw [cubAQ_digitZ_eq j a (Nat.lt_succ_self j)]
  have := Nat.mod_lt (cubAQ_rep (j + 1) a / 2 ^ j) two_pos
  omega

/-- The binary expansion of a natural number below the precision:
`Σ_{j<p} 2^j ⌊(x mod 2^{j+1}) / 2^j⌋ = x mod 2^p`. -/
theorem cubAQ_sum_digits_nat (x p : ℕ) :
    ∑ j ∈ Finset.range p, 2 ^ j * (x % 2 ^ (j + 1) / 2 ^ j) = x % 2 ^ p := by
  induction p with
  | zero => simp [Nat.mod_one]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := Nat.mod_add_div (x % 2 ^ (p + 1)) (2 ^ p)
    have h2 : x % 2 ^ (p + 1) % 2 ^ p = x % 2 ^ p :=
      Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ p))
    omega

/-- **Binary expansion of `⟨a⟩_p`** (proof of Proposition `mod:prop-adic-reconstruction`,
tex 3495-3499): `Σ_{j<p} 2^j ⌊⟨a⟩_{j+1}/2^j⌋ = ⟨a⟩_p`. -/
theorem cubAQ_sum_digitZ (p : ℕ) (a : ℤ) :
    ∑ j ∈ Finset.range p, 2 ^ j * cubAQ_digitZ j a = cubAQ_rep p a := by
  have h : ∀ j ∈ Finset.range p,
      2 ^ j * cubAQ_digitZ j a = 2 ^ j * (cubAQ_rep p a % 2 ^ (j + 1) / 2 ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [cubAQ_digitZ, cubAQ_rep_mod a (show j + 1 ≤ p by omega)]
  rw [Finset.sum_congr rfl h, cubAQ_sum_digits_nat,
    Nat.mod_eq_of_lt (cubAQ_rep_lt p a)]

/-- **`β_j = ε_{p,j}` for `p > j`** (tex 3349-3352): the digit map `ε_{p,j}` of stage AP applied to
the residue of an integer `a` modulo `2^p` is the digit `⌊⟨a⟩_{j+1}/2^j⌋`, because reduction
from `2^p` to `2^{j+1}` preserves the lower `j + 1` digits. -/
theorem cubAQ_digit_intCast {p j : ℕ} (hj : j < p) (a : ℤ) :
    cubAP_digit p j (a : ZMod (2 ^ p)) = (cubAQ_digitZ j a : ZMod 2) := by
  rw [cubAP_digit, cubAQ_val_intCast, cubAQ_digitZ_eq j a hj, ZMod.natCast_mod]

/-- `β_j(n) ∈ {0, 1}`. -/
theorem cubAQ_beta_le_one (j n : ℕ) : cubAQ_beta j n ≤ 1 :=
  cubAQ_digitZ_le_one j _

/-- `β_j(n) = 0` or `β_j(n) = 1`. -/
theorem cubAQ_beta_cases (j n : ℕ) : cubAQ_beta j n = 0 ∨ cubAQ_beta j n = 1 := by
  have := cubAQ_beta_le_one j n
  omega

/-- `β_j(n) = ε_{p,j}(h_n mod 2^p)` for every `p > j` (tex 3349-3352), with the residue
`cubAO_hmod p n` of stage AO. -/
theorem cubAQ_beta_eq_digit {p j : ℕ} (hj : j < p) (n : ℕ) :
    cubAP_digit p j (cubAO_hmod p n) = (cubAQ_beta j n : ZMod 2) := by
  rw [cubAO_hmod, cubAQ_digit_intCast hj, cubAQ_beta]

/-- `H₃ ∈ ℤ⟦z⟧` maps to the formal energy `H₃ ∈ ℚ⟦z⟧` of stage AB. -/
theorem cubAQ_map_H3Z : PowerSeries.map (Int.castRingHom ℚ) cubAQ_H3Z = cubAB_H3 := by
  ext n
  rw [PowerSeries.coeff_map, cubAQ_H3Z, PowerSeries.coeff_mk, eq_intCast,
    ← cubAO_hint_spec]
  rfl

/-! ## The shift `B_{p,s_p,j} = z B_j` -/

/-- `E_0 mod 2^p = 0`. -/
theorem cubAQ_Emod_zero (p : ℕ) : cubAO_Emod p 0 = 0 := by
  rw [cubAO_Emod_spec p 0 0 (by rw [cubAB_E_zero, Int.cast_zero]), Int.cast_zero]

/-- **The shift `B_{p,s_p,j}(z) = z B_j(z)`** (eq. `mod:eq-digit-shift`, tex 3352-3356), for every
state representation `(S, δ, c, s₀)` whose distinguished sequence is `n ↦ E_n mod 2^p`, and every
`j < p`: `E_0 = 0` and `E_{n+1} = h_n`. -/
theorem cubAQ_digitSeries_shift {S : Type*} {p : ℕ} (δ : Fin 2 → S → S)
    (c : S → ZMod (2 ^ p)) (s₀ : S) (hE : cubAP_stateFun δ c s₀ = cubAO_Emod p) {j : ℕ}
    (hj : j < p) :
    cubAP_digitSeries δ c j s₀ = PowerSeries.X * cubAQ_B j := by
  ext n
  rw [cubAP_digitSeries, PowerSeries.coeff_mk, hE]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, cubAQ_Emod_zero, cubAP_digit, ZMod.val_zero,
      Nat.zero_div, Nat.cast_zero]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, cubAQ_B, PowerSeries.coeff_mk, ← cubAO_hmod_eq,
      cubAQ_beta_eq_digit hj]

/-- The state data of stage AO satisfy the hypothesis of `cubAQ_digitSeries_shift`. -/
theorem cubAQ_stateFun_E (p : ℕ) :
    cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) =
      cubAO_Emod p :=
  (cubAO_main_stateData p).1.2.2

/-- `c_p(δ_{p,0} s) = c_p(s)` for the state system of stage AO (eq. `mod:eq-output-zero`). -/
theorem cubAQ_h0_E (p : ℕ) (s : cubAO_EState p) :
    (cubAO_ESys p).out (cubAO_delta (cubAO_ESys p) 0 s) = (cubAO_ESys p).out s :=
  (cubAO_main_stateData p).1.1 s

/-- **Instantiation of Proposition `mod:prop-state-uniqueness` for `E_n`** (tex 3017-3028):
for the finite data `(S_p, δ_{p,0}, δ_{p,1}, c_p, s_p)` of stage AO there is a unique family
`e_{p,s}` with `e_{p,s}(0) = c_p(s)` and `e_{p,s}(2n+b) = e_{p,δ_{p,b}(s)}(n)`; it is stage AP's
`cubAP_stateFun`, and its distinguished sequence is `e_{p,s_p}(n) = E_n mod 2^p`. -/
theorem cubAQ_state_instance (p : ℕ) :
    (∃! e : cubAO_EState p → ℕ → ZMod (2 ^ p), (∀ s, e s 0 = (cubAO_ESys p).out s) ∧
        ∀ s n (b : Fin 2), e s (2 * n + b) = e (cubAO_delta (cubAO_ESys p) b s) n) ∧
    ((∀ s, cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out s 0 =
        (cubAO_ESys p).out s) ∧
      ∀ s n (b : Fin 2), cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out s
        (2 * n + b) = cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out
          (cubAO_delta (cubAO_ESys p) b s) n) ∧
    cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) =
      cubAO_Emod p ∧
    ∀ (n : ℕ) (k : ℤ), cubAB_E n = k → cubAO_Emod p n = (k : ZMod (2 ^ p)) := by
  obtain ⟨h1, ⟨h2, h3, -, -⟩, -, -⟩ := cubAP_prop_state_uniqueness
    (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAQ_h0_E p)
  exact ⟨h1, ⟨h2, h3⟩, cubAQ_stateFun_E p, cubAO_Emod_spec p⟩

end Ising3D
