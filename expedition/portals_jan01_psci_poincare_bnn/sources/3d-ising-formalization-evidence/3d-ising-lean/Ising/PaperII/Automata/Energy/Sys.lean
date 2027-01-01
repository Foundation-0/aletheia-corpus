import Ising.PaperII.Automata.TransitionSystems.Main
import Ising.PaperII.Automata.Frobenius.State

/-!
# Stage AO, part 1: generic finite systems used in the automaticity proof

Generic constructions on the finite transition systems of stage AL (`cubAL_StateSys`), used in
the proof of Theorem `mod:automaticity` of `manuscript/cubic_ising_ams.tex` (tex 2785-2995):

* `cubAO_linSys p c φ`: the residue system of Lemma `mod:lem-kernel-operations` (tex 2471-2474)
  for an integer linear form. Its states record the residue `∑ c_i n_i mod 2^p` assembled from
  the digits read so far, and the place value `2^k mod 2^p` of the next digit; the output is
  `φ` of the residue. It produces `n ↦ φ(∑_i c_i n_i mod 2^p)` (`cubAO_linSys_gen`), is
  padding-invariant (`cubAO_linSys_padInv`) and has `(2^p)^2` states.
* `cubAO_reachSys sys s₀`: the subsystem of the states reachable from `s₀` by reading the digit
  words of indices that fit into the word ("unreachable states may be deleted", tex 3005).
  If `sys` produces `f` from `s₀`, the subsystem produces `f` and is padding-invariant
  (`cubAO_reachSys_padInv`): every reachable state represents a binary section of `f`, so
  appending a zero digit does not change its output (eq. `mod:eq-output-zero`).
* `cubAO_delta sys`, `cubAO_apRun_gen`: the one-dimensional systems as the data
  `(δ_0, δ_1, c, s)` of Section `mod:sec-state-equations` (stage AP): reading the canonical
  binary expansion `cubAP_bits n` gives the produced sequence.
-/

set_option autoImplicit false

namespace Ising3D

universe u v

/-! ### The residue system of an integer linear form -/

/-- The residue system of the integer linear form `n ↦ ∑_i c_i n_i` modulo `2^p` with output map
`φ` (proof of Lemma `mod:lem-kernel-operations`, tex 2471-2474): a state `(r, w)` records the
residue `r` assembled so far and the place value `w = 2^k mod 2^p` of the next digit; reading
the digit vector `ε` gives `(r + w ∑_i c_i ε_i, 2w)`; the output is `φ r`. -/
def cubAO_linSys {d : ℕ} (p : ℕ) (c : Fin d → ℤ) {R : Type v} (φ : ZMod (2 ^ p) → R) :
    cubAL_StateSys d (ZMod (2 ^ p) × ZMod (2 ^ p)) R where
  trans ε s := (s.1 + s.2 * ∑ i, (c i : ZMod (2 ^ p)) * ((ε i : ℕ) : ZMod (2 ^ p)), 2 * s.2)
  out s := φ s.1

/-- The initial state `(0, 1)` of the residue system: nothing assembled, place value `1`. -/
def cubAO_linInit (p : ℕ) : ZMod (2 ^ p) × ZMod (2 ^ p) :=
  (0, 1)

/-- Reading the `ℓ` digit vectors of `n` (all `n_i < 2^ℓ`) from `(r, w)` reaches
`(r + w ∑_i c_i n_i, 2^ℓ w)`. -/
theorem cubAO_linSys_run {d : ℕ} (p : ℕ) (c : Fin d → ℤ) {R : Type v} (φ : ZMod (2 ^ p) → R)
    (ℓ : ℕ) (n : Fin d → ℕ) (hn : ∀ i, n i < 2 ^ ℓ) (s : ZMod (2 ^ p) × ZMod (2 ^ p)) :
    cubAL_run (cubAO_linSys p c φ).trans ℓ n s =
      (s.1 + s.2 * ∑ i, (c i : ZMod (2 ^ p)) * (n i : ZMod (2 ^ p)), 2 ^ ℓ * s.2) := by
  induction ℓ generalizing n s with
  | zero =>
    have h0 : ∀ i, n i = 0 := fun i ↦ by
      have := hn i
      rw [pow_zero] at this
      omega
    simp [cubAL_run, h0]
  | succ ℓ ih =>
    have hh : ∀ i, cubAL_half n i < 2 ^ ℓ := fun i ↦ by
      have := hn i
      rw [pow_succ] at this
      simp only [cubAL_half]
      omega
    rw [cubAL_run, ih (cubAL_half n) hh]
    have key : ∀ i, ((n i : ℕ) : ZMod (2 ^ p)) =
        ((n i % 2 : ℕ) : ZMod (2 ^ p)) + 2 * ((n i / 2 : ℕ) : ZMod (2 ^ p)) := by
      intro i
      conv_lhs => rw [← Nat.mod_add_div (n i) 2]
      push_cast
      ring
    simp only [cubAO_linSys, cubAL_digit, cubAL_half]
    have hs : ∑ i, (c i : ZMod (2 ^ p)) * ((n i : ℕ) : ZMod (2 ^ p)) =
        ∑ i, (c i : ZMod (2 ^ p)) * ((n i % 2 : ℕ) : ZMod (2 ^ p)) +
          2 * ∑ i, (c i : ZMod (2 ^ p)) * ((n i / 2 : ℕ) : ZMod (2 ^ p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [key i]; ring
    rw [Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    rw [hs]
    ring

/-- The residue system produces `n ↦ φ(∑_i c_i n_i mod 2^p)` from `(0, 1)`. -/
theorem cubAO_linSys_gen {d : ℕ} (p : ℕ) (c : Fin d → ℤ) {R : Type v} (φ : ZMod (2 ^ p) → R) :
    cubAL_Gen (cubAO_linSys p c φ) (cubAO_linInit p)
      (fun n ↦ φ (∑ i, (c i : ZMod (2 ^ p)) * (n i : ZMod (2 ^ p)))) := by
  intro ℓ n hn
  rw [cubAO_linSys_run p c φ ℓ n hn]
  simp [cubAO_linSys, cubAO_linInit]

/-- The residue system is padding-invariant: a zero digit vector does not change the residue. -/
theorem cubAO_linSys_padInv {d : ℕ} (p : ℕ) (c : Fin d → ℤ) {R : Type v}
    (φ : ZMod (2 ^ p) → R) : cubAL_PadInv (cubAO_linSys p c φ) := by
  intro s
  simp [cubAO_linSys]

/-- The residue system has `(2^p)^2` states. -/
theorem cubAO_linSys_card (p : ℕ) :
    Nat.card (ZMod (2 ^ p) × ZMod (2 ^ p)) = (2 ^ p) ^ 2 := by
  rw [Nat.card_prod, Nat.card_zmod, sq]

/-! ### Deleting unreachable states -/

/-- The states of `sys` reachable from `s₀`: those of the form `run ℓ n s₀` for an index tuple
`n` whose binary expansions fit into the `ℓ` digits read (tex 3005, "unreachable states may be
deleted"). -/
def cubAO_Reach {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s₀ : S) :
    Type u :=
  {s : S // ∃ ℓ : ℕ, ∃ n : Fin d → ℕ, (∀ i, n i < 2 ^ ℓ) ∧ cubAL_run sys.trans ℓ n s₀ = s}

/-- Equality of reachable states is decidable when it is decidable for the states. -/
instance cubAO_Reach_decEq {d : ℕ} {S : Type u} {R : Type v} [DecidableEq S]
    (sys : cubAL_StateSys d S R) (s₀ : S) : DecidableEq (cubAO_Reach sys s₀) :=
  inferInstanceAs (DecidableEq (Subtype _))

/-- A finite system has finitely many reachable states. -/
instance cubAO_Reach_finite {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) : Finite (cubAO_Reach sys s₀) :=
  inferInstanceAs (Finite (Subtype _))

/-- The reachable states of a finite system, as a `Fintype`. -/
noncomputable instance cubAO_Reach_fintype {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) : Fintype (cubAO_Reach sys s₀) :=
  Fintype.ofFinite _

/-- There are at most as many reachable states as states. -/
theorem cubAO_Reach_card_le {d : ℕ} {S : Type u} {R : Type v} [Finite S]
    (sys : cubAL_StateSys d S R) (s₀ : S) : Nat.card (cubAO_Reach sys s₀) ≤ Nat.card S :=
  Finite.card_subtype_le _

/-- Reading one more digit vector `ε` after the `ℓ` digits of `n` (all `n_i < 2^ℓ`) is reading
the `ℓ + 1` digits of `n + 2^ℓ ε`. -/
theorem cubAO_run_succ_digit {d : ℕ} {S : Type u} (δ : (Fin d → Fin 2) → S → S) (ℓ : ℕ)
    (n : Fin d → ℕ) (hn : ∀ i, n i < 2 ^ ℓ) (ε : Fin d → Fin 2) (s : S) :
    δ ε (cubAL_run δ ℓ n s) = cubAL_run δ (ℓ + 1) (fun i ↦ 2 ^ ℓ * (ε i : ℕ) + n i) s := by
  rw [cubAL_run_shift δ ℓ 1 (fun i ↦ (ε i : ℕ)) n hn s, cubAL_run, cubAL_run]
  congr 1
  funext i
  exact Fin.ext (Nat.mod_eq_of_lt (ε i).isLt).symm

/-- The digit tuple `n + 2^ℓ ε` fits into `ℓ + 1` digits. -/
theorem cubAO_lt_succ_digit {d : ℕ} (ℓ : ℕ) (n : Fin d → ℕ) (hn : ∀ i, n i < 2 ^ ℓ)
    (ε : Fin d → Fin 2) (i : Fin d) : 2 ^ ℓ * (ε i : ℕ) + n i < 2 ^ (ℓ + 1) := by
  have h1 := hn i
  have h2 : (ε i : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (ε i).isLt
  have h3 : 2 ^ ℓ * (ε i : ℕ) ≤ 2 ^ ℓ := by nlinarith
  rw [pow_succ]
  omega

/-- The reachable states are closed under the transitions. -/
theorem cubAO_reach_trans {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R)
    (s₀ : S) (ε : Fin d → Fin 2) {s : S}
    (hs : ∃ ℓ : ℕ, ∃ n : Fin d → ℕ, (∀ i, n i < 2 ^ ℓ) ∧ cubAL_run sys.trans ℓ n s₀ = s) :
    ∃ ℓ : ℕ, ∃ n : Fin d → ℕ, (∀ i, n i < 2 ^ ℓ) ∧
      cubAL_run sys.trans ℓ n s₀ = sys.trans ε s := by
  obtain ⟨ℓ, n, hn, rfl⟩ := hs
  exact ⟨ℓ + 1, _, cubAO_lt_succ_digit ℓ n hn ε,
    (cubAO_run_succ_digit sys.trans ℓ n hn ε s₀).symm⟩

/-- The subsystem of reachable states (same transitions and outputs). -/
def cubAO_reachSys {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s₀ : S) :
    cubAL_StateSys d (cubAO_Reach sys s₀) R where
  trans ε s := ⟨sys.trans ε s.1, cubAO_reach_trans sys s₀ ε s.2⟩
  out s := sys.out s.1

/-- The distinguished state `s₀` as a reachable state (the empty word). -/
def cubAO_reachInit {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R) (s₀ : S) :
    cubAO_Reach sys s₀ :=
  ⟨s₀, 0, 0, fun _ ↦ by norm_num, rfl⟩

/-- The subsystem runs like the system. -/
theorem cubAO_reachSys_run {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R)
    (s₀ : S) (ℓ : ℕ) (n : Fin d → ℕ) (s : cubAO_Reach sys s₀) :
    (cubAL_run (cubAO_reachSys sys s₀).trans ℓ n s).1 = cubAL_run sys.trans ℓ n s.1 := by
  induction ℓ generalizing n s with
  | zero => rfl
  | succ ℓ ih =>
    rw [cubAL_run, ih, cubAL_run]
    rfl

/-- If `sys` produces `f` from `s₀`, so does the subsystem of reachable states. -/
theorem cubAO_reachSys_gen {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R)
    (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    cubAL_Gen (cubAO_reachSys sys s₀) (cubAO_reachInit sys s₀) f := by
  intro ℓ n hn
  change sys.out (cubAL_run (cubAO_reachSys sys s₀).trans ℓ n (cubAO_reachInit sys s₀)).1 = f n
  rw [cubAO_reachSys_run]
  exact hf ℓ n hn

/-- If `sys` produces `f` from `s₀`, the subsystem of reachable states is padding-invariant:
a reachable state `run ℓ n s₀` and its zero successor `run (ℓ + 1) n s₀` both output `f n`
(eq. `mod:eq-output-zero`). -/
theorem cubAO_reachSys_padInv {d : ℕ} {S : Type u} {R : Type v} (sys : cubAL_StateSys d S R)
    (s₀ : S) {f : (Fin d → ℕ) → R} (hf : cubAL_Gen sys s₀ f) :
    cubAL_PadInv (cubAO_reachSys sys s₀) := by
  rintro ⟨s, ℓ, n, hn, rfl⟩
  change sys.out (sys.trans 0 (cubAL_run sys.trans ℓ n s₀)) = sys.out (cubAL_run sys.trans ℓ n s₀)
  rw [cubAO_run_succ_digit sys.trans ℓ n hn 0 s₀,
    hf (ℓ + 1) _ (cubAO_lt_succ_digit ℓ n hn 0), hf ℓ n hn]
  congr 1
  funext i
  simp

/-! ### One-dimensional systems as the data of Section `mod:sec-state-equations` -/

/-- The two transitions `δ_0, δ_1` of a system reading single binary digits. -/
def cubAO_delta {S : Type u} {R : Type v} (sys : cubAL_StateSys 1 S R) : Fin 2 → S → S :=
  fun b ↦ sys.trans fun _ ↦ b

/-- Reading the canonical binary expansion of `n` (stage AP's `cubAP_bits`) is reading its
`length` least significant digits. -/
theorem cubAO_apRun_eq {S : Type u} {R : Type v} (sys : cubAL_StateSys 1 S R) (n : ℕ) (s : S) :
    cubAP_run (cubAO_delta sys) (cubAP_bits n) s =
      cubAL_run sys.trans (cubAP_bits n).length (fun _ ↦ n) s ∧
      n < 2 ^ (cubAP_bits n).length := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      rw [cubAP_st_bits_zero]
      exact ⟨rfl, by norm_num⟩
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
      rw [cubAP_st_bits_ne_zero n hn]
      obtain ⟨h1, h2⟩ := ih (n / 2) hlt (cubAO_delta sys ⟨n % 2, Nat.mod_lt _ two_pos⟩ s)
      refine ⟨?_, ?_⟩
      · rw [cubAP_run, h1, List.length_cons, cubAL_run]
        rfl
      · rw [List.length_cons, pow_succ]
        omega

/-- If a one-dimensional system produces `f` from `s₀`, then reading the canonical binary
expansion of `n` from `s₀` with the transitions `δ_b` outputs `f n`. -/
theorem cubAO_apRun_gen {S : Type u} {R : Type v} (sys : cubAL_StateSys 1 S R) (s₀ : S)
    {f : ℕ → R} (hf : cubAL_Gen sys s₀ (cubAL_ofSeq f)) (n : ℕ) :
    sys.out (cubAP_run (cubAO_delta sys) (cubAP_bits n) s₀) = f n := by
  obtain ⟨h1, h2⟩ := cubAO_apRun_eq sys n s₀
  rw [h1]
  exact hf _ (fun _ ↦ n) fun _ ↦ h2

end Ising3D
