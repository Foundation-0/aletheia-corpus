import Ising.PaperII.Automata.Energy.Main

/-!
# Stage NoGoE, part 1: the multiplier-free normal form of `[zⁿ] z B_p^l`

On the decorated torus of side `L = 2n + 3` the ratio `S_L = Haf W_L / Pf A_L` is congruent to
`1 + B_p` modulo `2^p`, where `B_p = ∑_{1 ≤ |D| < p} (-2)^{|D|} J_A(D)` (`cubAJ_B`,
`cubAJ_ratio_mod`). Stage AN writes each layer `Ỹ_k = ∑_{|D| = k} (-2)^k J_A(D)` as the value of
a family of Green slot sums (`cubAN_Yfam`, `cubAN_Ytil_eq`), and its Euler extraction
(`cubAN_famEuler_val`) turns `[zⁿ] z (famVal F₀)' · famVal F₁` into a finite sum of integer
values of normal-form terms.

This file takes the differentiated factor to be `z` itself (`cubAN_ssX`, the device of stage AN
for its first term), so that no Euler multiplier appears, and the second factor to be the
`l`-th power of the family of `B_p`:

* `noGoE_Bfam p`: the families of `Ỹ_1, …, Ỹ_{p-1}`, concatenated; its value is `B_p`
  (`noGoE_Bfam_val`);
* `noGoE_powTerms p l`: the normal-form terms of `[zⁿ] z B_p^l`; the list depends on `p` and `l`
  only (`noGoE_pow_coeff`, `noGoE_powTerms_WF`);
* `noGoE_pow_isAuto`: `n ↦ [zⁿ] z B_p^l mod 2^q` is `2`-automatic for all `p`, `l`, `q`, by the
  term automata of stage AO (`cubAO_termSys_gen`) and the closure of automatic sequences under
  finite sums (`noGoE_isAuto_list_sum`).

Only existence of finite kernels is proved; no automaton is written down.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The Green slot sums of `B_p = ∑_{1 ≤ j < p} Ỹ_j` (stage AN's families, concatenated). -/
noncomputable def noGoE_Bfam (p : ℕ) : List cubAN_SS :=
  (List.range (p - 1)).flatMap fun j ↦ cubAN_Yfam (j + 1)

/-- The normal-form terms of `[zⁿ] z B_p^l` at `L = 2n + 3`: stage AN's Euler extraction with
the differentiated factor `z` (multiplier `1`). -/
noncomputable def noGoE_powTerms (p l : ℕ) : List cubAN_Term :=
  cubAN_famEuler [cubAN_ssX] (cubAN_famProd l fun _ ↦ noGoE_Bfam p)

/-- The family of `B_p` is well formed. -/
theorem noGoE_Bfam_WF (p : ℕ) : ∀ T ∈ noGoE_Bfam p, cubAN_ssWF T := by
  intro T hT
  simp only [noGoE_Bfam, List.mem_flatMap] at hT
  obtain ⟨j, -, hT⟩ := hT
  exact cubAN_Yfam_WF (j + 1) T hT

/-- The value of the family of `B_p` is `B_p` (on the torus of size `2n + 3`). -/
theorem noGoE_Bfam_val (p n : ℕ) :
    cubAN_famVal (noGoE_Bfam p) n = cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) p := by
  have h : ∀ j : ℕ, cubAN_famVal (cubAN_Yfam (j + 1)) n = cubAN_Ytil n (j + 1) :=
    fun j ↦ (cubAN_Ytil_eq n (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).symm
  rw [noGoE_Bfam, cubAN_sm_famVal_flatMap, cubAN_mk_B]
  simp only [h]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k ↦ cubAN_Ytil n k) 0 (p - 1) 1]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- The `l`-fold product of the family of `B_p` is well formed. -/
theorem noGoE_powFam_WF (p l : ℕ) :
    ∀ T ∈ cubAN_famProd l (fun _ : Fin l ↦ noGoE_Bfam p), cubAN_ssWF T :=
  cubAN_famWF_prod l _ fun _ ↦ noGoE_Bfam_WF p

/-- **Multiplier-free normal form.** `[zⁿ] z B_p^l`, `L = 2n + 3`, is the sum of the integer
values of the terms `noGoE_powTerms p l`. -/
theorem noGoE_pow_coeff (p l n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) p ^ l) =
      ((noGoE_powTerms p l).map fun T ↦ cubAN_termVal T n).sum := by
  rw [noGoE_powTerms, ← cubAN_famEuler_val _ _ cubAN_nm_X_WF (noGoE_powFam_WF p l),
    cubAN_nm_famVal_X, PowerSeries.derivative_X, mul_one,
    cubAN_famVal_prod _ _ (fun _ ↦ noGoE_Bfam_WF p)]
  simp only [noGoE_Bfam_val, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The terms satisfy the bounds of stage AN. -/
theorem noGoE_powTerms_WF (p l : ℕ) : ∀ T ∈ noGoE_powTerms p l, cubAN_termWF T :=
  fun T hT ↦ (cubAN_famEuler_mem _ _ cubAN_nm_X_WF (noGoE_powFam_WF p l) T hT).1

/-- The Euler multiplier of the terms of `noGoE_powTerms` is the constant `1`: the
differentiated factor `z` has exponent `1` and no Green entry. -/
theorem noGoE_mult_one (T₁ : cubAN_SS) (w : Fin (cubAN_ssX.g + T₁.g) → Fin 3 → Fin 3) (n : ℕ)
    (x₀ : Fin cubAN_ssX.s → ℕ) (x₁ : Fin T₁.s → ℕ) (ν : Fin (cubAN_ssX.g + T₁.g) → ℕ) :
    cubAM_formEval (cubAN_eulerTerm cubAN_ssX T₁ w).mult
      (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) = 1 := by
  rw [cubAN_ae_eval_mult]
  have h0 : ∑ a : Fin cubAN_ssX.g, ν (Fin.castAdd T₁.g a) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Fin.elim0 a
  rw [h0]
  rfl

/-- A finite list sum of automatic sequences is automatic. -/
theorem noGoE_isAuto_list_sum {R : Type*} [AddCommMonoid R] {α : Type*} (l : List α)
    (f : α → ℕ → R) (h : ∀ a ∈ l, cubAL_IsAuto (cubAL_ofSeq (f a))) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ (l.map fun a ↦ f a n).sum) := by
  induction l with
  | nil =>
    have := cubAL_isAuto_const (d := 1) (0 : R)
    exact this
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self)
    have h2 := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    have := cubAL_isAuto_map₂ (fun x y : R ↦ x + y) h1 h2
    exact this

/-- `n ↦ [zⁿ] z B_p^l mod 2^q` is automatic. -/
theorem noGoE_pow_isAuto (p l q : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦
      ((PowerSeries.coeff n
        (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) p ^ l) : ℤ) :
          ZMod (2 ^ q))) := by
  have e : (fun n ↦ ((PowerSeries.coeff n
      (PowerSeries.X * cubAJ_B (cubAN_W n) (cubAK_eps (2 * n + 3)) p ^ l) : ℤ) :
        ZMod (2 ^ q))) =
      fun n ↦ ((noGoE_powTerms p l).map fun T ↦ cubAN_termValMod q T n).sum := by
    funext n
    rw [noGoE_pow_coeff p l n, Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun T hT ↦ ?_)
    exact cubAN_termVal_cast T (noGoE_powTerms_WF p l T hT) q n
  rw [e]
  refine noGoE_isAuto_list_sum (noGoE_powTerms p l) (fun T n ↦ cubAN_termValMod q T n)
    fun T hT ↦ ?_
  exact cubAL_isAuto_of_gen _ _ (cubAO_termSys_gen q T (noGoE_powTerms_WF p l T hT))

end Ising3D
