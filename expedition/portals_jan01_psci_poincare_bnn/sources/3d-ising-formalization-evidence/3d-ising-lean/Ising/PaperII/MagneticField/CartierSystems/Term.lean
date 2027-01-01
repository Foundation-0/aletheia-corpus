import Ising.PaperII.MagneticField.CartierSystems.Green

/-!
# Stage ExAN, part 2: explicit systems for the joint normal form of stage ExAM

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, proof of the
joint arithmetic structure (`field:local-auto`, clause (b)), tex l.4087-4089: "The local
rational coefficient arrays have constructible finite joint kernels by theorem
`mod:thm-rational`. Closure under products and the multi-input affine summation just proved
constructs the desired residue machine."

For each term `T` of stage ExAM's explicit lists `exAM_terms p i` (`i = 0`: `v∂_v`, `i = 1`:
`q∂_q`):

* `exAN_termSys p T`: stage ExAD's explicit system `exAD_argSys` with two retained indices
  `(m, k)`, built from the one-state system of the coefficient `coef_T`, one copy of the Cartier
  system of the array for each of the `g_T` array factors, and the carry recognizer of the
  extended affine relation; with fibre bound `4`, argument bound `9` and padding `a = 5`
  (`max(4, 9) · 3 < 2^5`). It produces `(m, k) ↦ ∑_{x : (m,k,x) ∈ S_T} coef_T ∏_a ĝ(arg_a)`
  (`exAN_termSys_gen`).
* `exAN_nfSys p i`: the product of the term systems with output the sum; it produces the normal
  form `exAM_nf p i`, i.e. `(m, k) ↦ [v^m q^k] 𝒟P_L/P_L mod 2^p` with `L = 2m + 5`
  (`exAN_nfSys_gen`, `exAN_nfSys_gen_logder`).
* Cardinality bounds `exAN_termState_card_le`, `exAN_nfState_card_le`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

/-! ### One term of the normal form -/

/-- The array factors of a term modulo `2^p`: `y ↦ ĝ_{lab_T a}(y) mod 2^p` on `ℤ⁵`. -/
noncomputable def exAN_G (p : ℕ) (T : exAM_Term p) (a : Fin T.g) (y : Fin 5 → ℤ) :
    ZMod (2 ^ p) :=
  ((exAM_ghat (T.lab a) y : ℤ) : ZMod (2 ^ p))

/-- The joint states of a term: the state of the one-state weight system, one numerator state
of the Cartier system for each of the `g_T` array factors, and a state of the carry recognizer
of the extended affine relation (stage ExAD's `exAD_argRel`, argument bound `9`). -/
def exAN_termDom (p : ℕ) (T : exAM_Term p) : Type :=
  (Unit × (Fin T.g → cubAL_numState p (exAN_greenBound p))) ×
    cubAM_RelState (exAD_argRel (b := 2) (d := T.d) T.rel
      (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9)

set_option synthInstance.maxSize 2000 in
/-- Equality of joint states of a term is decidable. -/
instance exAN_termDom_decEq (p : ℕ) (T : exAM_Term p) : DecidableEq (exAN_termDom p T) :=
  inferInstanceAs (DecidableEq ((Unit × (Fin T.g → cubAL_numState p (exAN_greenBound p))) ×
    cubAM_RelState (exAD_argRel (b := 2) (d := T.d) T.rel
      (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9)))

/-- The joint states of a term form a finite set. -/
noncomputable instance exAN_termDom_fintype (p : ℕ) (T : exAM_Term p) :
    Fintype (exAN_termDom p T) :=
  inferInstanceAs (Fintype ((Unit × (Fin T.g → cubAL_numState p (exAN_greenBound p))) ×
    cubAM_RelState (exAD_argRel (b := 2) (d := T.d) T.rel
      (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9)))

/-- The state set of the system of a term: row vectors over the joint states (the bounded
affine summation theorem with several retained indices, tex l.4085). -/
abbrev exAN_termState (p : ℕ) (T : exAM_Term p) : Type :=
  exAN_termDom p T → ZMod (2 ^ p)

/-- The explicit finite system of a normal-form term: stage ExAD's system for a bounded affine
sum of a weight times a product of arrays at affine arguments, with two retained indices, fibre
bound `4`, argument bound `9` and padding `a = 5`. -/
noncomputable def exAN_termSys (p : ℕ) (T : exAM_Term p) :
    cubAL_StateSys 2 (exAN_termState p T) (ZMod (2 ^ p)) :=
  exAD_argSys (b := 2) (d := T.d) (exAN_constSys (2 + T.d) T.coef)
    (cubAM_prodSys (k := fun _ : Fin T.g ↦ 5) fun a ↦ exAN_greenSys p (T.lab a))
    T.rel (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9 5

/-- The initial row vector of the system of a term. -/
noncomputable def exAN_termInit (p : ℕ) (T : exAM_Term p) : exAN_termState p T :=
  exAD_argInit (b := 2) (d := T.d) () (fun a ↦ exAN_greenInit p (T.lab a)) T.rel
    (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9

/-- The weight of a term is the coefficient times the packed product of the arrays at the
packed arguments. -/
theorem exAN_termWeight_eq (p : ℕ) (T : exAM_Term p) :
    exAM_termWeight T = fun m ↦ T.coef *
      cubAM_prodArg (exAN_G p T)
        fun t ↦ cubAM_formEval (exAD_prodForms (k := fun _ ↦ 5) T.arg t) m := by
  funext m
  rw [exAD_prodArg_forms, exAM_termWeight]
  rfl

/-- For a well-formed term, the system `exAN_termSys p T` produces the term value
`(m, k) ↦ ∑_{x : (m, k, x) ∈ S_T} coef_T · ∏_a ĝ_{lab_T a}(arg_a(m, k, x))` in `ℤ/2^p`
(tex l.4089). -/
theorem exAN_termSys_gen (p : ℕ) (T : exAM_Term p) (hT : exAM_termWF T) :
    cubAL_Gen (exAN_termSys p T) (exAN_termInit p T) (exAM_termVal T) := by
  have hW := cubAM_prodSys_gen (k := fun _ : Fin T.g ↦ 5) (fun a ↦ exAN_greenSys p (T.lab a))
    (fun a ↦ exAN_greenInit p (T.lab a)) (exAN_G p T) (fun a ↦ exAN_greenSys_gen p (T.lab a))
  have e : exAM_termVal T = exAD_affSum (b := 2) (d := T.d) T.rel (fun m ↦ T.coef *
      cubAM_prodArg (exAN_G p T)
        fun t ↦ cubAM_formEval (exAD_prodForms (k := fun _ ↦ 5) T.arg t) m) := by
    rw [← exAN_termWeight_eq]
    rfl
  rw [e]
  refine exAD_argSys_gen (b := 2) (d := T.d) (exAN_constSys (2 + T.d) T.coef) ()
    (exAN_constSys_gen _ _) _ _ hW T.rel 4 (fun n x h ↦ (hT n x h).1)
    (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9 ?_ 5 (by norm_num)
  intro n x hS hne t
  rw [exAD_prodArg_forms] at hne
  have hup := (hT n x hS).2 (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2
  refine ⟨?_, by push_cast; exact hup⟩
  by_contra hneg
  apply hne
  rw [Finset.prod_eq_zero (Finset.mem_univ (finSigmaFinEquiv.symm t).1), mul_zero]
  have hn : ¬ ∀ j, 0 ≤ cubAM_formEval (T.arg (finSigmaFinEquiv.symm t).1 j) (Fin.append n x) :=
    fun hall ↦ hneg (hall _)
  simp only [exAN_G, exAM_ghat, hn, ↓reduceIte, Int.cast_zero]

/-! ### The normal form: the sum over the finitely many terms -/

/-- The state set of the normal-form system of the Euler derivative `i`: one state of every
term system. It depends on `p` and `i` only. -/
abbrev exAN_nfState (p : ℕ) (i : Fin 2) : Type :=
  ∀ j : Fin (exAM_terms p i).length, exAN_termState p (exAM_terms p i)[j]

/-- The explicit finite system of the normal form: the product of the systems of the terms of
`exAM_terms p i`, with output the sum of their outputs (Lemma `mod:lem-kernel-operations`). -/
noncomputable def exAN_nfSys (p : ℕ) (i : Fin 2) :
    cubAL_StateSys 2 (exAN_nfState p i) (ZMod (2 ^ p)) :=
  cubAL_combSys (R := fun _ ↦ ZMod (2 ^ p))
    (fun j : Fin (exAM_terms p i).length ↦ exAN_termSys p (exAM_terms p i)[j]) fun o ↦ ∑ j, o j

/-- The initial state of the normal-form system. -/
noncomputable def exAN_nfInit (p : ℕ) (i : Fin 2) : exAN_nfState p i :=
  fun j ↦ exAN_termInit p (exAM_terms p i)[j]

/-- The normal-form system produces the normal form `exAM_nf p i` of stage ExAM. -/
theorem exAN_nfSys_gen (p : ℕ) (i : Fin 2) :
    cubAL_Gen (exAN_nfSys p i) (exAN_nfInit p i) (exAM_nf p i) := by
  have h := cubAL_combSys_gen (R := fun _ ↦ ZMod (2 ^ p))
    (fun j : Fin (exAM_terms p i).length ↦ exAN_termSys p (exAM_terms p i)[j])
    (fun o : (Fin (exAM_terms p i).length → ZMod (2 ^ p)) ↦ ∑ j, o j) (exAN_nfInit p i)
    (fun j ↦ exAM_termVal (exAM_terms p i)[j])
    (fun j ↦ exAN_termSys_gen p _ (exAM_terms_WF p i _ (List.getElem_mem _)))
  have e : (fun n : Fin 2 → ℕ ↦
      ∑ j : Fin (exAM_terms p i).length, exAM_termVal (exAM_terms p i)[j] n) =
        exAM_nf p i := by
    funext n
    simp only [exAM_nf]
    exact Fin.sum_univ_fun_getElem (exAM_terms p i) fun T ↦ exAM_termVal T n
  rw [← e]
  exact h

/-- The normal-form system produces the residues modulo `2^p` of the coefficients of
`v^m q^k` of the integral series `𝒟P_L/P_L` at `L = 2m + 5` (stage ExAM, `exAM_normal_form`):
the joint two-index array of the Euler derivative before the normalisation by `L^{-3}`. -/
theorem exAN_nfSys_gen_logder (p : ℕ) (i : Fin 2) :
    cubAL_Gen (exAN_nfSys p i) (exAN_nfInit p i)
      (fun n ↦ ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (exAL_logderZ (2 * n 0 + 5) i) : ℤ) : ZMod (2 ^ p))) := by
  have e : (fun n : Fin 2 → ℕ ↦ ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
      (exAL_logderZ (2 * n 0 + 5) i) : ℤ) : ZMod (2 ^ p))) = exAM_nf p i :=
    funext fun n ↦ exAM_normal_form p i n
  rw [e]
  exact exAN_nfSys_gen p i

/-! ### Cardinality bounds -/

/-- The bound `(2^p)^{greenCard^{g_T} · relCard}` on the number of states of the system of a
term (stage ExAD's count `|R|^{|S_w| · |S_W| · |S_rel|}` with `|S_w| = 1`). -/
def exAN_termBound (p : ℕ) (T : exAM_Term p) : ℕ :=
  (2 ^ p) ^ (exAN_greenCard p ^ T.g *
    cubAM_relCard (exAD_argRel (b := 2) (d := T.d) T.rel
      (exAD_prodForms (k := fun _ ↦ 5) T.arg) 9))

/-- The system of a term has at most `exAN_termBound p T` states. -/
theorem exAN_termState_card_le (p : ℕ) (T : exAM_Term p) :
    Nat.card (exAN_termState p T) ≤ exAN_termBound p T := by
  rw [Nat.card_fun, Nat.card_zmod, exAN_termDom, Nat.card_prod, Nat.card_prod, Nat.card_unique,
    one_mul, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin T.g), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := cubAM_RelState _), cubAM_card_relState, exAN_termBound]
  exact Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (exAN_greenState_card_le p) _))

/-- The bound `∏_{T ∈ exAM_terms p i} exAN_termBound p T` on the number of states of the
normal-form system. -/
noncomputable def exAN_nfBound (p : ℕ) (i : Fin 2) : ℕ :=
  ((exAM_terms p i).map (exAN_termBound p)).prod

/-- The normal-form system has at most `exAN_nfBound p i` states. -/
theorem exAN_nfState_card_le (p : ℕ) (i : Fin 2) :
    Nat.card (exAN_nfState p i) ≤ exAN_nfBound p i := by
  rw [Nat.card_pi, exAN_nfBound, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_le_prod fun j _ ↦ exAN_termState_card_le p _

end Ising3D
