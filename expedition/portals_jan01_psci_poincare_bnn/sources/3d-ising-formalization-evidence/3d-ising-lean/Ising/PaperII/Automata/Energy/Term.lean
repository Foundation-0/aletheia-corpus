import Ising.PaperII.Automata.Energy.Green

/-!
# Stage AO, part 3: explicit systems for the normal form of stage AN

Proof of Theorem `mod:automaticity` of `manuscript/cubic_ising_ams.tex` (tex 2946-2965): for
each fixed combinatorial choice (a term `T` of stage AN's explicit list `cubAN_terms p`), the
product of Green coefficients is automatic by Theorem `mod:thm-rational` and Lemma
`mod:lem-kernel-operations`; multiplied by the fixed coefficient and the residue of the Euler
multiplier it remains automatic; and Theorem `mod:thm-affine-sums` (in the form of Corollary
`mod:cor-affine-arguments`, stage AM) proves automaticity after summation over the cell
coordinates and coefficient degrees. Finitely many choices are then summed.

* `cubAO_wSys p T`: the weight system of `(n, x) ↦ coef_T · mult_T(n, x) mod 2^p` (a residue
  system of the affine Euler multiplier);
* `cubAO_termSys p T`: stage AM's explicit system `cubAM_argSys` for the term, built from the
  weight system, the product of copies of the Green Cartier system `cubAO_greenSys p` (one per
  Green factor) and the carry recognizer of the extended affine relation; it produces
  `n ↦ ∑_{x : (n, x) ∈ S_T} coef_T · mult_T · ∏_a ĝ(arg_a) mod 2^p` (`cubAO_termSys_gen`);
* `cubAO_nfSys p`: the product of the term systems with output the sum; it produces the normal
  form `cubAN_nf p n`, i.e. `[zⁿ] z P_{T_{L_n}}'/P_{T_{L_n}} mod 2^p` (`cubAO_nfSys_gen`);
* cardinality bounds `cubAO_termState_card_le`, `cubAO_nfState_card_le`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

/-! ### One term of the normal form -/

/-- The weight system of a normal-form term: the residue system of the affine Euler multiplier
`mult_T`, with output `coef_T · mult_T(n, x) mod 2^p`. -/
def cubAO_wSys (p : ℕ) (T : cubAN_Term) :
    cubAL_StateSys (T.d + 1) (ZMod (2 ^ p) × ZMod (2 ^ p)) (ZMod (2 ^ p)) :=
  cubAO_linSys p T.mult.coef fun x ↦ (T.coef : ZMod (2 ^ p)) * ((T.mult.const : ZMod (2 ^ p)) + x)

/-- The weight system produces `(n, x) ↦ coef_T · mult_T(n, x) mod 2^p`. -/
theorem cubAO_wSys_gen (p : ℕ) (T : cubAN_Term) :
    cubAL_Gen (cubAO_wSys p T) (cubAO_linInit p)
      (fun m ↦ ((T.coef * cubAM_formEval T.mult m : ℤ) : ZMod (2 ^ p))) := by
  have h := cubAO_linSys_gen p T.mult.coef
    fun x ↦ (T.coef : ZMod (2 ^ p)) * ((T.mult.const : ZMod (2 ^ p)) + x)
  intro ℓ n hn
  rw [cubAO_wSys, h ℓ n hn]
  simp only [cubAM_formEval]
  push_cast
  rfl

/-- The Green factor arrays of a term modulo `2^p`: `y ↦ ĝ_{lab_T a}(y) mod 2^p` on `ℤ⁴`. -/
noncomputable def cubAO_G (p : ℕ) (T : cubAN_Term) (a : Fin T.g) (y : Fin 4 → ℤ) :
    ZMod (2 ^ p) :=
  ((cubAN_ghat (T.lab a) y : ℤ) : ZMod (2 ^ p))

/-- The joint states of a term: a state of the weight system, one state of the Green Cartier
system for each of the `g_T` Green factors, and a state of the carry recognizer of the extended
affine relation (stage AM's `cubAM_argRel`). -/
def cubAO_termDom (p : ℕ) (T : cubAN_Term) : Type :=
  ((ZMod (2 ^ p) × ZMod (2 ^ p)) × (Fin T.g → cubAL_numState p (cubAL_greenBound p))) ×
    cubAM_RelState (cubAM_argRel T.rel (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5)

set_option synthInstance.maxSize 2000 in
/-- Equality of joint states of a term is decidable. -/
instance cubAO_termDom_decEq (p : ℕ) (T : cubAN_Term) : DecidableEq (cubAO_termDom p T) :=
  inferInstanceAs (DecidableEq (((ZMod (2 ^ p) × ZMod (2 ^ p)) ×
    (Fin T.g → cubAL_numState p (cubAL_greenBound p))) ×
      cubAM_RelState (cubAM_argRel T.rel (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5)))

/-- The joint states of a term form a finite set. -/
noncomputable instance cubAO_termDom_fintype (p : ℕ) (T : cubAN_Term) :
    Fintype (cubAO_termDom p T) :=
  inferInstanceAs (Fintype (((ZMod (2 ^ p) × ZMod (2 ^ p)) ×
    (Fin T.g → cubAL_numState p (cubAL_greenBound p))) ×
      cubAM_RelState (cubAM_argRel T.rel (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5)))

/-- The state set of the system of a term: row vectors over the joint states (Theorem
`mod:thm-affine-sums`, tex 2696-2754). -/
abbrev cubAO_termState (p : ℕ) (T : cubAN_Term) : Type :=
  cubAO_termDom p T → ZMod (2 ^ p)

/-- The explicit finite system of a normal-form term (Corollary `mod:cor-affine-arguments` with
fibre bound `2`, argument bound `5` and `a = 3`, so `max(2, 5) < 2^3`). -/
noncomputable def cubAO_termSys (p : ℕ) (T : cubAN_Term) :
    cubAL_StateSys 1 (cubAO_termState p T) (ZMod (2 ^ p)) :=
  cubAM_argSys (cubAO_wSys p T) (cubAM_prodSys (k := fun _ : Fin T.g ↦ 4) fun _ ↦ cubAO_greenSys p)
    T.rel (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5 3

/-- The initial row vector of the system of a term. -/
noncomputable def cubAO_termInit (p : ℕ) (T : cubAN_Term) : cubAO_termState p T :=
  cubAM_argInit (cubAO_linInit p) (fun a ↦ cubAO_greenInit p (T.lab a)) T.rel
    (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5

/-- The value of a term as the bounded affine sum of the weight times the packed product of the
Green arrays at the packed arguments. -/
theorem cubAO_termValMod_eq (p : ℕ) (T : cubAN_Term) :
    cubAN_termValMod p T = cubAM_affSum T.rel (fun m ↦
      ((T.coef * cubAM_formEval T.mult m : ℤ) : ZMod (2 ^ p)) *
        cubAM_prodArg (cubAO_G p T)
          fun t ↦ cubAM_formEval (cubAM_prodForms (k := fun _ ↦ 4) T.arg t) m) := by
  funext n
  unfold cubAN_termValMod
  congr 1
  funext m
  rw [cubAM_prodArg_forms, cubAN_termWeight]
  push_cast [cubAO_G]
  rfl

/-- For a well-formed term, the system `cubAO_termSys p T` produces the residue modulo `2^p` of
the term value `n ↦ ∑_{x : (n, x) ∈ S_T} coef_T · mult_T(n, x) · ∏_a ĝ_{lab_T a}(arg_a(n, x))`
(proof of Theorem `mod:automaticity`, tex 2946-2965). -/
theorem cubAO_termSys_gen (p : ℕ) (T : cubAN_Term) (hT : cubAN_termWF T) :
    cubAL_Gen (cubAO_termSys p T) (cubAO_termInit p T) (cubAL_ofSeq (cubAN_termValMod p T)) := by
  have hW := cubAM_prodSys_gen (k := fun _ : Fin T.g ↦ 4) (fun _ ↦ cubAO_greenSys p)
    (fun a ↦ cubAO_greenInit p (T.lab a)) (cubAO_G p T) (fun a ↦ cubAO_ghat_gen p (T.lab a))
  rw [cubAO_termValMod_eq]
  refine cubAM_argSys_gen (cubAO_wSys p T) (cubAO_linInit p) (cubAO_wSys_gen p T) _ _ hW T.rel 2
    (fun n x h ↦ (hT n x h).1) (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5 ?_ 3 (by norm_num)
  intro n x hS hne t
  rw [cubAM_prodArg_forms] at hne
  have hup := (hT n x hS).2.2 (finSigmaFinEquiv.symm t).1 (finSigmaFinEquiv.symm t).2
  refine ⟨?_, by push_cast; exact hup⟩
  by_contra hneg
  apply hne
  rw [Finset.prod_eq_zero (Finset.mem_univ (finSigmaFinEquiv.symm t).1), mul_zero]
  have hn' : ¬ ∀ j, 0 ≤ cubAM_formEval (T.arg (finSigmaFinEquiv.symm t).1 j) (Fin.cons n x) :=
    fun hall ↦ hneg (hall _)
  simp only [cubAO_G, cubAN_ghat, hn', ↓reduceIte, Int.cast_zero]

/-! ### The normal form: the sum over the finitely many terms -/

/-- The state set of the normal-form system: one state of every term system. -/
abbrev cubAO_nfState (p : ℕ) : Type :=
  ∀ j : Fin (cubAN_terms p).length, cubAO_termState p (cubAN_terms p)[j]

/-- The explicit finite system of the normal form: the product of the systems of the terms of
`cubAN_terms p`, with output the sum of their outputs (Lemma `mod:lem-kernel-operations`). -/
noncomputable def cubAO_nfSys (p : ℕ) : cubAL_StateSys 1 (cubAO_nfState p) (ZMod (2 ^ p)) :=
  cubAL_combSys (R := fun _ ↦ ZMod (2 ^ p))
    (fun j : Fin (cubAN_terms p).length ↦ cubAO_termSys p (cubAN_terms p)[j]) fun o ↦ ∑ j, o j

/-- The initial state of the normal-form system. -/
noncomputable def cubAO_nfInit (p : ℕ) : cubAO_nfState p :=
  fun j ↦ cubAO_termInit p (cubAN_terms p)[j]

/-- The normal-form system produces `n ↦ cubAN_nf p n`, the residue modulo `2^p` of
`[zⁿ] z P_{T_{L_n}}'/P_{T_{L_n}}` (stage AN). -/
theorem cubAO_nfSys_gen (p : ℕ) :
    cubAL_Gen (cubAO_nfSys p) (cubAO_nfInit p) (cubAL_ofSeq (cubAN_nf p)) := by
  have h := cubAL_combSys_gen (R := fun _ ↦ ZMod (2 ^ p))
    (fun j : Fin (cubAN_terms p).length ↦ cubAO_termSys p (cubAN_terms p)[j])
    (fun o : (Fin (cubAN_terms p).length → ZMod (2 ^ p)) ↦ ∑ j, o j) (cubAO_nfInit p)
    (fun j ↦ cubAL_ofSeq (cubAN_termValMod p (cubAN_terms p)[j]))
    (fun j ↦ cubAO_termSys_gen p _ (cubAN_terms_WF p _ (List.getElem_mem _)).1)
  have e : (fun n : Fin 1 → ℕ ↦
      ∑ j : Fin (cubAN_terms p).length, cubAL_ofSeq (cubAN_termValMod p (cubAN_terms p)[j]) n) =
        cubAL_ofSeq (cubAN_nf p) := by
    funext n
    simp only [cubAL_ofSeq, cubAN_nf]
    exact Fin.sum_univ_fun_getElem (cubAN_terms p) fun T ↦ cubAN_termValMod p T (n 0)
  rw [← e]
  exact h

/-! ### Cardinality bounds -/

/-- The bound `(2^p)^{(18μ_p + 1)(36μ_p + 1)^3}` on the number of states of the Green Cartier
system. -/
def cubAO_greenCard (p : ℕ) : ℕ :=
  (2 ^ p) ^ ((18 * cubAL_mu p + 1) * (36 * cubAL_mu p + 1) ^ 3)

/-- The bound `(2^p)^{(2^p)^2 · greenCard^{g_T} · relCard}` on the number of states of the system
of a term (stage AM's count `|R|^{|S_w| · |S_rel|}`). -/
def cubAO_termBound (p : ℕ) (T : cubAN_Term) : ℕ :=
  (2 ^ p) ^ ((2 ^ p) ^ 2 * cubAO_greenCard p ^ T.g *
    cubAM_relCard (cubAM_argRel T.rel (cubAM_prodForms (k := fun _ ↦ 4) T.arg) 5))

/-- The system of a term has at most `cubAO_termBound p T` states. -/
theorem cubAO_termState_card_le (p : ℕ) (T : cubAN_Term) :
    Nat.card (cubAO_termState p T) ≤ cubAO_termBound p T := by
  rw [Nat.card_fun, Nat.card_zmod, cubAO_termDom, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin T.g), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := cubAM_RelState _), cubAM_card_relState, cubAO_termBound]
  refine Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ ?_)
  rw [sq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cubAO_greenState_card_le p) _)

/-- The bound `∏_{T ∈ cubAN_terms p} cubAO_termBound p T` on the number of states of the
normal-form system. -/
noncomputable def cubAO_nfBound (p : ℕ) : ℕ :=
  ((cubAN_terms p).map (cubAO_termBound p)).prod

/-- The normal-form system has at most `cubAO_nfBound p` states. -/
theorem cubAO_nfState_card_le (p : ℕ) : Nat.card (cubAO_nfState p) ≤ cubAO_nfBound p := by
  rw [Nat.card_pi, cubAO_nfBound, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_le_prod fun j _ ↦ cubAO_termState_card_le p _

end Ising3D
