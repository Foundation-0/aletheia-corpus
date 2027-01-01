import Ising.PaperII.Automata.Energy.Term

/-!
# Stage AO, part 4: the finite state systems of `E_n mod 2^p` and `h_n mod 2^p`

End of the proof of Theorem `mod:automaticity` of `manuscript/cubic_ising_ams.tex`
(tex 2966-2995).

* `L_n = 2n + 3` is odd and `L_{n + 2^{p-1}} ≡ L_n (mod 2^p)`, hence `L_n^{-3} mod 2^p`
  (`cubAO_Linv`) is periodic in `n` (`cubAO_Linv_periodic`); the residue system
  `cubAO_LinvSys p` produces it (Lemma `mod:lem-kernel-operations`).
* `E_n ∈ ℤ` (stage AB) has the residue `cubAO_Emod p n = E_n mod 2^p`; by eq.
  `mod:eq-bulk-torus` (stage AN) it is the normal form times `L_n^{-3}` (`cubAO_Emod_eq_nf`).
* `cubAO_ESys p`: the reachable part of the product of the normal-form system and the residue
  system of `L_n^{-3}`, output the product; it produces `E_n mod 2^p` and is padding-invariant.
* `h_n = E_{n+1}`; as in the paper the shift is a bounded affine sum of the automatic weight
  `E_m mod 2^p` over the single auxiliary index `m = n + 1` (`cubAO_hRel`);
  `cubAO_hSys p` is the reachable part of that summation system.
* Explicit cardinality bounds `cubAO_EBound p`, `cubAO_hBound p`, functions of `p` and of the
  fixed local data only.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The periodic factor `L_n^{-3} mod 2^p` -/

/-- `L_n^{-3} mod 2^p` with `L_n = 2n + 3` (the inverse in `ZMod (2^p)`; `L_n` is a unit). -/
def cubAO_Linv (p n : ℕ) : ZMod (2 ^ p) :=
  (((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3)⁻¹

/-- `L_n = 2n + 3` is odd. -/
theorem cubAO_L_odd (n : ℕ) : Odd (2 * n + 3) :=
  ⟨n + 1, by ring⟩

/-- `L_n^3` is a unit modulo `2^p`. -/
theorem cubAO_L_isUnit (p n : ℕ) : IsUnit (((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3) :=
  (cubAN_isUnit_L p n).pow 3

/-- `L_n^3 · L_n^{-3} = 1` modulo `2^p`. -/
theorem cubAO_L_mul_Linv (p n : ℕ) :
    ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3 * cubAO_Linv p n = 1 :=
  ZMod.mul_inv_of_unit _ (cubAO_L_isUnit p n)

/-- `L_{n + 2^{p-1}} ≡ L_n (mod 2^p)` (tex 2969-2970; for `p = 0` both sides lie in the zero
ring). -/
theorem cubAO_L_periodic (p n : ℕ) :
    ((2 * (n + 2 ^ (p - 1)) + 3 : ℕ) : ZMod (2 ^ p)) = ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) := by
  have h : 2 * (n + 2 ^ (p - 1)) + 3 = (2 * n + 3) + 2 * 2 ^ (p - 1) := by ring
  have hdvd : 2 ^ p ∣ 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    exact pow_dvd_pow 2 (by omega)
  rw [h, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero]

/-- `L_n^{-3} mod 2^p` is periodic in `n` with period `2^{p-1}` (tex 2969-2971). -/
theorem cubAO_Linv_periodic (p n : ℕ) : cubAO_Linv p (n + 2 ^ (p - 1)) = cubAO_Linv p n := by
  rw [cubAO_Linv, cubAO_L_periodic, cubAO_Linv]

/-- The residue system of `L_n^{-3} mod 2^p` (Lemma `mod:lem-kernel-operations`): the residue
of `n` modulo `2^p` is assembled from the digits, and the output is `((2r + 3)^3)⁻¹`. -/
def cubAO_LinvSys (p : ℕ) : cubAL_StateSys 1 (ZMod (2 ^ p) × ZMod (2 ^ p)) (ZMod (2 ^ p)) :=
  cubAO_linSys p (fun _ ↦ 1) fun x ↦ ((2 * x + 3) ^ 3)⁻¹

/-- The residue system produces `n ↦ L_n^{-3} mod 2^p`. -/
theorem cubAO_LinvSys_gen (p : ℕ) :
    cubAL_Gen (cubAO_LinvSys p) (cubAO_linInit p) (cubAL_ofSeq (cubAO_Linv p)) := by
  have h := cubAO_linSys_gen (d := 1) p (fun _ ↦ 1) fun x : ZMod (2 ^ p) ↦ ((2 * x + 3) ^ 3)⁻¹
  intro ℓ n hn
  rw [cubAO_LinvSys, h ℓ n hn]
  simp [cubAL_ofSeq, cubAO_Linv]

/-- The residue system of `L_n^{-3}` is padding-invariant. -/
theorem cubAO_LinvSys_padInv (p : ℕ) : cubAL_PadInv (cubAO_LinvSys p) :=
  cubAO_linSys_padInv p _ _

/-! ### The residues of `E_n` and `h_n` -/

/-- The integer `E_n` (stage AB proves `E_n ∈ ℤ`; this is the numerator of the rational
`E_n`). -/
noncomputable def cubAO_Eint (n : ℕ) : ℤ :=
  (cubAB_E n).num

/-- `E_n` is the integer `cubAO_Eint n`. -/
theorem cubAO_Eint_spec (n : ℕ) : cubAB_E n = (cubAO_Eint n : ℚ) := by
  obtain ⟨k, hk⟩ := cubAB_E_int n
  rw [cubAO_Eint, hk, Rat.num_intCast]

/-- The integer `h_n` (stage AB proves `h_n ∈ ℤ`; this is the numerator of the rational
`h_n`). -/
noncomputable def cubAO_hint (n : ℕ) : ℤ :=
  (cubAB_h n).num

/-- `h_n` is the integer `cubAO_hint n`. -/
theorem cubAO_hint_spec (n : ℕ) : cubAB_h n = (cubAO_hint n : ℚ) := by
  obtain ⟨k, hk⟩ := cubAB_h_int n
  rw [cubAO_hint, hk, Rat.num_intCast]

/-- `h_n = E_{n+1}` as integers (Definition 2.4, stage AB). -/
theorem cubAO_hint_eq (n : ℕ) : cubAO_hint n = cubAO_Eint (n + 1) := by
  rw [cubAO_hint, cubAO_Eint, cubAB_E_succ]

/-- The residue `E_n mod 2^p`. -/
noncomputable def cubAO_Emod (p n : ℕ) : ZMod (2 ^ p) :=
  (cubAO_Eint n : ZMod (2 ^ p))

/-- The residue `h_n mod 2^p`. -/
noncomputable def cubAO_hmod (p n : ℕ) : ZMod (2 ^ p) :=
  (cubAO_hint n : ZMod (2 ^ p))

/-- If `E_n = k ∈ ℤ`, then `cubAO_Emod p n` is the residue of `k` modulo `2^p`. -/
theorem cubAO_Emod_spec (p n : ℕ) (k : ℤ) (hk : cubAB_E n = k) :
    cubAO_Emod p n = (k : ZMod (2 ^ p)) := by
  have h : cubAO_Eint n = k := by exact_mod_cast (cubAO_Eint_spec n).symm.trans hk
  rw [cubAO_Emod, h]

/-- If `h_n = k ∈ ℤ`, then `cubAO_hmod p n` is the residue of `k` modulo `2^p`. -/
theorem cubAO_hmod_spec (p n : ℕ) (k : ℤ) (hk : cubAB_h n = k) :
    cubAO_hmod p n = (k : ZMod (2 ^ p)) := by
  have h : cubAO_hint n = k := by exact_mod_cast (cubAO_hint_spec n).symm.trans hk
  rw [cubAO_hmod, h]

/-- `h_n mod 2^p = E_{n+1} mod 2^p`. -/
theorem cubAO_hmod_eq (p n : ℕ) : cubAO_hmod p n = cubAO_Emod p (n + 1) := by
  rw [cubAO_hmod, cubAO_Emod, cubAO_hint_eq]

/-- `E_n ≡ L_n^{-3} [zⁿ] z P_{T_{L_n}}'/P_{T_{L_n}} (mod 2^p)`, the latter in the normal form of
stage AN (eq. `mod:eq-bulk-torus`, tex 2966-2973). -/
theorem cubAO_Emod_eq_nf (p n : ℕ) : cubAO_Emod p n = cubAN_nf p n * cubAO_Linv p n := by
  rw [← cubAN_energy_nf p n (cubAO_Eint n) (cubAO_Eint_spec n), mul_assoc, cubAO_L_mul_Linv,
    mul_one, cubAO_Emod]

/-! ### The system of `E_n mod 2^p` -/

/-- The states of the product of the normal-form system and the residue system of
`L_n^{-3}`. -/
def cubAO_ERawState (p : ℕ) : Type :=
  cubAO_nfState p × (ZMod (2 ^ p) × ZMod (2 ^ p))

/-- Equality of states of the product system is decidable. -/
noncomputable instance cubAO_ERawState_decEq (p : ℕ) : DecidableEq (cubAO_ERawState p) :=
  inferInstanceAs (DecidableEq (cubAO_nfState p × (ZMod (2 ^ p) × ZMod (2 ^ p))))

/-- The product system has finitely many states. -/
noncomputable instance cubAO_ERawState_fintype (p : ℕ) : Fintype (cubAO_ERawState p) :=
  inferInstanceAs (Fintype (cubAO_nfState p × (ZMod (2 ^ p) × ZMod (2 ^ p))))

/-- The product of the normal-form system and the residue system of `L_n^{-3}`, with output the
product of the outputs (tex 2966-2973). -/
noncomputable def cubAO_ERawSys (p : ℕ) :
    cubAL_StateSys 1 (cubAO_ERawState p) (ZMod (2 ^ p)) :=
  cubAL_pairSys (cubAO_nfSys p) (cubAO_LinvSys p) fun a b ↦ a * b

/-- The initial state of the product system. -/
noncomputable def cubAO_ERawInit (p : ℕ) : cubAO_ERawState p :=
  (cubAO_nfInit p, cubAO_linInit p)

/-- The product system produces `n ↦ E_n mod 2^p`. -/
theorem cubAO_ERawSys_gen (p : ℕ) :
    cubAL_Gen (cubAO_ERawSys p) (cubAO_ERawInit p) (cubAL_ofSeq (cubAO_Emod p)) := by
  have h := cubAL_pairSys_gen (cubAO_nfSys p) (cubAO_LinvSys p) (fun a b ↦ a * b) _ _
    (cubAO_nfSys_gen p) (cubAO_LinvSys_gen p)
  have e : (fun n ↦ cubAL_ofSeq (cubAN_nf p) n * cubAL_ofSeq (cubAO_Linv p) n) =
      cubAL_ofSeq (cubAO_Emod p) := by
    funext n
    simp only [cubAL_ofSeq]
    rw [cubAO_Emod_eq_nf]
  rw [← e]
  exact h

/-- The state set of the system of `E_n mod 2^p`: the states of the product system reachable
from its initial state. It depends only on `p`. -/
abbrev cubAO_EState (p : ℕ) : Type :=
  cubAO_Reach (cubAO_ERawSys p) (cubAO_ERawInit p)

/-- **The finite state system of `E_n mod 2^p`** (Theorem `mod:automaticity`): the reachable
part of `cubAO_ERawSys p`. -/
noncomputable def cubAO_ESys (p : ℕ) : cubAL_StateSys 1 (cubAO_EState p) (ZMod (2 ^ p)) :=
  cubAO_reachSys (cubAO_ERawSys p) (cubAO_ERawInit p)

/-- The distinguished state of the system of `E_n mod 2^p`. -/
noncomputable def cubAO_EInit (p : ℕ) : cubAO_EState p :=
  cubAO_reachInit (cubAO_ERawSys p) (cubAO_ERawInit p)

/-- The system of `E_n mod 2^p` produces `n ↦ E_n mod 2^p`. -/
theorem cubAO_ESys_gen (p : ℕ) :
    cubAL_Gen (cubAO_ESys p) (cubAO_EInit p) (cubAL_ofSeq (cubAO_Emod p)) :=
  cubAO_reachSys_gen _ _ (cubAO_ERawSys_gen p)

/-- The system of `E_n mod 2^p` is padding-invariant (eq. `mod:eq-output-zero`). -/
theorem cubAO_ESys_padInv (p : ℕ) : cubAL_PadInv (cubAO_ESys p) :=
  cubAO_reachSys_padInv _ _ (cubAO_ERawSys_gen p)

/-! ### The system of `h_n mod 2^p` -/

/-- The affine form `-1 - n + m` on `(n, m) ∈ ℕ²`. -/
def cubAO_hForm : cubAM_AffForm 2 :=
  ⟨-1, ![-1, 1]⟩

/-- The affine relation `m = n + 1` on `(n, m) ∈ ℕ²` (tex 2989-2994). -/
def cubAO_hRel : cubAM_AffRel 2 :=
  .eqZero cubAO_hForm

/-- `(n, m) ∈ cubAO_hRel` if and only if `m = n + 1`. -/
theorem cubAO_holds_hRel (n : ℕ) (x : Fin 1 → ℕ) :
    cubAM_Holds cubAO_hRel (Fin.cons n x) ↔ x 0 = n + 1 := by
  simp only [cubAO_hRel, cubAM_Holds, cubAM_formEval, cubAO_hForm, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.cons_zero, Fin.cons_one]
  omega

/-- The fibres of `cubAO_hRel` satisfy the bound `m ≤ 1 · (n + 1)`. -/
theorem cubAO_hRel_bound (n : ℕ) (x : Fin 1 → ℕ) (h : cubAM_Holds cubAO_hRel (Fin.cons n x))
    (i : Fin 1) : x i ≤ 1 * (n + 1) := by
  rw [cubAO_holds_hRel] at h
  rw [Subsingleton.elim i 0, h, one_mul]

/-- The bounded affine sum of `E_m mod 2^p` over the single index `m = n + 1` is
`h_n mod 2^p`. -/
theorem cubAO_affSum_hRel (p n : ℕ) :
    cubAM_affSum cubAO_hRel (fun m : Fin 2 → ℕ ↦ cubAL_ofSeq (cubAO_Emod p) fun _ ↦ m 1) n =
      cubAO_hmod p n := by
  rw [cubAM_affSum_def]
  have hs : {x : Fin 1 → ℕ | cubAM_Holds cubAO_hRel (Fin.cons n x)} = {fun _ ↦ n + 1} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, cubAO_holds_hRel]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0, h]
    · rintro rfl
      rfl
  rw [hs, finsum_mem_singleton, cubAO_hmod_eq]
  rfl

/-- The states of the bounded affine summation system of `h_n`: row vectors over the joint
states of the (projected) product system of `E` and the recognizer of `m = n + 1`. -/
abbrev cubAO_hRawState (p : ℕ) : Type :=
  cubAO_ERawState p × cubAM_RelState cubAO_hRel → ZMod (2 ^ p)

/-- The bounded affine summation system of `h_n = ∑_{m = n + 1} E_m` modulo `2^p`
(Theorem `mod:thm-affine-sums` with fibre bound `1` and `a = 1`, tex 2989-2994). -/
noncomputable def cubAO_hRawSys (p : ℕ) :
    cubAL_StateSys 1 (cubAO_hRawState p) (ZMod (2 ^ p)) :=
  cubAM_affSumSys (cubAL_projSys (fun _ : Fin 1 ↦ (1 : Fin 2)) (cubAO_ERawSys p)) cubAO_hRel 1

/-- The initial row vector of the summation system of `h_n`. -/
noncomputable def cubAO_hRawInit (p : ℕ) : cubAO_hRawState p :=
  cubAM_affSumInit (cubAO_ERawInit p) cubAO_hRel

/-- The summation system produces `n ↦ h_n mod 2^p`. -/
theorem cubAO_hRawSys_gen (p : ℕ) :
    cubAL_Gen (cubAO_hRawSys p) (cubAO_hRawInit p) (cubAL_ofSeq (cubAO_hmod p)) := by
  have hw := cubAL_projSys_gen (fun _ : Fin 1 ↦ (1 : Fin 2)) (cubAO_ERawSys p)
    (cubAO_ERawInit p) (cubAO_ERawSys_gen p)
  have h := cubAM_affSum_gen (cubAL_projSys (fun _ : Fin 1 ↦ (1 : Fin 2)) (cubAO_ERawSys p))
    (cubAO_ERawInit p) hw cubAO_hRel 1 cubAO_hRel_bound 1 (by norm_num)
  have e : cubAM_affSum cubAO_hRel
      (fun m : Fin 2 → ℕ ↦ cubAL_ofSeq (cubAO_Emod p) fun _ ↦ m 1) = cubAO_hmod p :=
    funext (cubAO_affSum_hRel p)
  rw [e] at h
  exact h

/-- The state set of the system of `h_n mod 2^p`: the reachable row vectors. It depends only
on `p`. -/
abbrev cubAO_hState (p : ℕ) : Type :=
  cubAO_Reach (cubAO_hRawSys p) (cubAO_hRawInit p)

/-- **The finite state system of `h_n mod 2^p`** (Theorem `mod:automaticity`, last assertion):
the reachable part of `cubAO_hRawSys p`. -/
noncomputable def cubAO_hSys (p : ℕ) : cubAL_StateSys 1 (cubAO_hState p) (ZMod (2 ^ p)) :=
  cubAO_reachSys (cubAO_hRawSys p) (cubAO_hRawInit p)

/-- The distinguished state of the system of `h_n mod 2^p`. -/
noncomputable def cubAO_hInit (p : ℕ) : cubAO_hState p :=
  cubAO_reachInit (cubAO_hRawSys p) (cubAO_hRawInit p)

/-- The system of `h_n mod 2^p` produces `n ↦ h_n mod 2^p`. -/
theorem cubAO_hSys_gen (p : ℕ) :
    cubAL_Gen (cubAO_hSys p) (cubAO_hInit p) (cubAL_ofSeq (cubAO_hmod p)) :=
  cubAO_reachSys_gen _ _ (cubAO_hRawSys_gen p)

/-- The system of `h_n mod 2^p` is padding-invariant. -/
theorem cubAO_hSys_padInv (p : ℕ) : cubAL_PadInv (cubAO_hSys p) :=
  cubAO_reachSys_padInv _ _ (cubAO_hRawSys_gen p)

/-! ### Cardinality bounds -/

/-- The bound `cubAO_nfBound p · (2^p)^2` on the number of states of the system of
`E_n mod 2^p`. -/
noncomputable def cubAO_EBound (p : ℕ) : ℕ :=
  cubAO_nfBound p * (2 ^ p) ^ 2

/-- The bound `(2^p)^{cubAO_EBound p · cubAM_relCard cubAO_hRel}` on the number of states of the
system of `h_n mod 2^p`. -/
noncomputable def cubAO_hBound (p : ℕ) : ℕ :=
  (2 ^ p) ^ (cubAO_EBound p * cubAM_relCard cubAO_hRel)

/-- The product system of `E` has at most `cubAO_EBound p` states. -/
theorem cubAO_ERawState_card_le (p : ℕ) : Nat.card (cubAO_ERawState p) ≤ cubAO_EBound p := by
  rw [cubAO_ERawState, Nat.card_prod, cubAO_linSys_card]
  exact Nat.mul_le_mul_right _ (cubAO_nfState_card_le p)

/-- The system of `E_n mod 2^p` has at most `cubAO_EBound p` states. -/
theorem cubAO_EState_card_le (p : ℕ) : Nat.card (cubAO_EState p) ≤ cubAO_EBound p :=
  (cubAO_Reach_card_le _ _).trans (cubAO_ERawState_card_le p)

/-- The summation system of `h` has at most `cubAO_hBound p` states. -/
theorem cubAO_hRawState_card_le (p : ℕ) : Nat.card (cubAO_hRawState p) ≤ cubAO_hBound p := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_prod,
    Nat.card_eq_fintype_card (α := cubAM_RelState _), cubAM_card_relState]
  exact Nat.pow_le_pow_right (by positivity)
    (Nat.mul_le_mul_right _ (cubAO_ERawState_card_le p))

/-- The system of `h_n mod 2^p` has at most `cubAO_hBound p` states. -/
theorem cubAO_hState_card_le (p : ℕ) : Nat.card (cubAO_hState p) ≤ cubAO_hBound p :=
  (cubAO_Reach_card_le _ _).trans (cubAO_hRawState_card_le p)

end Ising3D
