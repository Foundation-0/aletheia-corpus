import Ising.PaperII.MagneticField.CartierSystems.Term
import Ising.PaperII.MagneticField.Transforms.Main

/-!
# Stage ExAN, part 3: the finite state systems of the arrays `h_{i,k}` and `a_{m,k}` mod `2^p`

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, end of the
proof of Theorem `field:local-auto` (b), tex l.4089: "The size `L = 2m + 5` is chosen only after
the differentiation; it is odd, so multiplication by `L^{-3}` is periodic modulo `2^p`. It
gives exactly the normalized stable coefficient by locality. This proves automaticity of both
Euler derivatives. For the ordinary thermal derivative, shift the thermal index by one using
the affine summation theorem."

* `exAN_Linv p (m, k) = L^{-3} mod 2^p`, `L = 2m + 5`: periodic in `m`
  (`exAN_Linv_periodic`), produced by the residue system `exAN_LinvSys p`.
* `exAN_eulZ i m k`: the coefficient of `v^m q^k` of the Euler derivative `x_i ∂_{x_i} Φ`
  (`i = 0`: `m φ_{m,k} = h_{m-1,k}`, zero for `m = 0`; `i = 1`: `k φ_{m,k} = a_{m,k}`).
  By exact stabilisation (stage ExAI) and the integral series `𝒟P_L/P_L` of stage ExAL,
  `exAN_eulZ i m k · L³ = [v^m q^k] 𝒟P_L/P_L` at `L = 2m + 5` (`exAN_eulZ_spec`), so its
  residue is the normal form of stage ExAM times `L^{-3}` (`exAN_eulArr_eq_nf`).
* `exAN_eulRawSys p i`: the product of the normal-form system and the residue system of
  `L^{-3}`; it produces the residues of the Euler coefficients (`exAN_eulRawSys_gen`).
* `exAN_aSys p`: its reachable part for `i = 1`, the system of `a_{m,k} mod 2^p`.
* `exAN_hSys p`: the reachable part of the bounded affine substitution `(i, k) ↦ (i + 1, k)`
  (stage ExAD) applied to the system for `i = 0`, the system of `h_{i,k} mod 2^p`.
* Explicit bounds `exAN_aBound p`, `exAN_hBound p`, functions of `p` and of the fixed local
  data only; final statement `exAN_local_auto` (Theorem `field:local-auto`, clause (b)).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The periodic factor `L^{-3} mod 2^p` -/

/-- `L^{-3} mod 2^p` with `L = 2m + 5`, as a two-index array in `(m, k)` (the inverse in
`ZMod (2^p)`; `L` is a unit, `exAM_isUnit_L`). -/
def exAN_Linv (p : ℕ) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  (((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p))⁻¹) ^ 3

/-- `L = 2m + 5` is odd. -/
theorem exAN_L_odd (m : ℕ) : Odd (2 * m + 5) :=
  ⟨m + 2, by ring⟩

/-- `L³ · L^{-3} = 1` modulo `2^p`. -/
theorem exAN_L_mul_Linv (p : ℕ) (n : Fin 2 → ℕ) :
    ((2 * n 0 + 5 : ℕ) : ZMod (2 ^ p)) ^ 3 * exAN_Linv p n = 1 := by
  rw [exAN_Linv, ← mul_pow, ZMod.mul_inv_of_unit _ (exAM_isUnit_L p (n 0)), one_pow]

/-- `2(m + 2^{p-1}) + 5 ≡ 2m + 5 (mod 2^p)` (for `p = 0` both sides lie in the zero ring). -/
theorem exAN_L_periodic (p m : ℕ) :
    ((2 * (m + 2 ^ (p - 1)) + 5 : ℕ) : ZMod (2 ^ p)) = ((2 * m + 5 : ℕ) : ZMod (2 ^ p)) := by
  have h : 2 * (m + 2 ^ (p - 1)) + 5 = (2 * m + 5) + 2 * 2 ^ (p - 1) := by ring
  have hdvd : 2 ^ p ∣ 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    exact pow_dvd_pow 2 (by omega)
  rw [h, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero]

/-- Multiplication by `L^{-3}` is periodic modulo `2^p` (tex l.4089): `L^{-3}` depends on
`(m, k)` only through `m`, with period `2^{p-1}`. -/
theorem exAN_Linv_periodic (p : ℕ) (n n₁ : Fin 2 → ℕ) (h : n₁ 0 = n 0 + 2 ^ (p - 1)) :
    exAN_Linv p n₁ = exAN_Linv p n := by
  rw [exAN_Linv, h, exAN_L_periodic, exAN_Linv]

/-- The residue system of `L^{-3} mod 2^p` (Lemma `mod:lem-kernel-operations`): the residue
of `m` modulo `2^p` is assembled from the digits of the first index, and the output is
`((2r + 5)⁻¹)^3`. -/
def exAN_LinvSys (p : ℕ) : cubAL_StateSys 2 (ZMod (2 ^ p) × ZMod (2 ^ p)) (ZMod (2 ^ p)) :=
  cubAO_linSys p ![1, 0] fun x ↦ ((2 * x + 5)⁻¹) ^ 3

/-- The residue system produces `(m, k) ↦ L^{-3} mod 2^p`. -/
theorem exAN_LinvSys_gen (p : ℕ) :
    cubAL_Gen (exAN_LinvSys p) (cubAO_linInit p) (exAN_Linv p) := by
  have h := cubAO_linSys_gen (d := 2) p ![1, 0] fun x : ZMod (2 ^ p) ↦ ((2 * x + 5)⁻¹) ^ 3
  intro ℓ n hn
  rw [exAN_LinvSys, h ℓ n hn]
  simp [exAN_Linv, Fin.sum_univ_two]

/-- The residue system of `L^{-3}` is padding-invariant. -/
theorem exAN_LinvSys_padInv (p : ℕ) : cubAL_PadInv (exAN_LinvSys p) :=
  cubAO_linSys_padInv p _ _

/-! ### The coefficients of the two Euler derivatives of `Φ` -/

/-- The coefficient of `v^m q^k` of the thermal Euler derivative `v ∂_v Φ`:
`m φ_{m,k} = h_{m-1,k}` for `m ≥ 1`, and `0` for `m = 0`. -/
noncomputable def exAN_hShift : ℕ → ℕ → ℤ
  | 0, _ => 0
  | m + 1, k => exAI_h m k

/-- The coefficient of `v^m q^k` of the Euler derivative `x_i ∂_{x_i} Φ` (`i = 0`: `v ∂_v`,
value `h_{m-1,k}`; `i = 1`: `q ∂_q`, value `a_{m,k}`), an integer. -/
noncomputable def exAN_eulZ (i : Fin 2) (m k : ℕ) : ℤ :=
  if i = 0 then exAN_hShift m k else exAI_a m k

/-- The exponent of `v^m q^k` in the two conventions used for series in `(v, q)`. -/
theorem exAN_exponent_eq (n : Fin 2 → ℕ) :
    (Finsupp.equivFunOnFinite.symm n : Fin 2 →₀ ℕ) =
      Finsupp.single 0 (n 0) + Finsupp.single 1 (n 1) := by
  ext j
  fin_cases j <;> simp

/-- The Euler coefficients are the coefficients of `x_i ∂_{x_i} Φ`: over `ℚ`,
`exAN_eulZ i m k = e_i · [v^m q^k] Φ` with `e = (m, k)`. -/
theorem exAN_eulZ_cast (i : Fin 2) (m k : ℕ) :
    ((exAN_eulZ i m k : ℤ) : ℚ) =
      ((Finsupp.single 0 m + Finsupp.single 1 k : Fin 2 →₀ ℕ) i : ℚ) *
        MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi := by
  fin_cases i
  · cases m with
    | zero => simp [exAN_eulZ, exAN_hShift]
    | succ m =>
      have h := exAI_h_cast m k
      simp only [exAN_eulZ, exAN_hShift, Fin.zero_eta, ↓reduceIte, h, exAI_hQ]
      simp
  · have h := exAI_a_cast m k
    simp only [exAN_eulZ, Fin.mk_one, one_ne_zero, ↓reduceIte, h, exAI_aQ]
    simp

/-- **Exact stabilisation at `L = 2m + 5`** (tex l.4089, "it gives exactly the normalized
stable coefficient by locality"): the Euler coefficient of `Φ` times `L³` is the coefficient of
`v^m q^k` of the integral series `𝒟P_L/P_L` on the torus of side `L = 2m + 5`. -/
theorem exAN_eulZ_spec (i : Fin 2) (n : Fin 2 → ℕ) :
    exAN_eulZ i (n 0) (n 1) * ((2 * n 0 + 5 : ℕ) : ℤ) ^ 3 =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n) (exAL_logderZ (2 * n 0 + 5) i) := by
  have hinj : Function.Injective ((↑) : ℤ → ℚ) := Int.cast_injective
  apply hinj
  have h1 : ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
      (exAL_logderZ (2 * n 0 + 5) i) : ℤ) : ℚ) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.map (Int.castRingHom ℚ) (exAL_logderZ (2 * n 0 + 5) i)) := by
    rw [MvPowerSeries.coeff_map]
    rfl
  have h2 := exAI_coeff_logP_stable (L := 2 * n 0 + 5) (by omega) (m := n 0) (by omega) (n 1)
  rw [h1, ← exAL_logderZ_log, exAL_coeff_euler, exAN_exponent_eq]
  change _ = _ * MvPowerSeries.coeff _ (exAI_logP (2 * n 0 + 5))
  rw [h2, Int.cast_mul, exAN_eulZ_cast, Int.cast_pow, Int.cast_natCast]
  ring

/-! ### The residue arrays -/

/-- The joint array `(m, k) ↦ [v^m q^k] x_i ∂_{x_i} Φ mod 2^p` of an Euler derivative. -/
noncomputable def exAN_eulArr (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  ((exAN_eulZ i (n 0) (n 1) : ℤ) : ZMod (2 ^ p))

/-- The joint array `(i, k) ↦ h_{i,k} mod 2^p` of the thermal derivative `∂_v Φ` (equation
`field:ht-coefficients`; index `0` is the thermal order, index `1` the field order). -/
noncomputable def exAN_hArr (p : ℕ) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  ((exAI_h (n 0) (n 1) : ℤ) : ZMod (2 ^ p))

/-- The joint array `(m, k) ↦ a_{m,k} mod 2^p` of the magnetic derivative `q ∂_q Φ` (equation
`field:ht-coefficients`). -/
noncomputable def exAN_aArr (p : ℕ) (n : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  ((exAI_a (n 0) (n 1) : ℤ) : ZMod (2 ^ p))

/-- If `h_{i,k} = z ∈ ℤ` (as a rational coefficient of `∂_v Φ`), then the array has the residue
of `z` at `(i, k)`. -/
theorem exAN_hArr_spec (p i k : ℕ) (z : ℤ) (hz : exAI_hQ i k = z) :
    exAN_hArr p ![i, k] = (z : ZMod (2 ^ p)) := by
  have h : exAI_h i k = z := by exact_mod_cast (exAI_h_cast i k).trans hz
  simp [exAN_hArr, h]

/-- If `a_{m,k} = z ∈ ℤ` (as a rational coefficient of `q ∂_q Φ`), then the array has the
residue of `z` at `(m, k)`. -/
theorem exAN_aArr_spec (p m k : ℕ) (z : ℤ) (hz : exAI_aQ m k = z) :
    exAN_aArr p ![m, k] = (z : ZMod (2 ^ p)) := by
  have h : exAI_a m k = z := by exact_mod_cast (exAI_a_cast m k).trans hz
  simp [exAN_aArr, h]

/-- The magnetic Euler array is the array of `a`. -/
theorem exAN_eulArr_one (p : ℕ) : exAN_eulArr p 1 = exAN_aArr p := by
  funext n
  simp [exAN_eulArr, exAN_eulZ, exAN_aArr]

/-- The thermal Euler array at `(i + 1, k)` is `h_{i,k}`: the index shift for `∂_v`. -/
theorem exAN_eulArr_zero_succ (p i k : ℕ) (n : Fin 2 → ℕ) (h0 : n 0 = i + 1) (h1 : n 1 = k) :
    exAN_eulArr p 0 n = ((exAI_h i k : ℤ) : ZMod (2 ^ p)) := by
  simp [exAN_eulArr, exAN_eulZ, h0, h1, exAN_hShift]

/-- The residues of the Euler coefficients are the normal form of stage ExAM times `L^{-3}`
(tex l.4089). -/
theorem exAN_eulArr_eq_nf (p : ℕ) (i : Fin 2) (n : Fin 2 → ℕ) :
    exAN_eulArr p i n = exAM_nf p i n * exAN_Linv p n :=
  exAM_normal_form_normalised p i n _ (exAN_eulZ_spec i n)

/-! ### The systems of the Euler derivatives -/

/-- The states of the product of the normal-form system and the residue system of
`L^{-3}`. -/
def exAN_eulRawState (p : ℕ) (i : Fin 2) : Type :=
  exAN_nfState p i × (ZMod (2 ^ p) × ZMod (2 ^ p))

/-- Equality of states of the product system is decidable. -/
noncomputable instance exAN_eulRawState_decEq (p : ℕ) (i : Fin 2) :
    DecidableEq (exAN_eulRawState p i) :=
  inferInstanceAs (DecidableEq (exAN_nfState p i × (ZMod (2 ^ p) × ZMod (2 ^ p))))

/-- The product system has finitely many states. -/
noncomputable instance exAN_eulRawState_fintype (p : ℕ) (i : Fin 2) :
    Fintype (exAN_eulRawState p i) :=
  inferInstanceAs (Fintype (exAN_nfState p i × (ZMod (2 ^ p) × ZMod (2 ^ p))))

/-- The product of the normal-form system and the residue system of `L^{-3}`, with output the
product of the outputs (tex l.4089). -/
noncomputable def exAN_eulRawSys (p : ℕ) (i : Fin 2) :
    cubAL_StateSys 2 (exAN_eulRawState p i) (ZMod (2 ^ p)) :=
  cubAL_pairSys (exAN_nfSys p i) (exAN_LinvSys p) fun a b ↦ a * b

/-- The initial state of the product system. -/
noncomputable def exAN_eulRawInit (p : ℕ) (i : Fin 2) : exAN_eulRawState p i :=
  (exAN_nfInit p i, cubAO_linInit p)

/-- The product system produces the residues of the coefficients of the Euler derivative
`x_i ∂_{x_i} Φ` ("this proves automaticity of both Euler derivatives", tex l.4089). -/
theorem exAN_eulRawSys_gen (p : ℕ) (i : Fin 2) :
    cubAL_Gen (exAN_eulRawSys p i) (exAN_eulRawInit p i) (exAN_eulArr p i) := by
  have h := cubAL_pairSys_gen (exAN_nfSys p i) (exAN_LinvSys p) (fun a b ↦ a * b) _ _
    (exAN_nfSys_gen p i) (exAN_LinvSys_gen p)
  have e : (fun n ↦ exAM_nf p i n * exAN_Linv p n) = exAN_eulArr p i :=
    funext fun n ↦ (exAN_eulArr_eq_nf p i n).symm
  rw [← e]
  exact h

/-- The bound `exAN_nfBound p i · (2^p)^2` on the number of states of the product system. -/
noncomputable def exAN_eulBound (p : ℕ) (i : Fin 2) : ℕ :=
  exAN_nfBound p i * (2 ^ p) ^ 2

/-- The product system has at most `exAN_eulBound p i` states. -/
theorem exAN_eulRawState_card_le (p : ℕ) (i : Fin 2) :
    Nat.card (exAN_eulRawState p i) ≤ exAN_eulBound p i := by
  rw [exAN_eulRawState, Nat.card_prod, cubAO_linSys_card]
  exact Nat.mul_le_mul_right _ (exAN_nfState_card_le p i)

/-! ### The system of `a_{m,k} mod 2^p` -/

/-- The state set of the system of `a_{m,k} mod 2^p`: the states of the product system of the
magnetic Euler derivative reachable from its initial state. It depends only on `p`. -/
abbrev exAN_aState (p : ℕ) : Type :=
  cubAO_Reach (exAN_eulRawSys p 1) (exAN_eulRawInit p 1)

/-- **The finite state system of `a_{m,k} mod 2^p`** (Theorem `field:local-auto` (b)): the
reachable part of the product system of the magnetic Euler derivative. It reads the paired
binary digits of `(m, k)`. -/
noncomputable def exAN_aSys (p : ℕ) : cubAL_StateSys 2 (exAN_aState p) (ZMod (2 ^ p)) :=
  cubAO_reachSys (exAN_eulRawSys p 1) (exAN_eulRawInit p 1)

/-- The distinguished state of the system of `a_{m,k} mod 2^p`. -/
noncomputable def exAN_aInit (p : ℕ) : exAN_aState p :=
  cubAO_reachInit (exAN_eulRawSys p 1) (exAN_eulRawInit p 1)

/-- The bound on the number of states of the system of `a_{m,k} mod 2^p`:
`(∏_{T ∈ exAM_terms p 1} exAN_termBound p T) · (2^p)^2`. -/
noncomputable def exAN_aBound (p : ℕ) : ℕ :=
  exAN_eulBound p 1

/-- The product system of the magnetic Euler derivative produces `a_{m,k} mod 2^p`. -/
theorem exAN_aRawSys_gen (p : ℕ) :
    cubAL_Gen (exAN_eulRawSys p 1) (exAN_eulRawInit p 1) (exAN_aArr p) := by
  rw [← exAN_eulArr_one]
  exact exAN_eulRawSys_gen p 1

/-- The system of `a_{m,k} mod 2^p` produces the array, is padding-invariant, and has at most
`exAN_aBound p` states. -/
theorem exAN_aSys_spec (p : ℕ) :
    cubAL_Gen (exAN_aSys p) (exAN_aInit p) (exAN_aArr p) ∧ cubAL_PadInv (exAN_aSys p) ∧
      Nat.card (exAN_aState p) ≤ exAN_aBound p := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _ (exAN_aRawSys_gen p)
  exact ⟨h1, h2, h3.trans (exAN_eulRawState_card_le p 1)⟩

/-! ### The system of `h_{i,k} mod 2^p`: the index shift -/

/-- The affine arguments `(i + 1, k)` of the index shift for the thermal derivative. -/
def exAN_hForms : ∀ _ : Fin 1, Fin 2 → cubAM_AffForm 2 :=
  fun _ ↦ ![cubAM_formAdd (cubAM_formCoord 0) (cubAM_formConst 1), cubAM_formCoord 1]

/-- The thermal Euler array on integer arguments (negative arguments are read as `0`; they do
not occur). -/
noncomputable def exAN_eulArrZ (p : ℕ) (y : Fin 2 → ℤ) : ZMod (2 ^ p) :=
  exAN_eulArr p 0 fun t ↦ (y t).toNat

/-- The states of the substitution system of `h`: row vectors over the joint states of the
product system of the thermal Euler derivative and the recognizer of the extended relation
(stage ExAD). -/
abbrev exAN_hRawState (p : ℕ) : Type :=
  (Unit × ((_ : Fin 1) → exAN_eulRawState p 0)) ×
    cubAM_RelState (exAD_argRel (b := 2) (d := 0) (cubAM_relTrue 2)
      (exAD_prodForms exAN_hForms) 1) → ZMod (2 ^ p)

/-- The bounded affine substitution system of `h_{i,k} = [v^{i+1} q^k] v ∂_v Φ` modulo `2^p`
(stage ExAD's closure under bounded affine substitutions of the indices, with argument bound
`1` and padding `a = 2`; tex l.4089, "shift the thermal index by one using the affine
summation theorem"). -/
noncomputable def exAN_hRawSys (p : ℕ) : cubAL_StateSys 2 (exAN_hRawState p) (ZMod (2 ^ p)) :=
  exAD_prodArgSys (b := 2) (d := 0) (fun _ : Fin 1 ↦ exAN_eulRawSys p 0) (cubAM_relTrue 2)
    exAN_hForms 1 2

/-- The initial row vector of the substitution system of `h`. -/
noncomputable def exAN_hRawInit (p : ℕ) : exAN_hRawState p :=
  exAD_prodArgInit (b := 2) (d := 0) (fun _ : Fin 1 ↦ exAN_eulRawInit p 0) (cubAM_relTrue 2)
    exAN_hForms 1

/-- The substitution system produces `(i, k) ↦ h_{i,k} mod 2^p`. -/
theorem exAN_hRawSys_gen (p : ℕ) :
    cubAL_Gen (exAN_hRawSys p) (exAN_hRawInit p) (exAN_hArr p) := by
  have hG : ∀ _ : Fin 1, cubAL_Gen (exAN_eulRawSys p 0) (exAN_eulRawInit p 0)
      fun y ↦ exAN_eulArrZ p fun t ↦ (y t : ℤ) := by
    intro _
    have e : (fun y : Fin 2 → ℕ ↦ exAN_eulArrZ p fun t ↦ (y t : ℤ)) = exAN_eulArr p 0 := by
      funext y
      simp [exAN_eulArrZ]
    rw [e]
    exact exAN_eulRawSys_gen p 0
  have h := exAD_subst_gen (b := 2) (fun _ : Fin 1 ↦ exAN_eulRawSys p 0)
    (fun _ ↦ exAN_eulRawInit p 0) (fun _ ↦ exAN_eulArrZ p) hG exAN_hForms 1
    (fun n _ j t ↦ by
      fin_cases t
      · simp only [exAN_hForms, Fin.zero_eta, Matrix.cons_val_zero, cubAM_formEval_add,
          cubAM_formEval_coord, cubAM_formEval_const, Fin.sum_univ_two]
        constructor <;> push_cast <;> omega
      · simp only [exAN_hForms, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          cubAM_formEval_coord, Fin.sum_univ_two]
        constructor <;> push_cast <;> omega)
    2 (by norm_num)
  have e : (fun n : Fin 2 → ℕ ↦ ∏ j : Fin 1,
      exAN_eulArrZ p fun t ↦ cubAM_formEval (exAN_hForms j t) n) = exAN_hArr p := by
    funext n
    rw [Fin.prod_univ_one, exAN_eulArrZ, exAN_hArr]
    refine exAN_eulArr_zero_succ p (n 0) (n 1) _ ?_ ?_
    · simp [exAN_hForms]
    · simp [exAN_hForms]
  rw [e] at h
  exact h

/-- The state set of the system of `h_{i,k} mod 2^p`: the reachable row vectors. It depends
only on `p`. -/
abbrev exAN_hState (p : ℕ) : Type :=
  cubAO_Reach (exAN_hRawSys p) (exAN_hRawInit p)

/-- **The finite state system of `h_{i,k} mod 2^p`** (Theorem `field:local-auto` (b)): the
reachable part of the substitution system. It reads the paired binary digits of `(i, k)`. -/
noncomputable def exAN_hSys (p : ℕ) : cubAL_StateSys 2 (exAN_hState p) (ZMod (2 ^ p)) :=
  cubAO_reachSys (exAN_hRawSys p) (exAN_hRawInit p)

/-- The distinguished state of the system of `h_{i,k} mod 2^p`. -/
noncomputable def exAN_hInit (p : ℕ) : exAN_hState p :=
  cubAO_reachInit (exAN_hRawSys p) (exAN_hRawInit p)

/-- The bound on the number of states of the system of `h_{i,k} mod 2^p`:
`(2^p)^{exAN_eulBound p 0 · relCard}` (stage ExAD's count for the substitution system). -/
noncomputable def exAN_hBound (p : ℕ) : ℕ :=
  (2 ^ p) ^ (exAN_eulBound p 0 *
    cubAM_relCard (exAD_argRel (b := 2) (d := 0) (cubAM_relTrue 2)
      (exAD_prodForms exAN_hForms) 1))

/-- The substitution system of `h` has at most `exAN_hBound p` states. -/
theorem exAN_hRawState_card_le (p : ℕ) : Nat.card (exAN_hRawState p) ≤ exAN_hBound p := by
  rw [Nat.card_eq_fintype_card, exAD_prodArgSys_card, ZMod.card, Fin.prod_univ_one,
    exAN_hBound]
  refine Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ ?_)
  rw [← Nat.card_eq_fintype_card]
  exact exAN_eulRawState_card_le p 0

/-- The system of `h_{i,k} mod 2^p` produces the array, is padding-invariant, and has at most
`exAN_hBound p` states. -/
theorem exAN_hSys_spec (p : ℕ) :
    cubAL_Gen (exAN_hSys p) (exAN_hInit p) (exAN_hArr p) ∧ cubAL_PadInv (exAN_hSys p) ∧
      Nat.card (exAN_hState p) ≤ exAN_hBound p := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _ (exAN_hRawSys_gen p)
  exact ⟨h1, h2, h3.trans (exAN_hRawState_card_le p)⟩

/-! ### Theorem `field:local-auto`, clause (b) -/

/-- **Theorem `field:local-auto`, clause (b) (tex l.789-790; proof tex l.4062-4089).** For every
`p` (the paper takes `p ≥ 1`; for `p = 0` the ring `ℤ/2^p` is trivial) the arrays
`(i, k) ↦ h_{i,k} mod 2^p` and `(m, k) ↦ a_{m,k} mod 2^p` of equation `field:ht-coefficients`
have effectively constructible finite joint binary kernels: for each of them there is an
explicit finite transition system (`exAN_hSys p`, `exAN_aSys p`) reading the paired binary
digits of the two indices, least significant first, whose state set depends on `p` only, such
that
* started in its distinguished state it outputs the array entry for every common word length
  containing the binary expansions of the two indices (`cubAL_Gen`);
* its outputs are invariant under zero-digit padding (`cubAL_PadInv`);
* its number of states is at most the explicit bound `exAN_hBound p`, `exAN_aBound p`;
* the array is jointly `2`-automatic (finite joint binary kernel, `cubAL_IsAuto`), with at most
  that many kernel elements. -/
theorem exAN_local_auto (p : ℕ) :
    (cubAL_Gen (exAN_hSys p) (exAN_hInit p) (exAN_hArr p) ∧ cubAL_PadInv (exAN_hSys p) ∧
      Nat.card (exAN_hState p) ≤ exAN_hBound p ∧ cubAL_IsAuto (exAN_hArr p) ∧
      (cubAL_kernel (exAN_hArr p)).ncard ≤ exAN_hBound p) ∧
    (cubAL_Gen (exAN_aSys p) (exAN_aInit p) (exAN_aArr p) ∧ cubAL_PadInv (exAN_aSys p) ∧
      Nat.card (exAN_aState p) ≤ exAN_aBound p ∧ cubAL_IsAuto (exAN_aArr p) ∧
      (cubAL_kernel (exAN_aArr p)).ncard ≤ exAN_aBound p) := by
  obtain ⟨h1, h2, h3⟩ := exAN_hSys_spec p
  obtain ⟨a1, a2, a3⟩ := exAN_aSys_spec p
  exact ⟨⟨h1, h2, h3, cubAL_isAuto_of_gen _ _ h1, (cubAL_kernel_ncard_le _ _ h1).trans h3⟩,
    a1, a2, a3, cubAL_isAuto_of_gen _ _ a1, (cubAL_kernel_ncard_le _ _ a1).trans a3⟩

end Ising3D
