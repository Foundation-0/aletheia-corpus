import Ising.PaperII.Automata.NormalForms.Basic

/-!
# Stage AN: Euler extraction for Green slot sums

For well-formed Green slot sums `T₀, T₁` (stage AN, `CubANDefs`), the coefficient
`[zⁿ] z (T₀)' T₁` at `L = 2n + 3` is rewritten as a finite sum, over the winding choices `w`, of
the integer values of the normal-form terms `cubAN_eulerTerm T₀ T₁ w`
(`cubAN_euler_extract`), and likewise for lists of Green slot sums (`cubAN_famEuler_val`).

The ingredients are:
* the coefficients of the torus Green function between cells with coordinates in
  `{0, …, 2n + 2}`, in degrees `ν ≤ n`, as sums over the windings `{-1, 0, 1}³` of the
  zero-extended coefficient array `ĝ` of `Ĝ` (`cubAN_ghat_eq_g`, `cubAN_coeff_GL_eq`, from the
  periodization and index shift of stage AK);
* the Euler operator `θ = z d/dz` on a product `z^{e₀} ∏ f_a · z^{e₁} ∏ f_b`
  (`cubAN_ae_euler_coeff`): the coefficient of `zⁿ` is a sum over degree tuples `ν` with
  `∑ ν + e₀ + e₁ = n` weighted by `e₀ + ∑_{a < g₀} ν_a`;
* the identification of the fibre of an Euler term with the product of the fibres of `T₀`,
  `T₁` and the degree tuples, via `x = Fin.append (Fin.append x₀ x₁) ν`.

The Euler terms satisfy the bounds `cubAN_termWF` (`cubAN_eulerTerm_WF`, `cubAN_famEuler_mem`),
and reduction modulo `2^p` commutes with their bounded sums (`cubAN_termVal_cast`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- Green coefficients as values of the zero-extended coefficient array of `Ĝ`:
`g(r; k)_{αβ} = ĝ_{αβ}(k, r + k)` (both sides vanish when some `r_i + k < 0`). -/
theorem cubAN_ghat_eq_g (α β : Fin 18) (r : Fin 3 → ℤ) (k : ℕ) :
    cubAK_g r k α β = cubAN_ghat (α, β) (Fin.cons (k : ℤ) fun i ↦ r i + k) := by
  by_cases hr : ∀ i, 0 ≤ r i + k
  · have hall : ∀ j, 0 ≤ (Fin.cons (k : ℤ) (fun i ↦ r i + k) : Fin 4 → ℤ) j := by
      intro j
      cases j using Fin.cases with
      | zero => simp
      | succ i => simpa using hr i
    have hfun : (fun j : Fin 4 ↦ ((Fin.cons (k : ℤ) (fun i ↦ r i + k) : Fin 4 → ℤ) j).toNat) =
        Fin.cons k (fun i ↦ (r i + k).toNat) := by
      funext j
      cases j using Fin.cases with
      | zero => simp
      | succ i => simp
    rw [cubAK_index_shift r k hr, cubAN_ghat]
    simp only [hall, implies_true, ↓reduceIte, hfun]
  · push Not at hr
    rw [cubAK_g_eq_zero_of_neg r k hr, cubAN_ghat]
    obtain ⟨i, hi⟩ := hr
    have hn : ¬ ∀ j, 0 ≤ (Fin.cons (k : ℤ) (fun i ↦ r i + k) : Fin 4 → ℤ) j := by
      intro h
      have := h i.succ
      simp only [Fin.cons_succ] at this
      omega
    simp only [hn, ↓reduceIte, Matrix.zero_apply]

/-- Coefficients of the torus Green function between cells with integer coordinates in
`{0, …, 2n+2}`, for degrees `ν ≤ n`, as a sum over the windings `{-1, 0, 1}³`:
`[z^ν] G_L((u, α), (v, β)) = ∑_w ĝ_{αβ}(ν, v - u + L (w - 1) + ν)`, `L = 2n + 3`. -/
theorem cubAN_coeff_GL_eq (n ν : ℕ) (hν : ν ≤ n) (u v : Fin 3 → ℤ)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 2 * n + 2) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 2 * n + 2) (α β : Fin 18) :
    PowerSeries.coeff ν (cubAK_GL (2 * n + 3)
        (cubAK_cell (2 * n + 3) (fun i ↦ ((u i : ℤ) : ZMod (2 * n + 3))) α)
        (cubAK_cell (2 * n + 3) (fun i ↦ ((v i : ℤ) : ZMod (2 * n + 3))) β)) =
      ∑ w : Fin 3 → Fin 3, cubAN_ghat (α, β)
        (Fin.cons (ν : ℤ) fun i ↦ v i - u i + (2 * n + 3 : ℤ) * cubAN_wv (w i) + ν) := by
  rw [cubAK_GL_coeff_box n ν hν (2 * n + 3) rfl]
  have hval : ∀ (t : ℤ), 0 ≤ t → t ≤ 2 * n + 2 →
      (((t : ZMod (2 * n + 3)).val : ℕ) : ℤ) = t := by
    intro t h0 h1
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h0 (by push_cast; omega)
  symm
  refine Finset.sum_nbij' (fun w i ↦ cubAN_wv (w i)) (fun z i ↦ Fin.ofNat 3 (z i + 1).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro w _
    simp only [Fintype.mem_piFinset, Finset.mem_Icc, cubAN_wv]
    intro i
    have := (w i).isLt
    omega
  · intro z _
    exact Finset.mem_univ _
  · intro w _
    funext i
    ext
    simp [cubAN_wv]
  · intro z hz
    simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hz
    funext i
    have h1 := hz i
    simp only [cubAN_wv, Fin.val_ofNat]
    omega
  · intro w _
    rw [cubAN_ghat_eq_g]
    congr 2
    funext i
    rw [hval _ (hu i).1 (hu i).2, hval _ (hv i).1 (hv i).2]
    push_cast
    ring

/-- The degree tuples `{ν ∈ {0, …, n}^m : ∑_a ν_a + e = n}`. -/
def cubAN_ae_nuSet (m n e : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ range (n + 1)).filter fun ν ↦ ∑ a, ν a + e = n

/-- Membership in `cubAN_ae_nuSet`: only the degree constraint matters. -/
theorem cubAN_ae_mem_nuSet {m n e : ℕ} {ν : Fin m → ℕ} :
    ν ∈ cubAN_ae_nuSet m n e ↔ ∑ a, ν a + e = n := by
  simp only [cubAN_ae_nuSet, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h a
  have := Finset.single_le_sum (f := ν) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  omega

/-- Coefficients of `z^e ∏_a h_a`: `[zⁿ] z^e ∏_a h_a = ∑_{∑ ν + e = n} ∏_a [z^{ν_a}] h_a`. -/
theorem cubAN_ae_coeff_Xpow_prod (m e n : ℕ) (h : Fin m → PowerSeries ℤ) :
    PowerSeries.coeff n (PowerSeries.X ^ e * ∏ a, h a) =
      ∑ ν ∈ cubAN_ae_nuSet m n e, ∏ a, PowerSeries.coeff (ν a) (h a) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with he
  · rw [PowerSeries.coeff_prod]
    refine Finset.sum_nbij' (fun l ↦ ⇑l) (fun ν ↦ Finsupp.equivFunOnFinite.symm ν)
      ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_finsuppAntidiag] at hl
      rw [cubAN_ae_mem_nuSet]
      have h1 : ∑ a, l a = n - e := hl.1
      omega
    · intro ν hν
      rw [cubAN_ae_mem_nuSet] at hν
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      change ∑ a, ν a = n - e
      omega
    · intro l _
      simp
    · intro ν _
      simp
    · intro l _
      rfl
  · symm
    apply Finset.sum_eq_zero
    intro ν hν
    rw [cubAN_ae_mem_nuSet] at hν
    omega

/-- The Euler operator `θ = z d/dz` multiplies the coefficient of `z^k` by `k`. -/
theorem cubAN_ae_coeff_theta (h : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative h) =
      (k : ℤ) * PowerSeries.coeff k h := by
  cases k with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- The Euler operator is a derivation: `θ(ab) = a θ(b) + b θ(a)`. -/
theorem cubAN_ae_theta_mul (a b : PowerSeries ℤ) :
    PowerSeries.X * PowerSeries.derivative (a * b) =
      a * (PowerSeries.X * PowerSeries.derivative b) +
        b * (PowerSeries.X * PowerSeries.derivative a) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- `θ(z^e) = e z^e`. -/
theorem cubAN_ae_theta_pow (e : ℕ) :
    PowerSeries.X * PowerSeries.derivative (PowerSeries.X ^ e : PowerSeries ℤ) =
      PowerSeries.C (e : ℤ) * PowerSeries.X ^ e := by
  ext k
  rw [cubAN_ae_coeff_theta, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with hk
  · subst hk
    ring
  · ring

/-- Leibniz rule for the Euler operator on a finite product:
`θ(∏_a h_a) = ∑_a ∏_b (θ h_b if b = a, else h_b)`. -/
theorem cubAN_ae_theta_prod (m : ℕ) (h : Fin m → PowerSeries ℤ) :
    PowerSeries.X * PowerSeries.derivative (∏ a, h a) =
      ∑ a, ∏ b, if b = a then PowerSeries.X * PowerSeries.derivative (h b) else h b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, cubAN_ae_theta_mul, ih fun b ↦ h b.succ, Fin.sum_univ_succ,
      Fin.prod_univ_succ]
    simp only [↓reduceIte, Fin.succ_ne_zero, Fin.prod_univ_succ, Fin.succ_inj,
      (Fin.succ_ne_zero _).symm, Finset.mul_sum]
    rw [add_comm]
    congr 1
    ring


/-- The images of `Fin.natAdd` and `Fin.castAdd` are disjoint. -/
theorem cubAN_ae_natAdd_ne_castAdd {g₀ g₁ : ℕ} (b : Fin g₁) (a : Fin g₀) :
    Fin.natAdd g₀ b ≠ Fin.castAdd g₁ a := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  omega

/-- A product with one modified factor: `∏_c (x_c y_c if c = i, else y_c) = x_i ∏_c y_c`. -/
theorem cubAN_ae_prod_ite_mul {m : ℕ} (i : Fin m) (x y : Fin m → ℤ) :
    ∏ c, (if c = i then x c * y c else y c) = x i * ∏ c, y c := by
  have h : ∀ c, (if c = i then x c * y c else y c) = (if c = i then x c else 1) * y c := by
    intro c
    split_ifs <;> ring
  simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq']

/-- **Euler extraction for one product of power series.** For `f : Fin (g₀ + g₁) → ℤ⟦z⟧`,
`[zⁿ] z (z^{e₀} ∏_{a < g₀} f_a)' · z^{e₁} ∏_{b ≥ g₀} f_b` is the sum over the degree tuples
`ν` with `∑ ν + e₀ + e₁ = n` of `(e₀ + ∑_{a < g₀} ν_a) ∏_c [z^{ν_c}] f_c`. -/
theorem cubAN_ae_euler_coeff {g₀ g₁ : ℕ} (f : Fin (g₀ + g₁) → PowerSeries ℤ) (e₀ e₁ n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative
        (PowerSeries.X ^ e₀ * ∏ a : Fin g₀, f (Fin.castAdd g₁ a)) *
        (PowerSeries.X ^ e₁ * ∏ b : Fin g₁, f (Fin.natAdd g₀ b))) =
      ∑ ν ∈ cubAN_ae_nuSet (g₀ + g₁) n (e₀ + e₁),
        ((e₀ + ∑ a : Fin g₀, ν (Fin.castAdd g₁ a) : ℕ) : ℤ) *
          ∏ c, PowerSeries.coeff (ν c) (f c) := by
  set θ : PowerSeries ℤ → PowerSeries ℤ := fun h ↦ PowerSeries.X * PowerSeries.derivative h
    with hθ
  have hsplit : ∀ a : Fin g₀, ∏ c, (if c = Fin.castAdd g₁ a then θ (f c) else f c) =
      (∏ b : Fin g₀, if b = a then θ (f (Fin.castAdd g₁ b)) else f (Fin.castAdd g₁ b)) *
        ∏ b : Fin g₁, f (Fin.natAdd g₀ b) := by
    intro a
    rw [Fin.prod_univ_add]
    simp only [Fin.castAdd_inj, cubAN_ae_natAdd_ne_castAdd, ↓reduceIte]
  have key : PowerSeries.X * PowerSeries.derivative
        (PowerSeries.X ^ e₀ * ∏ a : Fin g₀, f (Fin.castAdd g₁ a)) *
        (PowerSeries.X ^ e₁ * ∏ b : Fin g₁, f (Fin.natAdd g₀ b)) =
      PowerSeries.C (e₀ : ℤ) * (PowerSeries.X ^ (e₀ + e₁) * ∏ c, f c) +
        ∑ a : Fin g₀, PowerSeries.X ^ (e₀ + e₁) *
          ∏ c, (if c = Fin.castAdd g₁ a then θ (f c) else f c) := by
    rw [cubAN_ae_theta_mul, cubAN_ae_theta_pow, cubAN_ae_theta_prod, Fin.prod_univ_add]
    simp only [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [pow_add]
    ring
  rw [key, map_add, PowerSeries.coeff_C_mul, map_sum, cubAN_ae_coeff_Xpow_prod]
  simp only [cubAN_ae_coeff_Xpow_prod, apply_ite (PowerSeries.coeff _), hθ,
    cubAN_ae_coeff_theta]
  simp only [cubAN_ae_prod_ite_mul]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_mul]
  push_cast
  ring


/-- The Green entry `G_L((src_a, α_a), (dst_a, β_a))`, `L = 2n + 3`, of a Green slot sum at
`(n, x)`. -/
noncomputable def cubAN_ae_G (T : cubAN_SS) (n : ℕ) (x : Fin T.s → ℕ) (a : Fin T.g) :
    PowerSeries ℤ :=
  cubAK_GL (2 * n + 3) (cubAK_cell _ (cubAN_site n (T.src a) x) (T.lab a).1)
    (cubAK_cell _ (cubAN_site n (T.dst a) x) (T.lab a).2)

/-- Cell forms of a product, first factor: the entry `castAdd a` evaluates at
`(n, Fin.append x₀ x₁)` as the entry `a` of the first factor at `(n, x₀)`. -/
theorem cubAN_ae_ev_append_left {s₀ s₁ g₀ g₁ : ℕ} (A : Fin g₀ → Fin 3 → cubAM_AffForm (s₀ + 1))
    (B : Fin g₁ → Fin 3 → cubAM_AffForm (s₁ + 1)) (a : Fin g₀) (i : Fin 3) (n : ℕ)
    (x₀ : Fin s₀ → ℕ) (x₁ : Fin s₁ → ℕ) :
    cubAN_ev (Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL s₀ s₁) (A a i))
        (fun b i ↦ cubAM_formComap (cubAN_embR s₀ s₁) (B b i)) (Fin.castAdd g₁ a) i) n
        (Fin.append x₀ x₁) = cubAN_ev (A a i) n x₀ := by
  rw [Fin.append_left, cubAN_ev_comap_embL]

/-- Cell forms of a product, second factor: the entry `natAdd b` evaluates at
`(n, Fin.append x₀ x₁)` as the entry `b` of the second factor at `(n, x₁)`. -/
theorem cubAN_ae_ev_append_right {s₀ s₁ g₀ g₁ : ℕ}
    (A : Fin g₀ → Fin 3 → cubAM_AffForm (s₀ + 1)) (B : Fin g₁ → Fin 3 → cubAM_AffForm (s₁ + 1))
    (b : Fin g₁) (i : Fin 3) (n : ℕ) (x₀ : Fin s₀ → ℕ) (x₁ : Fin s₁ → ℕ) :
    cubAN_ev (Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL s₀ s₁) (A a i))
        (fun b i ↦ cubAM_formComap (cubAN_embR s₀ s₁) (B b i)) (Fin.natAdd g₀ b) i) n
        (Fin.append x₀ x₁) = cubAN_ev (B b i) n x₁ := by
  rw [Fin.append_right, cubAN_ev_comap_embR]

/-- The Green entries of a product, first factor. -/
theorem cubAN_ae_G_mul_left (T₀ T₁ : cubAN_SS) (n : ℕ) (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ)
    (a : Fin T₀.g) :
    cubAN_ae_G (cubAN_ssMul T₀ T₁) n (Fin.append x₀ x₁) (Fin.castAdd T₁.g a) =
      cubAN_ae_G T₀ n x₀ a := by
  have hs : ∀ F : Fin T₀.g → Fin 3 → cubAM_AffForm (T₀.s + 1),
      ∀ G : Fin T₁.g → Fin 3 → cubAM_AffForm (T₁.s + 1),
      cubAN_site n (Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL T₀.s T₁.s) (F a i))
        (fun b i ↦ cubAM_formComap (cubAN_embR T₀.s T₁.s) (G b i)) (Fin.castAdd T₁.g a))
        (Fin.append x₀ x₁) = cubAN_site n (F a) x₀ := by
    intro F G
    funext i
    simp only [cubAN_site]
    rw [cubAN_ae_ev_append_left]
  unfold cubAN_ae_G
  simp only [cubAN_ssMul]
  rw [hs, hs, Fin.append_left]

/-- The Green entries of a product, second factor. -/
theorem cubAN_ae_G_mul_right (T₀ T₁ : cubAN_SS) (n : ℕ) (x₀ : Fin T₀.s → ℕ)
    (x₁ : Fin T₁.s → ℕ) (b : Fin T₁.g) :
    cubAN_ae_G (cubAN_ssMul T₀ T₁) n (Fin.append x₀ x₁) (Fin.natAdd T₀.g b) =
      cubAN_ae_G T₁ n x₁ b := by
  have hs : ∀ F : Fin T₀.g → Fin 3 → cubAM_AffForm (T₀.s + 1),
      ∀ G : Fin T₁.g → Fin 3 → cubAM_AffForm (T₁.s + 1),
      cubAN_site n (Fin.append (fun a i ↦ cubAM_formComap (cubAN_embL T₀.s T₁.s) (F a i))
        (fun b i ↦ cubAM_formComap (cubAN_embR T₀.s T₁.s) (G b i)) (Fin.natAdd T₀.g b))
        (Fin.append x₀ x₁) = cubAN_site n (G b) x₁ := by
    intro F G
    funext i
    simp only [cubAN_site]
    rw [cubAN_ae_ev_append_right]
  unfold cubAN_ae_G
  simp only [cubAN_ssMul]
  rw [hs, hs, Fin.append_right]

/-- Cell bounds for the Green entries of a product of well-formed Green slot sums, on the
product fibre: every endpoint coordinate lies in `{0, …, 2n + 2}`. -/
theorem cubAN_ae_mul_cells {T₀ T₁ : cubAN_SS} (h₀ : cubAN_ssWF T₀) (h₁ : cubAN_ssWF T₁) (n : ℕ)
    (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (hx₀ : cubAM_Holds T₀.rel (Fin.cons n x₀))
    (hx₁ : cubAM_Holds T₁.rel (Fin.cons n x₁)) (c : Fin (T₀.g + T₁.g)) (i : Fin 3) :
    (0 ≤ cubAN_ev ((cubAN_ssMul T₀ T₁).src c i) n (Fin.append x₀ x₁) ∧
        cubAN_ev ((cubAN_ssMul T₀ T₁).src c i) n (Fin.append x₀ x₁) ≤ 2 * n + 2) ∧
      (0 ≤ cubAN_ev ((cubAN_ssMul T₀ T₁).dst c i) n (Fin.append x₀ x₁) ∧
        cubAN_ev ((cubAN_ssMul T₀ T₁).dst c i) n (Fin.append x₀ x₁) ≤ 2 * n + 2) := by
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) c
  · simp only [cubAN_ssMul]
    rw [cubAN_ae_ev_append_left, cubAN_ae_ev_append_left]
    exact (h₀ n x₀ hx₀).2 a i
  · simp only [cubAN_ssMul]
    rw [cubAN_ae_ev_append_right, cubAN_ae_ev_append_right]
    exact (h₁ n x₁ hx₁).2 b i

/-- Evaluation of a form pulled back along `cubAN_embL` at `(n, Fin.append z ν)`. -/
theorem cubAN_ae_eval_comap_embL {S G : ℕ} (F : cubAM_AffForm (S + 1)) (n : ℕ) (z : Fin S → ℕ)
    (ν : Fin G → ℕ) :
    cubAM_formEval (cubAM_formComap (cubAN_embL S G) F) (Fin.cons n (Fin.append z ν)) =
      cubAN_ev F n z := by
  rw [cubAM_formEval_comap, cubAN_cons_append_embL, cubAN_ev]

/-- The degree form `ν_c` evaluates to `ν_c`. -/
theorem cubAN_ae_eval_nuForm {S G : ℕ} (c : Fin G) (n : ℕ) (z : Fin S → ℕ) (ν : Fin G → ℕ) :
    cubAM_formEval (cubAN_nuForm S G c) (Fin.cons n (Fin.append z ν)) = ν c := by
  rw [cubAN_nuForm, cubAN_formEval_form]
  simp [Fin.sum_univ_add, Pi.single_apply]

/-- The relation of an Euler term at `(n, Fin.append (Fin.append x₀ x₁) ν)`: both relations
hold and `∑ ν + e₀ + e₁ = n`. -/
theorem cubAN_ae_holds_euler (T₀ T₁ : cubAN_SS) (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) (n : ℕ)
    (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (ν : Fin (T₀.g + T₁.g) → ℕ) :
    cubAM_Holds (cubAN_eulerTerm T₀ T₁ w).rel (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) ↔
      cubAM_Holds T₀.rel (Fin.cons n x₀) ∧ cubAM_Holds T₁.rel (Fin.cons n x₁) ∧
        ∑ c, ν c + (T₀.e + T₁.e) = n := by
  simp only [cubAN_eulerTerm, cubAM_Holds]
  erw [cubAM_holds_relComap, cubAN_cons_append_embL, cubAN_holds_ssMul]
  rw [cubAN_formEval_form]
  simp only [Fin.sum_univ_add, Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right,
    Pi.zero_apply, Pi.one_apply, zero_mul, one_mul, Finset.sum_const_zero, zero_add, and_assoc]
  have hc0 : ((∑ i, ν (Fin.castAdd T₁.g i) : ℕ) : ℤ) = ∑ i, (ν (Fin.castAdd T₁.g i) : ℤ) :=
    Nat.cast_sum _ _
  have hc1 : ((∑ i, ν (Fin.natAdd T₀.g i) : ℕ) : ℤ) = ∑ i, (ν (Fin.natAdd T₀.g i) : ℤ) :=
    Nat.cast_sum _ _
  push_cast
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by omega⟩

/-- The Euler multiplier at `(n, Fin.append (Fin.append x₀ x₁) ν)` is `e₀ + ∑_{a < g₀} ν_a`. -/
theorem cubAN_ae_eval_mult (T₀ T₁ : cubAN_SS) (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) (n : ℕ)
    (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (ν : Fin (T₀.g + T₁.g) → ℕ) :
    cubAM_formEval (cubAN_eulerTerm T₀ T₁ w).mult (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) =
      ((T₀.e + ∑ a : Fin T₀.g, ν (Fin.castAdd T₁.g a) : ℕ) : ℤ) := by
  simp only [cubAN_eulerTerm]
  rw [cubAN_formEval_form]
  simp [Fin.sum_univ_add]

/-- The Green arguments of an Euler term at `(n, Fin.append (Fin.append x₀ x₁) ν)`:
`(ν_c, dst_c - src_c + (2n + 3) wv(w_c) + ν_c)`. -/
theorem cubAN_ae_eval_arg (T₀ T₁ : cubAN_SS) (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) (n : ℕ)
    (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (ν : Fin (T₀.g + T₁.g) → ℕ) (c : Fin (T₀.g + T₁.g)) :
    (fun j ↦ cubAM_formEval ((cubAN_eulerTerm T₀ T₁ w).arg c j)
        (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν))) =
      Fin.cons (ν c : ℤ) fun i ↦
        cubAN_ev ((cubAN_ssMul T₀ T₁).dst c i) n (Fin.append x₀ x₁) -
          cubAN_ev ((cubAN_ssMul T₀ T₁).src c i) n (Fin.append x₀ x₁) +
          (2 * n + 3 : ℤ) * cubAN_wv (w c i) + ν c := by
  funext j
  cases j using Fin.cases with
  | zero =>
    simp only [cubAN_eulerTerm, Fin.cons_zero]
    exact cubAN_ae_eval_nuForm c n _ ν
  | succ i =>
    simp only [cubAN_eulerTerm, Fin.cons_succ, cubAM_formEval_add, cubAN_formEval_fsub]
    erw [cubAN_ae_eval_comap_embL, cubAN_ae_eval_comap_embL]
    rw [cubAN_ae_eval_nuForm, cubAN_formEval_form]
    simp only [Fin.cons_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    ring!


/-- Integer constants factor out: `[zⁿ] z (c₀ A)' (c₁ B) = c₀ c₁ [zⁿ] z A' B`. -/
theorem cubAN_ae_coeff_const (c₀ c₁ : ℤ) (A B : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative ((c₀ : PowerSeries ℤ) * A) *
        ((c₁ : PowerSeries ℤ) * B)) =
      c₀ * c₁ * PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative A * B) := by
  have h : ∀ c : ℤ, (c : PowerSeries ℤ) = PowerSeries.C c := fun c ↦ (map_intCast _ c).symm
  rw [h, h, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
    show PowerSeries.X * (PowerSeries.C c₀ * PowerSeries.derivative A) *
        (PowerSeries.C c₁ * B) =
      PowerSeries.C (c₀ * c₁) * (PowerSeries.X * PowerSeries.derivative A * B) by
        rw [map_mul]; ring,
    PowerSeries.coeff_C_mul]

/-- Every tuple on `(S₀ + S₁) + G` variables is `Fin.append (Fin.append x₀ x₁) ν`. -/
theorem cubAN_ae_append_split {S₀ S₁ G : ℕ} (y : Fin (S₀ + S₁ + G) → ℕ) :
    Fin.append (Fin.append (fun k ↦ y (Fin.castAdd G (Fin.castAdd S₁ k)))
        (fun k ↦ y (Fin.castAdd G (Fin.natAdd S₀ k)))) (fun c ↦ y (Fin.natAdd (S₀ + S₁) c)) =
      y := by
  rw [Fin.append_castAdd_natAdd (f := fun k ↦ y (Fin.castAdd G k)), Fin.append_castAdd_natAdd]

/-- On the fibre of an Euler term of well-formed Green slot sums, every variable is at most
`2n + 2` (the cell variables by well-formedness, the degrees since `∑ ν ≤ n`). -/
theorem cubAN_ae_fibre_le {T₀ T₁ : cubAN_SS} (h₀ : cubAN_ssWF T₀) (h₁ : cubAN_ssWF T₁)
    (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) (n : ℕ) (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ)
    (ν : Fin (T₀.g + T₁.g) → ℕ)
    (h : cubAM_Holds (cubAN_eulerTerm T₀ T₁ w).rel
      (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν))) (i : Fin ((T₀.s + T₁.s) + (T₀.g + T₁.g))) :
    Fin.append (Fin.append x₀ x₁) ν i ≤ 2 * n + 2 := by
  rw [cubAN_ae_holds_euler] at h
  obtain ⟨hx₀, hx₁, hν⟩ := h
  refine Fin.addCases (fun k ↦ ?_) (fun c ↦ ?_) i
  · rw [Fin.append_left]
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) k
    · rw [Fin.append_left]
      exact (h₀ n x₀ hx₀).1 k
    · rw [Fin.append_right]
      exact (h₁ n x₁ hx₁).1 k
  · rw [Fin.append_right]
    have := Finset.single_le_sum (f := ν) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    omega

/-- The weight of an Euler term at `(n, Fin.append (Fin.append x₀ x₁) ν)`:
`c₀ c₁ (e₀ + ∑_{a < g₀} ν_a) ∏_c ĝ_{lab c}(ν_c, dst_c - src_c + (2n + 3) wv(w_c) + ν_c)`. -/
theorem cubAN_ae_termWeight_euler (T₀ T₁ : cubAN_SS) (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3)
    (n : ℕ) (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (ν : Fin (T₀.g + T₁.g) → ℕ) :
    cubAN_termWeight (cubAN_eulerTerm T₀ T₁ w) (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) =
      T₀.coef * T₁.coef * ((T₀.e + ∑ a : Fin T₀.g, ν (Fin.castAdd T₁.g a) : ℕ) : ℤ) *
        ∏ c, cubAN_ghat ((cubAN_ssMul T₀ T₁).lab c) (Fin.cons (ν c : ℤ) fun i ↦
          cubAN_ev ((cubAN_ssMul T₀ T₁).dst c i) n (Fin.append x₀ x₁) -
            cubAN_ev ((cubAN_ssMul T₀ T₁).src c i) n (Fin.append x₀ x₁) +
            (2 * n + 3 : ℤ) * cubAN_wv (w c i) + ν c) := by
  unfold cubAN_termWeight
  rw [cubAN_ae_eval_mult]
  congr 1
  exact Finset.prod_congr rfl fun c _ ↦
    congrArg (cubAN_ghat _) (cubAN_ae_eval_arg T₀ T₁ w n x₀ x₁ ν c)

/-- One pair of summands of `[zⁿ] z (T₀)' T₁`: for `(n, x₀)`, `(n, x₁)` in the fibres,
`[zⁿ] z (T₀(x₀))' T₁(x₁)` is the sum over the degrees `ν` and windings `w` of the weights of
the Euler terms at `(n, x₀, x₁, ν)`. -/
theorem cubAN_ae_pair {T₀ T₁ : cubAN_SS} (h₀ : cubAN_ssWF T₀) (h₁ : cubAN_ssWF T₁) (n : ℕ)
    (x₀ : Fin T₀.s → ℕ) (x₁ : Fin T₁.s → ℕ) (hx₀ : cubAM_Holds T₀.rel (Fin.cons n x₀))
    (hx₁ : cubAM_Holds T₁.rel (Fin.cons n x₁)) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (cubAN_ssTerm T₀ n x₀) *
        cubAN_ssTerm T₁ n x₁) =
      ∑ ν ∈ cubAN_ae_nuSet (T₀.g + T₁.g) n (T₀.e + T₁.e),
        ∑ w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3,
          cubAN_termWeight (cubAN_eulerTerm T₀ T₁ w)
            (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) := by
  set f : Fin (T₀.g + T₁.g) → PowerSeries ℤ :=
    cubAN_ae_G (cubAN_ssMul T₀ T₁) n (Fin.append x₀ x₁) with hf
  have hT₀ : cubAN_ssTerm T₀ n x₀ = (T₀.coef : PowerSeries ℤ) *
      (PowerSeries.X ^ T₀.e * ∏ a, f (Fin.castAdd T₁.g a)) := by
    rw [cubAN_ssTerm, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun a _ ↦ (cubAN_ae_G_mul_left T₀ T₁ n x₀ x₁ a).symm
  have hT₁ : cubAN_ssTerm T₁ n x₁ = (T₁.coef : PowerSeries ℤ) *
      (PowerSeries.X ^ T₁.e * ∏ b, f (Fin.natAdd T₀.g b)) := by
    rw [cubAN_ssTerm, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun b _ ↦ (cubAN_ae_G_mul_right T₀ T₁ n x₀ x₁ b).symm
  rw [hT₀, hT₁, cubAN_ae_coeff_const, cubAN_ae_euler_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [cubAN_ae_mem_nuSet] at hν
  have hcoef : ∀ c, PowerSeries.coeff (ν c) (f c) =
      ∑ t : Fin 3 → Fin 3, cubAN_ghat ((cubAN_ssMul T₀ T₁).lab c)
        (Fin.cons (ν c : ℤ) fun i ↦
          cubAN_ev ((cubAN_ssMul T₀ T₁).dst c i) n (Fin.append x₀ x₁) -
            cubAN_ev ((cubAN_ssMul T₀ T₁).src c i) n (Fin.append x₀ x₁) +
            (2 * n + 3 : ℤ) * cubAN_wv (t i) + ν c) := by
    intro c
    have hνc : ν c ≤ n := by
      have := Finset.single_le_sum (f := ν) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      omega
    have hb := cubAN_ae_mul_cells h₀ h₁ n x₀ x₁ hx₀ hx₁ c
    exact cubAN_coeff_GL_eq n (ν c) hνc _ _ (fun i ↦ (hb i).1) (fun i ↦ (hb i).2) _ _
  simp only [hcoef]
  rw [Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [cubAN_ae_termWeight_euler, ← mul_assoc]
  rfl

/-- **Euler extraction.** For well-formed Green slot sums `T₀, T₁`,
`[zⁿ] z (T₀)' T₁ = ∑_w (value of the Euler term of winding choice w)`, at `L = 2n + 3`. -/
theorem cubAN_euler_extract (T₀ T₁ : cubAN_SS) (h₀ : cubAN_ssWF T₀) (h₁ : cubAN_ssWF T₁)
    (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X * PowerSeries.derivative (cubAN_ssVal T₀ n) * cubAN_ssVal T₁ n) =
      ∑ w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3, cubAN_termVal (cubAN_eulerTerm T₀ T₁ w) n := by
  set B₀ := (Fintype.piFinset fun _ : Fin T₀.s ↦ range (2 * n + 3)).filter
    (fun x ↦ cubAM_Holds T₀.rel (Fin.cons n x)) with hB₀
  set B₁ := (Fintype.piFinset fun _ : Fin T₁.s ↦ range (2 * n + 3)).filter
    (fun x ↦ cubAM_Holds T₁.rel (Fin.cons n x)) with hB₁
  set N := cubAN_ae_nuSet (T₀.g + T₁.g) n (T₀.e + T₁.e) with hN
  have hL : PowerSeries.X * PowerSeries.derivative (∑ x₀ ∈ B₀, cubAN_ssTerm T₀ n x₀) *
      ∑ x₁ ∈ B₁, cubAN_ssTerm T₁ n x₁ = ∑ x₀ ∈ B₀, ∑ x₁ ∈ B₁,
        PowerSeries.X * PowerSeries.derivative (cubAN_ssTerm T₀ n x₀) * cubAN_ssTerm T₁ n x₁ := by
    rw [map_sum, Finset.mul_sum B₀, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.mul_sum _ _ _
  rw [cubAN_ssVal_eq_sum T₀ h₀, cubAN_ssVal_eq_sum T₁ h₁, hL, map_sum]
  have hP : ∀ x₀ ∈ B₀, PowerSeries.coeff n (∑ x₁ ∈ B₁,
      PowerSeries.X * PowerSeries.derivative (cubAN_ssTerm T₀ n x₀) * cubAN_ssTerm T₁ n x₁) =
      ∑ x₁ ∈ B₁, ∑ ν ∈ N, ∑ w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3,
          cubAN_termWeight (cubAN_eulerTerm T₀ T₁ w)
            (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) := by
    intro x₀ hx₀
    rw [map_sum]
    exact Finset.sum_congr rfl fun x₁ hx₁ ↦
      cubAN_ae_pair h₀ h₁ n x₀ x₁ (Finset.mem_filter.1 hx₀).2 (Finset.mem_filter.1 hx₁).2
  rw [Finset.sum_congr rfl hP]
  have hprod : (∑ x₀ ∈ B₀, ∑ x₁ ∈ B₁, ∑ ν ∈ N, ∑ w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3,
      cubAN_termWeight (cubAN_eulerTerm T₀ T₁ w)
        (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν))) =
      ∑ p ∈ (B₀ ×ˢ B₁) ×ˢ N, ∑ w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3,
        cubAN_termWeight (cubAN_eulerTerm T₀ T₁ w)
          (Fin.cons n (Fin.append (Fin.append p.1.1 p.1.2) p.2)) := by
    simp only [Finset.sum_product]
  rw [hprod, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hbd : ∀ y : Fin (cubAN_eulerTerm T₀ T₁ w).d → ℕ,
      cubAM_Holds (cubAN_eulerTerm T₀ T₁ w).rel (Fin.cons n y) → ∀ i, y i < 2 * n + 3 := by
    intro y hy i
    obtain ⟨x₀, x₁, ν, rfl⟩ : ∃ x₀ x₁ ν, y = Fin.append (Fin.append x₀ x₁) ν :=
      ⟨_, _, _, (cubAN_ae_append_split y).symm⟩
    have := cubAN_ae_fibre_le h₀ h₁ w n x₀ x₁ ν hy i
    omega
  rw [cubAN_termVal, cubAM_affSum_def, cubAN_finsum_eq_box _ _ (2 * n + 3) hbd]
  refine Finset.sum_nbij' (fun p ↦ Fin.append (Fin.append p.1.1 p.1.2) p.2)
    (fun y ↦ ((fun k ↦ y (Fin.castAdd _ (Fin.castAdd T₁.s k)),
      fun k ↦ y (Fin.castAdd _ (Fin.natAdd T₀.s k))), fun c ↦ y (Fin.natAdd _ c)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨x₀, x₁⟩, ν⟩ hp
    simp only [Finset.mem_product, hB₀, hB₁, Finset.mem_filter, hN, cubAN_ae_mem_nuSet] at hp
    have hh : cubAM_Holds (cubAN_eulerTerm T₀ T₁ w).rel
        (Fin.cons n (Fin.append (Fin.append x₀ x₁) ν)) :=
      (cubAN_ae_holds_euler T₀ T₁ w n x₀ x₁ ν).2 ⟨hp.1.1.2, hp.1.2.2, hp.2⟩
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_, hh⟩
    have := cubAN_ae_fibre_le h₀ h₁ w n x₀ x₁ ν hh i
    dsimp only
    omega
  · intro y hy
    obtain ⟨x₀, x₁, ν, rfl⟩ : ∃ x₀ x₁ ν, y = Fin.append (Fin.append x₀ x₁) ν :=
      ⟨_, _, _, (cubAN_ae_append_split y).symm⟩
    have hh := (Finset.mem_filter.1 hy).2
    obtain ⟨hx₀, hx₁, hν⟩ := (cubAN_ae_holds_euler T₀ T₁ w n x₀ x₁ ν).1 hh
    simp only [Fin.append_left, Fin.append_right, Finset.mem_product, hB₀, hB₁,
      Finset.mem_filter, hN, cubAN_ae_mem_nuSet, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨⟨⟨fun k ↦ ?_, hx₀⟩, ⟨fun k ↦ ?_, hx₁⟩⟩, hν⟩
    · have := (h₀ n x₀ hx₀).1 k
      omega
    · have := (h₁ n x₁ hx₁).1 k
      omega
  · rintro ⟨⟨x₀, x₁⟩, ν⟩ _
    simp only [Fin.append_left, Fin.append_right]
  · intro y _
    exact cubAN_ae_append_split y
  · intro p _
    rfl

/-- The Euler terms of well-formed Green slot sums satisfy the bounds of `cubAN_termWF`. -/
theorem cubAN_eulerTerm_WF (T₀ T₁ : cubAN_SS) (h₀ : cubAN_ssWF T₀) (h₁ : cubAN_ssWF T₁)
    (w : Fin (T₀.g + T₁.g) → Fin 3 → Fin 3) : cubAN_termWF (cubAN_eulerTerm T₀ T₁ w) := by
  intro n y hy
  obtain ⟨x₀, x₁, ν, rfl⟩ : ∃ x₀ x₁ ν, y = Fin.append (Fin.append x₀ x₁) ν :=
    ⟨_, _, _, (cubAN_ae_append_split y).symm⟩
  have hfib := cubAN_ae_fibre_le h₀ h₁ w n x₀ x₁ ν hy
  obtain ⟨hx₀, hx₁, hν⟩ := (cubAN_ae_holds_euler T₀ T₁ w n x₀ x₁ ν).1 hy
  have hsplit : ∑ c, ν c = ∑ a, ν (Fin.castAdd T₁.g a) + ∑ b, ν (Fin.natAdd T₀.g b) :=
    Fin.sum_univ_add ν
  have hνle : ∀ c, ν c ≤ n := fun c ↦ by
    have := Finset.single_le_sum (f := ν) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    omega
  refine ⟨fun i ↦ by have := hfib i; omega, ?_, fun c j ↦ ?_⟩
  · rw [cubAN_ae_eval_mult]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (by omega : T₀.e + ∑ a, ν (Fin.castAdd T₁.g a) ≤ n)
  · refine (congrFun (cubAN_ae_eval_arg T₀ T₁ w n x₀ x₁ ν c) j).trans_le ?_
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      have := hνle c
      omega
    | succ i =>
      simp only [Fin.cons_succ]
      have hb := cubAN_ae_mul_cells h₀ h₁ n x₀ x₁ hx₀ hx₁ c i
      have hw : cubAN_wv (w c i) ≤ 1 := by
        have := (w c i).isLt
        simp only [cubAN_wv]
        omega
      have hm : (2 * n + 3 : ℤ) * cubAN_wv (w c i) ≤ 2 * n + 3 := by
        have : (0 : ℤ) ≤ 2 * n + 3 := by positivity
        nlinarith
      have := hνle c
      omega

/-- The Euler terms of well-formed families satisfy the bounds; their numbers of Green factors
and of variables are those of a pair of members. -/
theorem cubAN_famEuler_mem (F₀ F₁ : List cubAN_SS) (h₀ : ∀ T ∈ F₀, cubAN_ssWF T)
    (h₁ : ∀ T ∈ F₁, cubAN_ssWF T) :
    ∀ T ∈ cubAN_famEuler F₀ F₁, cubAN_termWF T ∧
      ∃ T₀ ∈ F₀, ∃ T₁ ∈ F₁, T.g = T₀.g + T₁.g ∧ T.d = (T₀.s + T₁.s) + (T₀.g + T₁.g) := by
  intro T hT
  simp only [cubAN_famEuler, List.mem_flatMap, cubAN_eulerFam, List.mem_map,
    Finset.mem_toList] at hT
  obtain ⟨T₀, hT₀, T₁, hT₁, w, _, rfl⟩ := hT
  exact ⟨cubAN_eulerTerm_WF T₀ T₁ (h₀ T₀ hT₀) (h₁ T₁ hT₁) w, T₀, hT₀, T₁, hT₁, rfl, rfl⟩

/-- The sum of a `flatMap` is the sum of the sums. -/
theorem cubAN_ae_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **Euler extraction for families.** -/
theorem cubAN_famEuler_val (F₀ F₁ : List cubAN_SS) (h₀ : ∀ T ∈ F₀, cubAN_ssWF T)
    (h₁ : ∀ T ∈ F₁, cubAN_ssWF T) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X * PowerSeries.derivative (cubAN_famVal F₀ n) * cubAN_famVal F₁ n) =
      ((cubAN_famEuler F₀ F₁).map fun T ↦ cubAN_termVal T n).sum := by
  have hL : PowerSeries.X * PowerSeries.derivative (cubAN_famVal F₀ n) * cubAN_famVal F₁ n =
      (F₀.map fun T₀ ↦ (F₁.map fun T₁ ↦ PowerSeries.X *
        PowerSeries.derivative (cubAN_ssVal T₀ n) * cubAN_ssVal T₁ n).sum).sum := by
    simp only [cubAN_famVal, map_list_sum, List.map_map, Function.comp_def,
      List.sum_map_mul_left, List.sum_map_mul_right]
  rw [hL, map_list_sum, List.map_map, cubAN_famEuler, List.map_flatMap, cubAN_ae_sum_flatMap]
  congr 1
  refine List.map_congr_left fun T₀ hT₀ ↦ ?_
  simp only [Function.comp_apply]
  rw [map_list_sum, List.map_map, List.map_flatMap, cubAN_ae_sum_flatMap]
  congr 1
  refine List.map_congr_left fun T₁ hT₁ ↦ ?_
  simp only [Function.comp_apply]
  rw [cubAN_euler_extract T₀ T₁ (h₀ T₀ hT₀) (h₁ T₁ hT₁) n, cubAN_eulerFam, List.map_map,
    Finset.sum_map_toList]
  rfl

/-- For a term with the bounds of `cubAN_termWF`, the reduction modulo `2^p` of its integer value
is its value in `ℤ/2^p`. -/
theorem cubAN_termVal_cast (T : cubAN_Term) (hT : cubAN_termWF T) (p n : ℕ) :
    ((cubAN_termVal T n : ℤ) : ZMod (2 ^ p)) = cubAN_termValMod p T n := by
  have hbd : ∀ x : Fin T.d → ℕ, cubAM_Holds T.rel (Fin.cons n x) →
      ∀ i, x i < 2 * (n + 1) + 1 :=
    fun x hx i ↦ Nat.lt_succ_of_le ((hT n x hx).1 i)
  rw [cubAN_termVal, cubAN_termValMod, cubAM_affSum_def, cubAM_affSum_def,
    cubAN_finsum_eq_box _ _ _ hbd, cubAN_finsum_eq_box _ _ _ hbd, Int.cast_sum]

end Ising3D
