import Ising.PaperII.Automata.NormalForms.AlgMul
import Ising.PaperII.Automata.NormalForms.AlgEuler
import Ising.PaperII.Automata.NormalForms.SlotSum
import Ising.PaperII.Automata.NormalForms.Marked

/-!
# Stage AN: the normal form of `z P_{T_L}'/P_{T_L}` modulo `2^p`

Assembly of the normal-form theorem of the proof of Theorem `mod:automaticity` of
`manuscript/cubic_ising_ams.tex` (tex l.2785-2973). For every `p` and `n`, with `L = 2n + 3`,

  `[zⁿ] z P_{T_L}'(z)/P_{T_L}(z) ≡ ∑_{T ∈ cubAN_terms p} ∑_{x : (n, x) ∈ S_T}
      coef_T · mult_T(n, x) · ∏_a ĝ_{lab_T a}(arg_{T,a}(n, x))   (mod 2^p)`,

with finitely many explicit terms `T` (independent of `n`), affine relations `S_T`, affine Euler
multipliers and affine Green arguments (`cubAN_normal_form`), and the bounds required by the
bounded affine summation theorem (`cubAN_terms_WF`). Combined with the Euler form of `E_n`
(`cubAN_energy_nf`) this expresses `E_n mod 2^p` by the normal form.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The sum of a `flatMap` is the sum of the sums of the blocks. -/
theorem cubAN_nm_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- `ssX` is the only member of `[ssX]`, and it is well formed. -/
theorem cubAN_nm_X_WF : ∀ T ∈ [cubAN_ssX], cubAN_ssWF T := by
  intro T hT
  rw [List.mem_singleton] at hT
  rw [hT]
  exact cubAN_ssWF_X

/-- The value of the family `[ssX]` is `z`. -/
theorem cubAN_nm_famVal_X (n : ℕ) : cubAN_famVal [cubAN_ssX] n = PowerSeries.X := by
  simp [cubAN_famVal, cubAN_ssVal_X]

/-- The family of the second factor of a marked term is well formed. -/
theorem cubAN_nm_rest_WF (ℓ : ℕ) (k : Fin (ℓ + 1) → ℕ) :
    ∀ T ∈ cubAN_famScale ((-1) ^ ℓ) (cubAN_famProd ℓ fun i ↦ cubAN_Yfam (k i.succ)),
      cubAN_ssWF T :=
  cubAN_famWF_scale _ (cubAN_famWF_prod ℓ _ fun i ↦ cubAN_Yfam_WF (k i.succ))

/-- The members of `cubAN_kset p ℓ` have all entries `≥ 1` and total `< p`. -/
theorem cubAN_nm_mem_kset {p ℓ : ℕ} {k : Fin (ℓ + 1) → ℕ} (hk : k ∈ cubAN_kset p ℓ) :
    (∀ i, 1 ≤ k i) ∧ ∑ i, k i < p := by
  rw [cubAN_kset, mem_filter, Fintype.mem_piFinset] at hk
  exact ⟨fun i ↦ (mem_Icc.mp (hk.1 i)).1, hk.2⟩

/-- The `n`-th coefficient of the first part, `z · first`, is the sum of the integer values of
the first-term Euler terms. -/
theorem cubAN_nm_first_coeff (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * cubAN_first n) =
      ((cubAN_famEuler [cubAN_ssX] cubAN_firstFam).map fun T ↦ cubAN_termVal T n).sum := by
  rw [← cubAN_famEuler_val _ _ cubAN_nm_X_WF cubAN_firstFam_WF, cubAN_nm_famVal_X,
    PowerSeries.derivative_X, mul_one, cubAN_first_eq]

/-- The `n`-th coefficient of a marked part is the sum of the integer values of its Euler
terms. -/
theorem cubAN_nm_marked_coeff (p n : ℕ) (c : Σ ℓ : ℕ, Fin (ℓ + 1) → ℕ)
    (hc : c ∈ (range p).sigma (cubAN_kset p)) :
    PowerSeries.coeff n ((-1) ^ c.1 * (PowerSeries.X *
        PowerSeries.derivative (cubAN_Ytil n (c.2 0)) * ∏ i : Fin c.1, cubAN_Ytil n (c.2 i.succ))) =
      ((cubAN_famEuler (cubAN_Yfam (c.2 0))
          (cubAN_famScale ((-1) ^ c.1) (cubAN_famProd c.1 fun i ↦ cubAN_Yfam (c.2 i.succ)))).map
        fun T ↦ cubAN_termVal T n).sum := by
  obtain ⟨hk1, -⟩ := cubAN_nm_mem_kset (mem_sigma.mp hc).2
  rw [← cubAN_famEuler_val _ _ (cubAN_Yfam_WF _) (cubAN_nm_rest_WF _ _),
    cubAN_famVal_scale _ (cubAN_famWF_prod _ _ fun i ↦ cubAN_Yfam_WF _),
    cubAN_famVal_prod _ _ (fun i ↦ cubAN_Yfam_WF _), ← cubAN_Ytil_eq n _ (hk1 0)]
  have h : ∀ i : Fin c.1, cubAN_famVal (cubAN_Yfam (c.2 i.succ)) n = cubAN_Ytil n (c.2 i.succ) :=
    fun i ↦ (cubAN_Ytil_eq n _ (hk1 i.succ)).symm
  simp only [h]
  push_cast
  ring_nf

/-- The integer values of all normal-form terms add up to the integer value of the right-hand
side of the marked expansion. -/
theorem cubAN_nm_coeff_rhs (p n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * cubAN_first n +
        ∑ c ∈ (range p).sigma (cubAN_kset p),
          (-1) ^ c.1 * (PowerSeries.X * PowerSeries.derivative (cubAN_Ytil n (c.2 0)) *
            ∏ i : Fin c.1, cubAN_Ytil n (c.2 i.succ))) =
      ((cubAN_terms p).map fun T ↦ cubAN_termVal T n).sum := by
  rw [map_add, map_sum, cubAN_nm_first_coeff, cubAN_terms, List.map_append, List.sum_append,
    cubAN_markedTerms, List.map_flatMap, cubAN_nm_sum_flatMap, Finset.sum_map_toList]
  congr 1
  exact Finset.sum_congr rfl fun c hc ↦ cubAN_nm_marked_coeff p n c hc

/-- Every normal-form term satisfies the bounds of `cubAN_termWF`, has at most
`max 1 (2(p - 1))` Green factors, and has `d = 4g` variables (three cell coordinates and one
degree per Green factor). -/
theorem cubAN_terms_WF (p : ℕ) :
    ∀ T ∈ cubAN_terms p, cubAN_termWF T ∧ T.g ≤ max 1 (2 * (p - 1)) ∧ T.d = 4 * T.g := by
  intro T hT
  rw [cubAN_terms, List.mem_append] at hT
  rcases hT with hT | hT
  · obtain ⟨hWF, T₀, hT₀, T₁, hT₁, hg, hd⟩ :=
      cubAN_famEuler_mem _ _ cubAN_nm_X_WF cubAN_firstFam_WF T hT
    rw [List.mem_singleton] at hT₀
    subst hT₀
    obtain ⟨hg1, hs1⟩ := cubAN_firstFam_g T₁ hT₁
    have h0s : cubAN_ssX.s = 0 := rfl
    have h0g : cubAN_ssX.g = 0 := rfl
    refine ⟨hWF, ?_, ?_⟩
    · rw [hg, hg1, h0g]
      exact le_max_left _ _
    · rw [hd, hg]
      omega
  · rw [cubAN_markedTerms, List.mem_flatMap] at hT
    obtain ⟨c, hc, hT⟩ := hT
    rw [mem_toList] at hc
    obtain ⟨-, hsum⟩ := cubAN_nm_mem_kset (mem_sigma.mp hc).2
    obtain ⟨hWF, T₀, hT₀, T₁, hT₁, hg, hd⟩ :=
      cubAN_famEuler_mem _ _ (cubAN_Yfam_WF _) (cubAN_nm_rest_WF _ _) T hT
    obtain ⟨T', hT', hg', hs'⟩ := cubAN_famScale_mem hT₁
    obtain ⟨hg0, hs0⟩ := cubAN_Yfam_g _ T₀ hT₀
    obtain ⟨hgp, hsp⟩ := cubAN_famProd_g c.1 _ (fun i ↦ 2 * c.2 i.succ)
      (fun i ↦ cubAN_Yfam_g _) T' hT'
    refine ⟨hWF, ?_, ?_⟩
    · rw [hg, hg']
      have h1 : ∑ i, c.2 i = c.2 0 + ∑ i : Fin c.1, c.2 i.succ := Fin.sum_univ_succ _
      have h2 : ∑ i : Fin c.1, 2 * c.2 i.succ = 2 * ∑ i : Fin c.1, c.2 i.succ := by
        rw [Finset.mul_sum]
      refine le_trans ?_ (le_max_right _ _)
      omega
    · rw [hd, hg]
      omega

/-- **The normal form of `z P_{T_L}'/P_{T_L}` modulo `2^p`.** For all `p, n`, with
`L = 2n + 3` and `P_{T_L} = torusHtPoly L`, the residue of `[zⁿ] z P_{T_L}'/P_{T_L}` modulo
`2^p` is the sum over the explicit finite list `cubAN_terms p` of the bounded affine sums
`∑_{x : (n, x) ∈ S_T} coef_T · mult_T(n, x) · ∏_a ĝ_{lab_T a}(arg_{T,a}(n, x))`. -/
theorem cubAN_normal_form (p n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
          Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ))) = cubAN_nf p n := by
  rw [cubAN_lhs_decomp, PowerSeries.coeff_map, cubAN_nm_coeff_rhs, cubAN_nf, map_list_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun T hT ↦ ?_)
  exact cubAN_termVal_cast T (cubAN_terms_WF p T hT).1 p n

/-- **The energy residues in normal form.** If `E_n = k ∈ ℤ`, then
`k · (2n + 3)³ ≡ ∑_T ∑_{x : (n, x) ∈ S_T} coef_T · mult_T · ∏ ĝ (mod 2^p)`
(eq. `mod:eq-bulk-torus` with `L = L_n = 2n + 3`). -/
theorem cubAN_energy_nf (p n : ℕ) (k : ℤ) (hk : cubAB_E n = k) :
    (k : ZMod (2 ^ p)) * ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3 = cubAN_nf p n := by
  rw [← cubAN_normal_form, PowerSeries.coeff_map, ← cubAN_energy_coeff n k hk, eq_intCast]
  push_cast
  rfl

/-- `L_n = 2n + 3` is odd, hence a unit modulo `2^p`. -/
theorem cubAN_isUnit_L (p n : ℕ) : IsUnit ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) := by
  rw [ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right p ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

/-- On `ℕ⁴` the zero-extended Green array is the coefficient array of the rational series
`adj(Â)_{αβ} / det Â` of stage AL, reduced modulo `2^p`. -/
theorem cubAN_ghat_ratArray (α β : Fin 18) (p : ℕ) (y : Fin 4 → ℕ) :
    ((cubAN_ghat (α, β) fun j ↦ (y j : ℤ) : ℤ) : ZMod (2 ^ p)) =
      cubAL_ratArray (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p y := by
  have hpos : ∀ j, (0 : ℤ) ≤ (y j : ℤ) := fun j ↦ Int.natCast_nonneg _
  simp only [cubAN_ghat, hpos, implies_true, ↓reduceIte, Int.toNat_natCast, cubAL_ratArray,
    cubAL_coeffArray, cubAL_ratSeries]
  rw [cubAK_Ghat_eq]

end Ising3D
