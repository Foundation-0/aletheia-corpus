import Ising.PaperII.Automata.Energy.Energy

/-!
# Stage AO: entry points (Theorem `mod:automaticity` and the Green instance of I70)

Stage AO of `manuscript/cubic_ising_ams.tex` ("Arithmetic and finite-volume representations for
the cubic Ising pressure"), Section `mod:sec-energy` (tex 2774-2995) and the claim after the theorem
`mod:thm-rational` (tex 2577-2586):

* `cubAO_main_I76`: Theorem `mod:automaticity` (inventory I76): for every `p`, the sequences
  `n ↦ E_n mod 2^p` and `n ↦ h_n mod 2^p` have finite binary kernels, produced by explicit
  finite state systems (`cubAO_ESys p`, `cubAO_hSys p`) whose state sets depend only on `p`,
  with explicit cardinality bounds; the intermediate automaticity of
  `[zⁿ] z P_{T_{L_n}}'/P_{T_{L_n}} mod 2^p` (`cubAO_nfSys p`);
* `cubAO_main_Linv`: `L_n = 2n + 3` is odd, `L_{n + 2^{p-1}} ≡ L_n (mod 2^p)`, and
  `L_n^{-3} mod 2^p` is periodic and automatic (tex 2968-2973);
* `cubAO_main_I70`: the claim of tex 2577-2586 for the actual ordinary Green matrix
  `Ĝ = adj(Â)/det Â` of stage AK (inventory I70): common denominator, uniform bounds
  `D_z = 18μ_p`, `D_{X_i} = 36μ_p`, one Cartier system for all entries;
* `cubAO_main_stateData`: the systems of `E_n mod 2^p` and `h_n mod 2^p` as the data
  `(S_p, δ_{p,0}, δ_{p,1}, c_p, s_p)` of Section `mod:sec-state-equations` (stage AP), with
  `c_p(δ_{p,0} s) = c_p(s)` (eq. `mod:eq-output-zero`) and `e_{p,s_p}(n) = E_n mod 2^p`.

No statement is instantiated at a concrete `p`, and no automaton state is evaluated.
-/

set_option autoImplicit false

namespace Ising3D

/-- **[I76] Theorem `mod:automaticity`** (tex 2785-2995). For every `p` (the paper takes
`p ≥ 1`; the statement holds for all `p`):

1. (`E_n`) `cubAO_Emod p n` is the residue of the integer `E_n` modulo `2^p`; the sequence
   `n ↦ E_n mod 2^p` has a finite binary kernel; it is produced (least significant digit
   first, for every word length containing the binary expansion of `n`) by the explicit finite
   state system `cubAO_ESys p` from the distinguished state `cubAO_EInit p`; the system is
   padding-invariant; its state set `cubAO_EState p` depends only on `p` (not on the
   requested index `n`) and has at most `cubAO_EBound p` elements; hence the binary kernel has
   at most `cubAO_EBound p` elements. The system is built uniformly in `p` from the finite local
   matrix (the Cartier system `cubAO_greenSys p` of `Ĝ`, with polynomial arithmetic modulo
   `2^p`), finitely many integer affine relations (stage AN's terms `cubAN_terms p` and stage
   AM's carry recognizers) and the residue system of `L_n^{-3}`.
2. (`h_n`) the same for `n ↦ h_n mod 2^p`, with `cubAO_hSys p`, `cubAO_hInit p`,
   `cubAO_hState p` and the bound `cubAO_hBound p`; the system sums the automatic weight
   `E_m mod 2^p` over the single auxiliary index `m = n + 1` (as in the paper, `h_n = E_{n+1}`).
3. (torus) the normal-form system `cubAO_nfSys p` produces
   `n ↦ [zⁿ] z P_{T_{L_n}}'(z)/P_{T_{L_n}}(z) mod 2^p`, `L_n = 2n + 3`,
   `P_{T_L} = torusHtPoly L` (tex 2966-2967). -/
theorem cubAO_main_I76 (p : ℕ) :
    ((∀ (n : ℕ) (k : ℤ), cubAB_E n = k → cubAO_Emod p n = (k : ZMod (2 ^ p))) ∧
      cubAL_IsAuto (cubAL_ofSeq (cubAO_Emod p)) ∧
      cubAL_Gen (cubAO_ESys p) (cubAO_EInit p) (cubAL_ofSeq (cubAO_Emod p)) ∧
      cubAL_PadInv (cubAO_ESys p) ∧
      Nat.card (cubAO_EState p) ≤ cubAO_EBound p ∧
      (cubAL_kernel (cubAL_ofSeq (cubAO_Emod p))).ncard ≤ cubAO_EBound p) ∧
    ((∀ (n : ℕ) (k : ℤ), cubAB_h n = k → cubAO_hmod p n = (k : ZMod (2 ^ p))) ∧
      cubAL_IsAuto (cubAL_ofSeq (cubAO_hmod p)) ∧
      cubAL_Gen (cubAO_hSys p) (cubAO_hInit p) (cubAL_ofSeq (cubAO_hmod p)) ∧
      cubAL_PadInv (cubAO_hSys p) ∧
      Nat.card (cubAO_hState p) ≤ cubAO_hBound p ∧
      (cubAL_kernel (cubAL_ofSeq (cubAO_hmod p))).ncard ≤ cubAO_hBound p) ∧
    cubAL_Gen (cubAO_nfSys p) (cubAO_nfInit p) (cubAL_ofSeq fun n ↦
      PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
          Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ)))) := by
  refine ⟨⟨cubAO_Emod_spec p, cubAL_isAuto_of_gen _ _ (cubAO_ESys_gen p), cubAO_ESys_gen p,
      cubAO_ESys_padInv p, cubAO_EState_card_le p,
      (cubAL_kernel_ncard_le _ _ (cubAO_ESys_gen p)).trans (cubAO_EState_card_le p)⟩,
    ⟨cubAO_hmod_spec p, cubAL_isAuto_of_gen _ _ (cubAO_hSys_gen p), cubAO_hSys_gen p,
      cubAO_hSys_padInv p, cubAO_hState_card_le p,
      (cubAL_kernel_ncard_le _ _ (cubAO_hSys_gen p)).trans (cubAO_hState_card_le p)⟩, ?_⟩
  have e : (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (torusHtPoly (2 * n + 3) : PowerSeries ℤ) *
          Ring.inverse (torusHtPoly (2 * n + 3) : PowerSeries ℤ)))) = cubAN_nf p :=
    funext (cubAN_normal_form p)
  rw [e]
  exact cubAO_nfSys_gen p

/-- **Periodicity of `L_n^{-3} mod 2^p`** (proof of Theorem `mod:automaticity`, tex 2968-2973).
With `L_n = 2n + 3`: `L_n` is odd; `L_{n + 2^{p-1}} ≡ L_n (mod 2^p)`; `L_n^{-3}` (the inverse
of the unit `L_n^3` in `ZMod (2^p)`) is periodic with period `2^{p-1}`; and it is automatic, by
the explicit padding-invariant residue system `cubAO_LinvSys p` with `(2^p)^2` states (Lemma
`mod:lem-kernel-operations`). -/
theorem cubAO_main_Linv (p : ℕ) :
    (∀ n : ℕ, Odd (2 * n + 3)) ∧
    (∀ n : ℕ,
      ((2 * (n + 2 ^ (p - 1)) + 3 : ℕ) : ZMod (2 ^ p)) = ((2 * n + 3 : ℕ) : ZMod (2 ^ p))) ∧
    (∀ n : ℕ, ((2 * n + 3 : ℕ) : ZMod (2 ^ p)) ^ 3 * cubAO_Linv p n = 1) ∧
    (∀ n : ℕ, cubAO_Linv p (n + 2 ^ (p - 1)) = cubAO_Linv p n) ∧
    cubAL_Gen (cubAO_LinvSys p) (cubAO_linInit p) (cubAL_ofSeq (cubAO_Linv p)) ∧
    cubAL_PadInv (cubAO_LinvSys p) ∧
    Nat.card (ZMod (2 ^ p) × ZMod (2 ^ p)) = (2 ^ p) ^ 2 ∧
    cubAL_IsAuto (cubAL_ofSeq (cubAO_Linv p)) :=
  ⟨cubAO_L_odd, cubAO_L_periodic p, cubAO_L_mul_Linv p, cubAO_Linv_periodic p,
    cubAO_LinvSys_gen p, cubAO_LinvSys_padInv p, cubAO_linSys_card p,
    cubAL_isAuto_of_gen _ _ (cubAO_LinvSys_gen p)⟩

/-- **[I70] Theorem `mod:thm-rational` for the ordinary Green matrix** (tex 2577-2586). The
entries of `Ĝ` (stage AK, variables `(z, X_1, X_2, X_3)` = indices `0, 1, 2, 3`) have the
common denominator `Q = det Â` with `Q(0) = 1`: `Ĝ_{αβ} = adj(Â)_{αβ} · Q⁻¹`. For every `p`,
the uniform choices are `D_z = 18μ_p`, `D_{X_i} = 36μ_p` (`μ_p = 2^{p-1}`); they dominate the
bounds `D_i` of Theorem `mod:thm-rational` for every entry; the single Cartier system
`cubAO_greenSys p` (depending only on `p` and the fixed local matrix) produces the coefficient
array of every `Ĝ_{αβ}` modulo `2^p` from the initial state `cubAO_greenInit p (α, β)`, for
every requested index; it is padding-invariant and has at most
`(2^p)^{(18μ_p + 1)(36μ_p + 1)^3}` states. -/
theorem cubAO_main_I70 (p : ℕ) :
    MvPolynomial.constantCoeff cubAK_Ahat.det = 1 ∧
    (∀ α β : Fin 18, cubAK_Ghat α β =
      (cubAK_Ahat.adjugate α β : MvPowerSeries (Fin 4) ℤ) *
        MvPowerSeries.invOfUnit (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) 1) ∧
    (cubAL_greenBound p 0 = 18 * cubAL_mu p ∧
      ∀ i : Fin 4, i ≠ 0 → cubAL_greenBound p i = 36 * cubAL_mu p) ∧
    (∀ (α β : Fin 18) (i : Fin 4),
      cubAL_D (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p i ≤ cubAL_greenBound p i) ∧
    (∀ α β : Fin 18, cubAL_Gen (cubAO_greenSys p) (cubAO_greenInit p (α, β))
      (cubAL_ratArray (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p)) ∧
    (∀ (α β : Fin 18) (y : Fin 4 → ℕ),
      cubAL_ratArray (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p y =
        ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm y) (cubAK_Ghat α β) : ℤ) :
          ZMod (2 ^ p))) ∧
    cubAL_PadInv (cubAO_greenSys p) ∧
    Nat.card (cubAL_numState p (cubAL_greenBound p)) ≤
      (2 ^ p) ^ ((18 * cubAL_mu p + 1) * (36 * cubAL_mu p + 1) ^ 3) :=
  ⟨cubAK_constantCoeff_det_Ahat, cubAK_Ghat_eq, cubAL_greenBound_eq p,
    fun α β ↦ (cubAL_green_uniform _ cubAK_constantCoeff_det_Ahat cubAK_degreeOf_det.1
      cubAK_degreeOf_det.2 p _ (cubAK_degreeOf_adjugate α β).1
      (cubAK_degreeOf_adjugate α β).2).1,
    fun α β ↦ cubAO_greenSys_gen p (α, β), fun α β ↦ cubAO_ratArray_eq_Ghat α β p,
    cubAO_greenSys_padInv p,
    cubAO_greenState_card_le p⟩

/-- **The finite state equations' data** (Section `mod:sec-state-equations`, tex 3000-3015,
for stage AQ). With `S_p = cubAO_EState p` (a `Fintype` with decidable equality),
`δ_{p,b} = cubAO_delta (cubAO_ESys p) b`, `c_p = (cubAO_ESys p).out` and
`s_p = cubAO_EInit p`: `c_p(δ_{p,0} s) = c_p(s)` for every state (eq. `mod:eq-output-zero`),
reading the canonical binary expansion of `n` from `s_p` outputs `E_n mod 2^p`, so stage AP's
state function `e_{p,s_p}` is `n ↦ E_n mod 2^p`. The same holds for `h_n mod 2^p` with
`cubAO_hSys p`, `cubAO_hInit p`. -/
theorem cubAO_main_stateData (p : ℕ) :
    ((∀ s, (cubAO_ESys p).out (cubAO_delta (cubAO_ESys p) 0 s) = (cubAO_ESys p).out s) ∧
      (∀ n : ℕ, (cubAO_ESys p).out
        (cubAP_run (cubAO_delta (cubAO_ESys p)) (cubAP_bits n) (cubAO_EInit p)) =
          cubAO_Emod p n) ∧
      cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) =
        cubAO_Emod p) ∧
    ((∀ s, (cubAO_hSys p).out (cubAO_delta (cubAO_hSys p) 0 s) = (cubAO_hSys p).out s) ∧
      (∀ n : ℕ, (cubAO_hSys p).out
        (cubAP_run (cubAO_delta (cubAO_hSys p)) (cubAP_bits n) (cubAO_hInit p)) =
          cubAO_hmod p n) ∧
      cubAP_stateFun (cubAO_delta (cubAO_hSys p)) (cubAO_hSys p).out (cubAO_hInit p) =
        cubAO_hmod p) :=
  ⟨⟨fun s ↦ cubAO_ESys_padInv p s, cubAO_apRun_gen _ _ (cubAO_ESys_gen p),
      funext (cubAO_apRun_gen _ _ (cubAO_ESys_gen p))⟩,
    ⟨fun s ↦ cubAO_hSys_padInv p s, cubAO_apRun_gen _ _ (cubAO_hSys_gen p),
      funext (cubAO_apRun_gen _ _ (cubAO_hSys_gen p))⟩⟩

end Ising3D
