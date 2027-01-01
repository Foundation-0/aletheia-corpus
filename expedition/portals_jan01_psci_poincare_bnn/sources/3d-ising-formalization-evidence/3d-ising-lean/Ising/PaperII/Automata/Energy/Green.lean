import Ising.PaperII.Automata.Energy.Sys
import Ising.PaperII.Automata.NormalForms.Main

/-!
# Stage AO, part 2: the Cartier system of the ordinary Green matrix (I70)

`manuscript/cubic_ising_ams.tex`, the claim after Theorem `mod:thm-rational` (tex 2577-2586):
the theorem `mod:thm-rational` applies to the entries of the ordinary Green matrix
`Ĝ = adj(Â)/det Â` (eq. `mod:eq-ordinary-green`, stage AK) with the common denominator
`Q = det Â`, and the degree estimates after eq. `mod:eq-index-shift` permit the uniform choices
`D_z = 18μ_p`, `D_{X_i} = 36μ_p`.

* `cubAO_greenSys p`: the single Cartier system (stage AL's `cubAL_cartierSys`) of the
  denominator `det Â` with the uniform bounds `cubAL_greenBound p = (18μ_p, 36μ_p, 36μ_p, 36μ_p)`;
* `cubAO_greenInit p (α, β)`: its initial numerator state `adj(Â)_{αβ} (det Â)^{μ_p - 1} mod 2^p`;
* `cubAO_greenSys_gen`: started there, it produces the coefficient array of `Ĝ_{αβ}` modulo `2^p`
  (variables `(z, X_1, X_2, X_3)`, indices `0, 1, 2, 3`);
* `cubAO_ghat_gen`: the same for stage AN's zero-extended arrays `ĝ_{αβ}` restricted to `ℕ⁴`;
* `cubAO_greenState_card_le`: at most `(2^p)^{(18μ_p + 1)(36μ_p + 1)^3}` numerator states.
-/

set_option autoImplicit false

namespace Ising3D

open MvPolynomial

/-- The numerator states of a Cartier system, as a `Fintype` (they form a finite set). -/
noncomputable instance cubAO_numState_fintype {d : ℕ} (p : ℕ) (D : Fin d → ℕ) :
    Fintype (cubAL_numState p D) :=
  Fintype.ofFinite _

/-- The common denominator `det Â` has degree at most `(18, 36, 36, 36)` in `(z, X_1, X_2, X_3)`
(stage AK, tex 2419-2422). -/
theorem cubAO_det_le_greenDeg (i : Fin 4) : degreeOf i cubAK_Ahat.det ≤ cubAL_greenDeg i :=
  cubAL_le_greenDeg cubAK_degreeOf_det.1 cubAK_degreeOf_det.2 i

/-- Every adjugate entry `adj(Â)_{αβ}` has degree at most `(17, 34, 34, 34)`, hence at most
`(18, 36, 36, 36)` (stage AK, tex 2419-2422). -/
theorem cubAO_adj_le_greenDeg (α β : Fin 18) (i : Fin 4) :
    degreeOf i (cubAK_Ahat.adjugate α β) ≤ cubAL_greenDeg i :=
  cubAL_le_greenDeg ((cubAK_degreeOf_adjugate α β).1.trans (by norm_num))
    (fun j hj ↦ ((cubAK_degreeOf_adjugate α β).2 j hj).trans (by norm_num)) i

/-- The Cartier system of the ordinary Green matrix modulo `2^p` (tex 2577-2586): numerator
states `N` with `deg_z N ≤ 18μ_p`, `deg_{X_i} N ≤ 36μ_p`, transitions
`N ↦ Λ_ε(N (det Â)^{μ_p}) mod 2^p`, output `N(0)`. It depends only on `p` and the fixed local
matrix, not on the entry `(α, β)` nor on any requested index. -/
noncomputable def cubAO_greenSys (p : ℕ) :
    cubAL_StateSys 4 (cubAL_numState p (cubAL_greenBound p)) (ZMod (2 ^ p)) :=
  cubAL_cartierSys cubAK_Ahat.det p (cubAL_greenBound p)
    (cubAL_uniform_admissible p cubAL_greenDeg cubAO_det_le_greenDeg)

/-- The initial numerator state `N_0 = adj(Â)_{αβ} (det Â)^{μ_p - 1} mod 2^p` of the entry
`Ĝ_{αβ}`, in the uniform state set of `cubAO_greenSys p`. -/
noncomputable def cubAO_greenInit (p : ℕ) (lab : Fin 18 × Fin 18) :
    cubAL_numState p (cubAL_greenBound p) :=
  cubAL_uniformInit (cubAK_Ahat.adjugate lab.1 lab.2) cubAK_Ahat.det p cubAL_greenDeg
    (cubAO_adj_le_greenDeg lab.1 lab.2) cubAO_det_le_greenDeg

/-- The rational coefficient array of `adj(Â)_{αβ}/det Â` modulo `2^p` (stage AL) is the
coefficient array of the ordinary Green entry `Ĝ_{αβ}` modulo `2^p`. -/
theorem cubAO_ratArray_eq_Ghat (α β : Fin 18) (p : ℕ) (y : Fin 4 → ℕ) :
    cubAL_ratArray (cubAK_Ahat.adjugate α β) cubAK_Ahat.det p y =
      ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm y) (cubAK_Ghat α β) : ℤ) :
        ZMod (2 ^ p)) := by
  simp only [cubAL_ratArray, cubAL_coeffArray, cubAL_ratSeries]
  rw [cubAK_Ghat_eq]

/-- The Green Cartier system produces, from the initial state of `(α, β)`, the coefficient array
of `adj(Â)_{αβ}/det Â` modulo `2^p` (Theorem `mod:thm-rational` with the uniform bounds). -/
theorem cubAO_greenSys_gen (p : ℕ) (lab : Fin 18 × Fin 18) :
    cubAL_Gen (cubAO_greenSys p) (cubAO_greenInit p lab)
      (cubAL_ratArray (cubAK_Ahat.adjugate lab.1 lab.2) cubAK_Ahat.det p) :=
  (cubAL_green_uniform _ cubAK_constantCoeff_det_Ahat cubAK_degreeOf_det.1 cubAK_degreeOf_det.2
    p _ (cubAK_degreeOf_adjugate lab.1 lab.2).1 (cubAK_degreeOf_adjugate lab.1 lab.2).2).2

/-- The Green Cartier system produces the coefficient array of `Ĝ_{αβ}` modulo `2^p`. -/
theorem cubAO_greenSys_gen_Ghat (p : ℕ) (α β : Fin 18) :
    cubAL_Gen (cubAO_greenSys p) (cubAO_greenInit p (α, β))
      (fun y ↦ ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm y) (cubAK_Ghat α β) : ℤ) :
        ZMod (2 ^ p))) := by
  have h := cubAO_greenSys_gen p (α, β)
  intro ℓ n hn
  rw [h ℓ n hn, cubAO_ratArray_eq_Ghat]

/-- The Green Cartier system produces stage AN's zero-extended Green array `ĝ_{αβ}` (restricted
to `ℕ⁴`) modulo `2^p`. -/
theorem cubAO_ghat_gen (p : ℕ) (lab : Fin 18 × Fin 18) :
    cubAL_Gen (cubAO_greenSys p) (cubAO_greenInit p lab)
      (fun y ↦ ((cubAN_ghat lab fun t ↦ (y t : ℤ) : ℤ) : ZMod (2 ^ p))) := by
  have h := cubAO_greenSys_gen p lab
  intro ℓ n hn
  rw [h ℓ n hn]
  exact (cubAN_ghat_ratArray lab.1 lab.2 p n).symm

/-- The Green Cartier system is padding-invariant (`det Â` has constant term `1`). -/
theorem cubAO_greenSys_padInv (p : ℕ) : cubAL_PadInv (cubAO_greenSys p) :=
  cubAL_cartierSys_padInv cubAK_constantCoeff_det_Ahat p _ _

/-- The number of coefficient slots of a numerator state:
`∏_i (D_i + 1) = (18μ_p + 1)(36μ_p + 1)^3`. -/
theorem cubAO_greenSlots (p : ℕ) :
    ∏ i, (cubAL_greenBound p i + 1) = (18 * cubAL_mu p + 1) * (36 * cubAL_mu p + 1) ^ 3 := by
  obtain ⟨h0, hX⟩ := cubAL_greenBound_eq p
  rw [Fin.prod_univ_four, h0, hX 1 (by decide), hX 2 (by decide), hX 3 (by decide)]
  ring

/-- The Green Cartier system has at most `(2^p)^{(18μ_p + 1)(36μ_p + 1)^3}` numerator states
(Theorem `mod:thm-rational`, tex 2561-2564, with the uniform bounds). -/
theorem cubAO_greenState_card_le (p : ℕ) :
    Nat.card (cubAL_numState p (cubAL_greenBound p)) ≤
      (2 ^ p) ^ ((18 * cubAL_mu p + 1) * (36 * cubAL_mu p + 1) ^ 3) := by
  rw [← cubAO_greenSlots]
  exact cubAL_numState_card_le p _

end Ising3D
