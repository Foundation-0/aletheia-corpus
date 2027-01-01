import Ising.PaperII.MagneticField.NormalForms.Main
import Ising.PaperII.Automata.Energy.Main

/-!
# Stage ExAN, part 1: the Cartier systems of the rational arrays of the joint normal form

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, proof of the
joint arithmetic structure (`field:local-auto`, clause (b)), tex l.4089: "The local rational
coefficient arrays have constructible finite joint kernels by theorem `mod:thm-rational`."

The arrays of the normal form of stage ExAM are the coefficient arrays of the rational series
`exAM_num lab / exAM_den lab` in the five variables `(v, q, X₁, X₂, X₃)`: the entries of the
ordinary Green matrix `Ĝ = 𝓑̂⁻¹` (denominator `det 𝓑̂`) and of the onsite matrix `a(v)`
(denominator `det 𝓑(v, 0, 1)`). Stage ExAM bounds the degrees of numerators and denominators by
`22` in `v` and `44` in the other variables. As in the zero-field case (tex 2577-2586, stage
AO), this permits the uniform choices `D_v = 22 μ_p`, `D_q = D_{X_i} = 44 μ_p`
(`μ_p = 2^{p-1}`): all arrays are produced by Cartier systems on ONE state set, the numerators
`N ∈ (ℤ/2^p)[v, q, X]` with these degree bounds.

* `exAN_greenSys p lab`: the Cartier system of the denominator of `lab` with the uniform bounds
  (it depends on `lab` only through the denominator, i.e. through the kind of the label);
* `exAN_greenInit p lab`: its initial numerator state `num · den^{μ_p - 1} mod 2^p`;
* `exAN_greenSys_gen`: it produces stage ExAM's zero-extended array `ĝ_{lab}` on `ℕ⁵`;
* `exAN_greenState_card_le`: at most `(2^p)^{(22μ_p + 1)(44μ_p + 1)^4}` numerator states;
* `exAN_constSys`: the one-state system of a constant weight.
-/

set_option autoImplicit false

namespace Ising3D

open MvPolynomial

/-- The degree budget `(22, 44, 44, 44, 44)` in the variables `(v, q, X₁, X₂, X₃)` of the
rational arrays of stage ExAM (`exAM_degreeOf_den`, `exAM_degreeOf_num`). -/
def exAN_greenDeg : Fin 5 → ℕ :=
  ![22, 44, 44, 44, 44]

/-- The uniform degree bounds `D_v = 22 μ_p`, `D_q = D_{X_i} = 44 μ_p` of the numerator
states. -/
def exAN_greenBound (p : ℕ) (i : Fin 5) : ℕ :=
  cubAL_mu p * exAN_greenDeg i

/-- Degree bounds `22` in `v` and `44` in the other variables give `deg ≤ exAN_greenDeg`. -/
theorem exAN_le_greenDeg {G : MvPolynomial (Fin 5) ℤ} (hz : degreeOf 0 G ≤ 22)
    (hX : ∀ i : Fin 5, i ≠ 0 → degreeOf i G ≤ 44) (i : Fin 5) :
    degreeOf i G ≤ exAN_greenDeg i := by
  fin_cases i
  · exact hz
  all_goals exact hX _ (by decide)

/-- The denominators of the arrays have degrees at most `(22, 44, 44, 44, 44)`. -/
theorem exAN_den_le_greenDeg (lab : exAM_Lab) (i : Fin 5) :
    degreeOf i (exAM_den lab) ≤ exAN_greenDeg i :=
  exAN_le_greenDeg (exAM_degreeOf_den lab).1 (exAM_degreeOf_den lab).2 i

/-- The numerators of the arrays have degrees at most `(21, 42, 42, 42, 42)`, hence at most
`(22, 44, 44, 44, 44)`. -/
theorem exAN_num_le_greenDeg (lab : exAM_Lab) (i : Fin 5) :
    degreeOf i (exAM_num lab) ≤ exAN_greenDeg i :=
  exAN_le_greenDeg ((exAM_degreeOf_num lab).1.trans (by norm_num))
    (fun j hj ↦ ((exAM_degreeOf_num lab).2 j hj).trans (by norm_num)) i

/-- `D_v = 22 μ_p` and `D_q = D_{X_i} = 44 μ_p`. -/
theorem exAN_greenBound_eq (p : ℕ) :
    exAN_greenBound p 0 = 22 * cubAL_mu p ∧
      ∀ i : Fin 5, i ≠ 0 → exAN_greenBound p i = 44 * cubAL_mu p := by
  refine ⟨by simp [exAN_greenBound, exAN_greenDeg, mul_comm], fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  all_goals simp [exAN_greenBound, exAN_greenDeg, mul_comm]

/-- The Cartier system of the rational array of the label `lab` modulo `2^p` (Theorem
`mod:thm-rational` with the uniform bounds): numerator states `N` with `deg_v N ≤ 22 μ_p` and
`deg N ≤ 44 μ_p` in the other variables, transitions `N ↦ Λ_ε(N den^{μ_p}) mod 2^p`, output
`N(0)`. The state set depends on `p` only; the transitions depend on `lab` only through its
denominator (`det 𝓑̂` for the Green entries, `det 𝓑(v, 0, 1)` for the onsite entries). -/
noncomputable def exAN_greenSys (p : ℕ) (lab : exAM_Lab) :
    cubAL_StateSys 5 (cubAL_numState p (exAN_greenBound p)) (ZMod (2 ^ p)) :=
  cubAL_cartierSys (exAM_den lab) p (exAN_greenBound p)
    (cubAL_uniform_admissible p exAN_greenDeg (exAN_den_le_greenDeg lab))

/-- The initial numerator state `N_0 = num · den^{μ_p - 1} mod 2^p` of the array of `lab`, in
the uniform state set. -/
noncomputable def exAN_greenInit (p : ℕ) (lab : exAM_Lab) :
    cubAL_numState p (exAN_greenBound p) :=
  cubAL_uniformInit (exAM_num lab) (exAM_den lab) p exAN_greenDeg (exAN_num_le_greenDeg lab)
    (exAN_den_le_greenDeg lab)

/-- The Cartier system of `lab` produces the coefficient array of `num / den` modulo `2^p`. -/
theorem exAN_greenSys_gen_ratArray (p : ℕ) (lab : exAM_Lab) :
    cubAL_Gen (exAN_greenSys p lab) (exAN_greenInit p lab)
      (cubAL_ratArray (exAM_num lab) (exAM_den lab) p) :=
  cubAL_uniform_gen (exAM_num lab) (exAM_den lab) (exAM_constantCoeff_den lab) p exAN_greenDeg
    (exAN_num_le_greenDeg lab) (exAN_den_le_greenDeg lab)

/-- The Cartier system of `lab` produces stage ExAM's zero-extended array `ĝ_{lab}` (restricted
to `ℕ⁵`) modulo `2^p`. -/
theorem exAN_greenSys_gen (p : ℕ) (lab : exAM_Lab) :
    cubAL_Gen (exAN_greenSys p lab) (exAN_greenInit p lab)
      (fun y ↦ ((exAM_ghat lab fun t ↦ (y t : ℤ) : ℤ) : ZMod (2 ^ p))) := by
  have h := exAN_greenSys_gen_ratArray p lab
  intro ℓ n hn
  rw [h ℓ n hn]
  exact (exAM_ghat_ratArray lab p n).symm

/-- The Cartier systems of the arrays are padding-invariant (the denominators have constant
term `1`). -/
theorem exAN_greenSys_padInv (p : ℕ) (lab : exAM_Lab) : cubAL_PadInv (exAN_greenSys p lab) :=
  cubAL_cartierSys_padInv (exAM_constantCoeff_den lab) p _ _

/-- The number of coefficient slots of a numerator state:
`∏_i (D_i + 1) = (22μ_p + 1)(44μ_p + 1)^4`. -/
theorem exAN_greenSlots (p : ℕ) :
    ∏ i, (exAN_greenBound p i + 1) = (22 * cubAL_mu p + 1) * (44 * cubAL_mu p + 1) ^ 4 := by
  obtain ⟨h0, hX⟩ := exAN_greenBound_eq p
  rw [Fin.prod_univ_five, h0, hX 1 (by decide), hX 2 (by decide), hX 3 (by decide),
    hX 4 (by decide)]
  ring

/-- The bound `(2^p)^{(22μ_p + 1)(44μ_p + 1)^4}` on the number of numerator states of the
Cartier systems of the arrays. -/
def exAN_greenCard (p : ℕ) : ℕ :=
  (2 ^ p) ^ ((22 * cubAL_mu p + 1) * (44 * cubAL_mu p + 1) ^ 4)

/-- The Cartier systems of the arrays have at most `(2^p)^{(22μ_p + 1)(44μ_p + 1)^4}` numerator
states (Theorem `mod:thm-rational` with the uniform bounds). -/
theorem exAN_greenState_card_le (p : ℕ) :
    Nat.card (cubAL_numState p (exAN_greenBound p)) ≤ exAN_greenCard p := by
  rw [exAN_greenCard, ← exAN_greenSlots]
  exact cubAL_numState_card_le p _

/-- The constant weight `c` on `ℕ^d`, as a one-state system. -/
def exAN_constSys (d : ℕ) {R : Type*} (c : R) : cubAL_StateSys d Unit R :=
  ⟨fun _ _ ↦ (), fun _ ↦ c⟩

/-- The one-state system produces the constant weight `c`. -/
theorem exAN_constSys_gen (d : ℕ) {R : Type*} (c : R) :
    cubAL_Gen (exAN_constSys d c) () fun _ ↦ c :=
  fun _ _ _ ↦ rfl

end Ising3D
