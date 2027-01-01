import Ising.PaperII.Automata.DigitSeries.Galois
import Ising.PaperII.Automata.DigitSeries.Adic

/-!
# Stage AQ: entry points (digit series of `H₃` and exact reconstruction)

Leaf of stage AQ of the formalisation of `manuscript/cubic_ising_ams.tex`, Sections 16-17
(tex 3017-3028 instantiation, 3227-3266 clause (4), 3339-3525). One entry point per inventory
entry:

* I82 (4) (tex 3262-3266, 3330-3358), Theorem `mod:galois` (4): `cubAQ_main_I82_four`
  (`cubAQ_thm_galois_four`; generic form `cubAQ_four_generic`);
* I83 (tex 3361-3382), Corollary `mod:cor-digit-tower`: `cubAQ_main_I83`
  (`cubAQ_cor_digit_tower`);
* I84 (tex 3384-3388), remark: `cubAQ_main_I84` (`cubAQ_rem_independent`);
* I85 (tex 3393-3410), definitions of `r_p(n)` and `bal_{2^p}`: `cubAQ_main_I85`
  (`cubAQ_residue_defs`, `cubAQ_bal_spec`);
* I86 (tex 3412-3473), Theorem `bulk:recovery`: `cubAQ_main_I86` (`cubAQ_thm_recovery`);
* I87 (tex 3475-3513), Proposition `mod:prop-adic-reconstruction`: `cubAQ_main_I87`
  (`cubAQ_prop_adic`).

`cubAQ_main_stateInstance` records the instantiation (tex 3017-3028) of Proposition
`mod:prop-state-uniqueness` for the state system of stage AO. I88 (tex 3515-3525) is a
non-assertion and is not formalised. Nothing is instantiated at a
concrete `p` or `n`; no coefficient, digit or automaton state is evaluated.
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries
open scoped Matrix PowerSeries.WithPiTopology

/-- **Instantiation (tex 3017-3028)** of Proposition `mod:prop-state-uniqueness` for the state
system of `E_n mod 2^p` of stage AO, used by every entry of this stage. See
`cubAQ_state_instance`. -/
theorem cubAQ_main_stateInstance (p : ℕ) :
    (∃! e : cubAO_EState p → ℕ → ZMod (2 ^ p), (∀ s, e s 0 = (cubAO_ESys p).out s) ∧
        ∀ s n (b : Fin 2), e s (2 * n + b) = e (cubAO_delta (cubAO_ESys p) b s) n) ∧
    ((∀ s, cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out s 0 =
        (cubAO_ESys p).out s) ∧
      ∀ s n (b : Fin 2), cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out s
        (2 * n + b) = cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out
          (cubAO_delta (cubAO_ESys p) b s) n) ∧
    cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) =
      cubAO_Emod p ∧
    ∀ (n : ℕ) (k : ℤ), cubAB_E n = k → cubAO_Emod p n = (k : ZMod (2 ^ p)) :=
  cubAQ_state_instance p

/-- **Entry point I82 (4)**: Theorem `mod:galois`, clause (4) (tex 3262-3266, 3330-3358).
See `cubAQ_thm_galois_four` for the statement and its formulation notes; the generic form for
every state representation is `cubAQ_four_generic`. -/
theorem cubAQ_main_I82_four (p : ℕ) (Kbar : Type*) [Field Kbar]
    [Algebra (RatFunc (ZMod 2)) Kbar] [IsAlgClosure (RatFunc (ZMod 2)) Kbar]
    [Module (ZMod 2) Kbar] :
    (∀ j n, cubAQ_beta j n = 0 ∨ cubAQ_beta j n = 1) ∧
    (∀ j n, j < p → cubAP_digit p j (cubAO_hmod p n) = (cubAQ_beta j n : ZMod 2)) ∧
    (∀ j, j < p → cubAP_digitSeries (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out j
      (cubAO_EInit p) = PowerSeries.X * cubAQ_B j) ∧
    (∀ j, cubAP_digitLaurent (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out j =
      (cubAQ_M p).map (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) *ᵥ
        cubAP_digitLaurent (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out j ^ 2) ∧
    cubAQ_Kp p ≤ algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) ∧
    Nonempty (algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) →ₐ[RatFunc (ZMod 2)]
      Kbar) ∧
    (∀ ι : algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) →ₐ[RatFunc (ZMod 2)]
        Kbar,
      (∀ (j : ℕ)
          (v : cubAO_EState p → algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))),
        (∀ s, (v s : LaurentSeries (ZMod 2)) =
          cubAP_digitLaurent (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out j s) →
          (fun s ↦ ι (v s)) ∈ cubAP_SolSet (RatFunc (ZMod 2)) Kbar (cubAQ_M p)) ∧
      (∀ j, j < p → ∀ a : algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)),
        (a : LaurentSeries (ZMod 2)) = cubAQ_BL j →
          ι a ∈ cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAQ_M p)) ∧
      (∀ a : algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)),
        (a : LaurentSeries (ZMod 2)) ∈ cubAQ_Kp p →
          ι a ∈ cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAQ_M p))) ∧
    FiniteDimensional (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAQ_M p)) ∧
    IsGalois (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAQ_M p)) ∧
    cubAP_solDim (RatFunc (ZMod 2)) Kbar (cubAQ_M p) ≤ Fintype.card (cubAO_EState p) ∧
    Module.finrank (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAQ_M p)) ≤
      ∏ i ∈ Finset.range (cubAP_solDim (RatFunc (ZMod 2)) Kbar (cubAQ_M p)),
        (2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar (cubAQ_M p) - 2 ^ i) :=
  cubAQ_thm_galois_four p Kbar

/-- **Entry point I83**: Corollary `mod:cor-digit-tower` (tex 3361-3382).
See `cubAQ_cor_digit_tower`. -/
theorem cubAQ_main_I83 (Kbar : Type*) [Field Kbar] [Algebra (RatFunc (ZMod 2)) Kbar]
    [IsAlgClosure (RatFunc (ZMod 2)) Kbar] :
    Monotone cubAQ_Kp ∧
    (∀ p, FiniteDimensional (RatFunc (ZMod 2)) (cubAQ_Kp p) ∧
      Algebra.IsSeparable (RatFunc (ZMod 2)) (cubAQ_Kp p)) ∧
    Monotone (fun p ↦ IntermediateField.normalClosure (RatFunc (ZMod 2)) (cubAQ_Kp p) Kbar) ∧
    (∀ p, FiniteDimensional (RatFunc (ZMod 2))
        (IntermediateField.normalClosure (RatFunc (ZMod 2)) (cubAQ_Kp p) Kbar) ∧
      IsGalois (RatFunc (ZMod 2))
        (IntermediateField.normalClosure (RatFunc (ZMod 2)) (cubAQ_Kp p) Kbar) ∧
      Nonempty (cubAQ_Kp p →ₐ[RatFunc (ZMod 2)] Kbar) ∧
      ∀ f : cubAQ_Kp p →ₐ[RatFunc (ZMod 2)] Kbar,
        f.fieldRange ≤ IntermediateField.normalClosure (RatFunc (ZMod 2)) (cubAQ_Kp p) Kbar) :=
  cubAQ_cor_digit_tower Kbar

/-- **Entry point I84**: remark after Corollary `mod:cor-digit-tower` (tex 3384-3388), first
sentence. See `cubAQ_rem_independent`. -/
theorem cubAQ_main_I84 {S : Type*} [Fintype S] [DecidableEq S] {p : ℕ}
    (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p)) (s₀ : S) (h0 : ∀ s, c (δ 0 s) = c s)
    (hE : cubAP_stateFun δ c s₀ = cubAO_Emod p) (Kbar : Type*) [Field Kbar]
    [Algebra (RatFunc (ZMod 2)) Kbar] [Module (ZMod 2) Kbar] :
    cubAQ_Kp p = IntermediateField.adjoin (RatFunc (ZMod 2))
      ((fun j ↦ algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X⁻¹ *
        cubAP_digitLaurent δ c j s₀) '' Set.Iio p) ∧
    ∀ ι : algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) →ₐ[RatFunc (ZMod 2)] Kbar,
      ∀ a : algebraicClosure (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)),
        (a : LaurentSeries (ZMod 2)) ∈ cubAQ_Kp p →
          ι a ∈ cubAP_NM (RatFunc (ZMod 2)) Kbar (cubAP_mahlerMatK δ) :=
  cubAQ_rem_independent δ c s₀ h0 hE Kbar

/-- **Entry point I85**: definitions of Section `bulk:exact-reconstruction` (tex 3393-3410):
the residues `r_p(n)` (`cubAQ_r`) and the balanced residue `bal_{2^p}` (`cubAQ_bal`). See
`cubAQ_residue_defs` and `cubAQ_bal_spec`. -/
theorem cubAQ_main_I85 (p n : ℕ) :
    (cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) n =
      cubAO_Emod p n ∧
    ((cubAQ_r p n : ℕ) : ZMod (2 ^ p)) =
      cubAP_stateFun (cubAO_delta (cubAO_ESys p)) (cubAO_ESys p).out (cubAO_EInit p) n ∧
    cubAQ_r p n < 2 ^ p ∧
    (∀ k : ℤ, cubAB_E n = k → (cubAQ_r p n : ℤ) ≡ k [ZMOD 2 ^ p]) ∧
    (∀ k r : ℤ, cubAB_E n = k → 0 ≤ r → r < 2 ^ p → r ≡ k [ZMOD 2 ^ p] →
      r = cubAQ_r p n)) ∧
    ∀ r : ℤ,
      (0 ≤ r → r < 2 ^ (p - 1) → cubAQ_bal p r = r) ∧
      (2 ^ (p - 1) ≤ r → r < 2 ^ p → cubAQ_bal p r = r - 2 ^ p) ∧
      (1 ≤ p → 0 ≤ r → r < 2 ^ p →
        cubAQ_bal p r ≡ r [ZMOD 2 ^ p] ∧ -2 ^ (p - 1) ≤ cubAQ_bal p r ∧
          cubAQ_bal p r < 2 ^ (p - 1)) :=
  ⟨cubAQ_residue_defs p n, cubAQ_bal_spec p⟩

/-- **Entry point I86**: Theorem `bulk:recovery` (tex 3412-3473).
See `cubAQ_thm_recovery`. -/
theorem cubAQ_main_I86 :
    (∀ n, cubAB_h n = (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ)) ∧
    cubAB_H3 = PowerSeries.mk (fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ)) ∧
    cubAB_F3 = PowerSeries.X * PowerSeries.mk (fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    cubAB_G3 = (PowerSeries.exp ℚ).subst (PowerSeries.X * PowerSeries.mk fun n ↦
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    (∀ n, cubAB_h n = (cubAQ_bal (cubAQ_pi n) ((cubAO_ESys (cubAQ_pi n)).out
        (cubAP_run (cubAO_delta (cubAO_ESys (cubAQ_pi n))) (cubAP_bits (n + 1))
          (cubAO_EInit (cubAQ_pi n)))).val : ℚ) ∧
      cubAP_digitVal (cubAP_bits (n + 1)) = n + 1 ∧
      Nat.card (cubAO_EState (cubAQ_pi n)) ≤ cubAO_EBound (cubAQ_pi n)) ∧
    PowerSeries.coeff 0 cubAB_F3 = 0 ∧
    (∀ n, PowerSeries.coeff (n + 1) cubAB_F3 =
      (cubAQ_bal (cubAQ_pi n) (cubAQ_r (cubAQ_pi n) (n + 1)) : ℚ) / ((n : ℚ) + 1)) ∧
    (∀ m, PowerSeries.coeff m cubAB_G3 =
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℚ))⁻¹ * (cubAQ_Fpoly m ^ k).coeff m) :=
  cubAQ_thm_recovery

/-- **Entry point I87**: Proposition `mod:prop-adic-reconstruction` (tex 3475-3513).
See `cubAQ_prop_adic`. -/
theorem cubAQ_main_I87 :
    PowerSeries.map (Int.castRingHom ℚ) cubAQ_H3Z = cubAB_H3 ∧
    (∀ j n, cubAQ_beta j n = 0 ∨ cubAQ_beta j n = 1) ∧
    HasSum (fun j ↦ (2 : ℤ_[2]) ^ j • PowerSeries.map (Int.castRingHom ℤ_[2]) (cubAQ_Btilde j))
      (PowerSeries.map (Int.castRingHom ℤ_[2]) cubAQ_H3Z) ∧
    (∀ (n : ℕ) (k : ℤ), cubAB_h n = k →
      HasSum (fun j ↦ (2 : ℤ_[2]) ^ j * (cubAQ_beta j n : ℤ_[2])) (k : ℤ_[2])) ∧
    (∀ p : ℕ, PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ j ∈ Finset.range p, (2 : ℤ) ^ j • cubAQ_Btilde j) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) cubAQ_H3Z) ∧
    (∀ p n : ℕ, ∑ j ∈ Finset.range p, 2 ^ j * cubAQ_beta j n = cubAQ_r p (n + 1)) ∧
    (∀ n : ℕ, cubAB_h n = (cubAQ_bal (cubAQ_pi n)
      ((∑ j ∈ Finset.range (cubAQ_pi n), 2 ^ j * cubAQ_beta j n : ℕ) : ℤ) : ℚ)) :=
  cubAQ_prop_adic

end Ising3D
