import Ising.PaperII.Automata.Frobenius.State
import Ising.PaperII.Automata.Frobenius.Frobenius
import Ising.PaperII.Automata.Frobenius.Galois
import Ising.PaperII.Automata.Frobenius.DigitLaurent

/-!
# Stage AP: entry points (finite state equations, Frobenius systems, Galois bounds)

Leaf of stage AP of the formalisation of `manuscript/cubic_ising_ams.tex`, Sections 15-16
(tex 2997-3359, generic parts; no Ising content). One entry point per inventory entry:

* I77 (tex 3000-3015), eq. `mod:eq-output-zero`: `cubAP_main_I77`
  (`cubAP_setup_output_zero`);
* I78 (tex 3017-3068), Prop. `mod:prop-state-uniqueness`: `cubAP_main_I78`
  (`cubAP_prop_state_uniqueness`);
* I79 (tex 3070-3096), eqs. `mod:eq-matrix-mahler`, `mod:eq-finite-product`:
  `cubAP_main_I79` (`cubAP_matrix_mahler`);
* I80 (tex 3106-3138), eqs. `mod:eq-digit-map` to `mod:eq-digit-system`: `cubAP_main_I80`
  (`cubAP_digit_system`);
* I81 (tex 3148-3225), Lemma `mod:lem-frobenius-algebraic`: `cubAP_main_I81`
  (`cubAP_lem_frobenius_algebraic`);
* I82, clauses (1)-(3) (tex 3227-3359), Theorem `mod:galois`: `cubAP_main_I82`
  (`cubAP_thm_galois`).

Clause (4) of Theorem `mod:galois` belongs to stage AQ; the generic glue it needs is
`cubAP_digitLaurent_frobenius`, `cubAP_digitLaurent_algebraic` (`CubAPDigitLaurent.lean`) and
`cubAP_embed_mem_SolSet`, `cubAP_embed_mem_NM` (`CubAPGalois.lean`).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries
open scoped Matrix

/-- **Entry point I77**: Setup of Section 15, equation `mod:eq-output-zero` (tex 3000-3015).
See `cubAP_setup_output_zero` for the statement and its formulation notes. -/
theorem cubAP_main_I77 {S R : Type*} (δ : Fin 2 → S → S) (c : S → R) (s₀ : S)
    (f : ℕ → R) (rep : S → ℕ → R) (hstart : rep s₀ = f)
    (hδ : ∀ s b, rep (δ b s) = cubAP_section b (rep s)) (hc : ∀ s, c s = rep s 0) :
    (∀ l : List (Fin 2), rep (cubAP_run δ l s₀) ∈ cubAP_kernel f) ∧
    (∀ s, c (δ 0 s) = c s) ∧
    (f ∈ cubAP_kernel f ∧ ∀ g ∈ cubAP_kernel f, ∀ b, cubAP_section b g ∈ cubAP_kernel f) :=
  cubAP_setup_output_zero δ c s₀ f rep hstart hδ hc

/-- **Entry point I78**: Proposition `mod:prop-state-uniqueness` (tex 3017-3068).
See `cubAP_prop_state_uniqueness` for the statement and its formulation notes. -/
theorem cubAP_main_I78 {S R : Type*} [CommRing R] (δ : Fin 2 → S → S)
    (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s) :
    (∃! e : S → ℕ → R, (∀ s, e s 0 = c s) ∧
        ∀ s n (b : Fin 2), e s (2 * n + b) = e (δ b s) n) ∧
    ((∀ s, cubAP_stateFun δ c s 0 = c s) ∧
      (∀ s n (b : Fin 2), cubAP_stateFun δ c s (2 * n + b) = cubAP_stateFun δ c (δ b s) n) ∧
      (∀ (l : List (Fin 2)) s, cubAP_stateFun δ c s (cubAP_digitVal l) = c (cubAP_run δ l s)) ∧
      (∀ n ℓ : ℕ, n < 2 ^ ℓ → ∃ l : List (Fin 2), l.length = ℓ ∧ cubAP_digitVal l = n)) ∧
    (∀ (s₀ : S) (f : ℕ → R),
      ((∀ n, c (cubAP_run δ (cubAP_bits n) s₀) = f n) → cubAP_stateFun δ c s₀ = f) ∧
      (∀ rep : S → ℕ → R, rep s₀ = f → (∀ s b, rep (δ b s) = cubAP_section b (rep s)) →
        (∀ s, c s = rep s 0) → cubAP_stateFun δ c s₀ = f)) ∧
    ((∀ s, cubAP_stateSeries δ c s =
        expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 0 s)) +
          X * expand 2 two_ne_zero (cubAP_stateSeries δ c (δ 1 s))) ∧
      ∀ G : S → PowerSeries R, (∀ s, constantCoeff (G s) = c s) →
        (∀ s, G s = expand 2 two_ne_zero (G (δ 0 s)) + X * expand 2 two_ne_zero (G (δ 1 s))) →
        G = cubAP_stateSeries δ c) :=
  cubAP_prop_state_uniqueness δ c h0

/-- **Entry point I79**: Equations `mod:eq-matrix-mahler`, `mod:eq-finite-product` (tex 3070-3096).
See `cubAP_matrix_mahler` for the statement and its formulation notes. -/
theorem cubAP_main_I79 {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    (δ : Fin 2 → S → S) (c : S → R) (h0 : ∀ s, c (δ 0 s) = c s) :
    cubAP_stateSeries δ c =
      cubAP_mahlerFactor δ 1 *ᵥ (fun s ↦ expand 2 two_ne_zero (cubAP_stateSeries δ c s)) ∧
    ∀ a n : ℕ, n < 2 ^ a → ∀ s,
      coeff n (cubAP_stateSeries δ c s) =
        coeff n ((cubAP_finiteProd δ a *ᵥ fun t ↦ PowerSeries.C (c t)) s) :=
  cubAP_matrix_mahler δ c h0

/-- **Entry point I80**: Digit map, digit series and equation `mod:eq-digit-system` (tex 3106-3138).
See `cubAP_digit_system` for the statement and its formulation notes. -/
theorem cubAP_main_I80 {S : Type*} [Fintype S] [DecidableEq S] {p : ℕ}
    (δ : Fin 2 → S → S) (c : S → ZMod (2 ^ p)) (h0 : ∀ s, c (δ 0 s) = c s) (j : ℕ) :
    (∀ s n, cubAP_digit p j (cubAP_stateFun δ c s n) =
      cubAP_stateFun δ (fun t ↦ cubAP_digit p j (c t)) s n) ∧
    (∀ f : PowerSeries (ZMod 2), expand 2 two_ne_zero f = f ^ 2) ∧
    cubAP_digitSeries δ c j = cubAP_mahlerFactor δ 1 *ᵥ (cubAP_digitSeries δ c j) ^ 2 ∧
    (∀ s, constantCoeff (cubAP_digitSeries δ c j s) = cubAP_digit p j (c s)) ∧
    ∀ G : S → PowerSeries (ZMod 2), (∀ s, constantCoeff (G s) = cubAP_digit p j (c s)) →
      G = cubAP_mahlerFactor δ 1 *ᵥ G ^ 2 → G = cubAP_digitSeries δ c j :=
  cubAP_digit_system δ c h0 j

/-- **Entry point I81**: Lemma `mod:lem-frobenius-algebraic` (tex 3148-3225).
See `cubAP_lem_frobenius_algebraic` for the statement and its formulation notes. -/
theorem cubAP_main_I81 (d : ℕ) (M : Matrix (Fin d) (Fin d) (RatFunc (ZMod 2)))
    (f : Fin d → LaurentSeries (ZMod 2))
    (hf : f = M.map (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))) *ᵥ f ^ 2) :
    (∀ i, IsAlgebraic (RatFunc (ZMod 2)) (f i)) ∧
    FiniteDimensional (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range f)) ∧
    Algebra.IsSeparable (RatFunc (ZMod 2))
      (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range f)) :=
  cubAP_lem_frobenius_algebraic d M f hf

/-- **Entry point I82**: Theorem `mod:galois`, clauses (1)-(3) (tex 3227-3359).
See `cubAP_thm_galois` for the statement and its formulation notes. -/
theorem cubAP_main_I82 (d : ℕ) (M : Matrix (Fin d) (Fin d) (RatFunc (ZMod 2)))
    (Kbar : Type*) [Field Kbar] [Algebra (RatFunc (ZMod 2)) Kbar]
    [IsAlgClosure (RatFunc (ZMod 2)) Kbar] [Module (ZMod 2) Kbar] :
    (Finite (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M) ∧
      Nat.card (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M) =
        2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ∧
      cubAP_solDim (RatFunc (ZMod 2)) Kbar M ≤ d) ∧
    (∀ x ∈ cubAP_SolSet (RatFunc (ZMod 2)) Kbar M,
      Algebra.IsSeparable (RatFunc (ZMod 2))
        (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ∧
      FiniteDimensional (RatFunc (ZMod 2))
        (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ∧
      Module.finrank (RatFunc (ZMod 2))
          (IntermediateField.adjoin (RatFunc (ZMod 2)) (Set.range x)) ≤
        2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ∧
      2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M ≤ 2 ^ d) ∧
    (FiniteDimensional (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ∧
      IsGalois (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ∧
      Function.Injective (cubAP_galRep (RatFunc (ZMod 2)) Kbar M) ∧
      (∀ b : Module.Basis (Fin (cubAP_solDim (RatFunc (ZMod 2)) Kbar M)) (ZMod 2)
          (cubAP_SolSet (RatFunc (ZMod 2)) Kbar M),
        Function.Injective (cubAP_galMatrix (RatFunc (ZMod 2)) Kbar M b)) ∧
      Module.finrank (RatFunc (ZMod 2)) (cubAP_NM (RatFunc (ZMod 2)) Kbar M) ≤
        ∏ i ∈ Finset.range (cubAP_solDim (RatFunc (ZMod 2)) Kbar M),
          (2 ^ cubAP_solDim (RatFunc (ZMod 2)) Kbar M - 2 ^ i) ∧
      (cubAP_solDim (RatFunc (ZMod 2)) Kbar M = 0 →
        cubAP_NM (RatFunc (ZMod 2)) Kbar M = ⊥)) :=
  cubAP_thm_galois d M Kbar

end Ising3D
