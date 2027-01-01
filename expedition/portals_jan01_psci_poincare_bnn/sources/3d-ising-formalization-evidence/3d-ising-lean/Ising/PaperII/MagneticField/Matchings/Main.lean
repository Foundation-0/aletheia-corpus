import Ising.PaperII.MagneticField.Matchings.GadgetMain
import Ising.PaperII.MagneticField.Matchings.Logder

/-!
# Stage ExAL: entry points (seven-port gadget and 2-adic correction of the multiplicity)

One entry point per inventory entry of stage ExAL of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
("On the exact solution of the three-dimensional Ising model"), tex l.796 and l.4014-4060:

* `exAL_main_J119` (= `exAL_gadget`, file `ExALGadgetMain`): the seven-port matching
  representation, subsection `field:app-matching` (l.4014-4031);
* `exAL_newton_correction` (J121, l.4053; also `exAL_main_J121`): the correction of the magnetic
  multiplicity `d_k = (2k-1)!!`, combined with the sign-mark expansion: in `R_p⟦v, q⟧`,
  `P_L = Pf A_L · ∑_{U,D} α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`;
* `exAL_logder` (J122, l.4055-4060; also `exAL_main_J122`):
  `𝓔_{p,L} = P_L / Pf A_L - 1 ∈ 2 R_p⟦v, q⟧`, equation `field:logder-correction`, the numerator
  with one distinguished edge, the expansion into independent corrections and the bound
  `2p - 1` on the number of required-edge slots;
* `exAL_main_J67` (l.796): the part of the summary J67 that belongs to this stage.

Supplement for the later stages (not a separate inventory entry): `exAL_main_logderZ`, the
series `𝒟 P_L / P_L` of `R_p⟦v, q⟧` is the reduction modulo `2^p` of an integral series which,
over `ℚ`, is the Euler derivative `𝒟 log P_L` of the formal logarithm.

Lemma `field:newton` (J120, l.4039-4051) is `exAA_main_J120` of stage ExAA.

Notation. `R_p = ZMod (2 ^ p)` and `R_p⟦v, q⟧ = MvPowerSeries (Fin 2) (ZMod (2 ^ p))`, with
`v = MvPowerSeries.X 0` and `q = MvPowerSeries.X 1`. `exAL_Pp p L` is the torus polynomial
`P_L(v, q) = ∑_A v^{|A|} q^{|∂A|/2}` (`exAL_P L` over `ℤ[v, q]`) and `exAL_Ap p L` the skew matrix
`A_L` (`exAL_A L` over `ℤ[v, q]`), both in `R_p⟦v, q⟧`. `exAL_alpha p j` is the Newton coefficient
`α_j` modulo `2^p`; `exAL_marks L` is the set `𝓜` of sign marks of the decorated torus (a mark is
the set of its required edges) and `cubAJ_reqEdges D = E(D)`. `exAL_J A F` is the constrained
Pfaffian term `J_A(F)` of a set `F` of required edges. A correction is a pair `x = (U, D)`
(`exAL_Corr L`) with required edges `exAL_req L x = U ∪ E(D)`, weight
`exAL_wt x = ⌈|U|/2⌉ + |D|`, coefficient `exAL_coef p x = α_{|U|} (-2)^{|D|}` and term
`exAL_cterm p L F₀ x = α_{|U|} (-2)^{|D|} J_A(F₀ ∪ U ∪ E(D))`; `exAL_corrAll L` are all
corrections (`U` a set of field edges, `D ⊆ 𝓜`), `exAL_corr p L` those of weight `< p` and
`exAL_corrPos p L` the nonempty ones of weight `< p`. The statements about matchings of the
decorated torus assume `L ≥ 3`, as in `exAL_gadget`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

universe u

/-- **[J119] The seven-port matching representation** (subsection `field:app-matching`,
equation `field:haf`, tex l.4014-4031): the statement `exAL_gadget` of the file
`ExALGadgetMain`, re-exported as the entry point of the inventory entry J119. -/
alias exAL_main_J119 := exAL_gadget

/-- **[J121] Finite-precision correction of the magnetic multiplicity** (tex l.4053).
Let `L ≥ 3`, `p ≥ 0`, and work in `R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)`, with `P_L = exAL_Pp p L`
and `A = A_L = exAL_Ap p L` (the images of the integral objects `exAL_P L`, `exAL_A L`).

1. *Objects.* `P_L = ∑_A v^{|A|} q^{|∂A|/2}`, and `A_L` is the image of the integral matrix.
2. *Removal of the multiplicity.* `d_k ∑_{j ≤ k} binom(k, j) α_j = 1` modulo `2^p`; `α_j ≡ 0`
   for `⌈j/2⌉ ≥ p`; a perfect matching `M` with `k` field edges has `binom(k, j)` selections of
   `j` field edges, so that `d_k ∑_{U ⊆ field edges of M} α_{|U|} = 1` modulo `2^p`.
3. *The corrected sum.* `P_L = Pf A_L · ∑_{U, D} α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`, the sum
   over all sets `U` of field edges and all sets `D` of sign marks (different pairs `(U, D)` are
   different terms; overlapping requirements are counted once, the event being the containment
   of the set `U ∪ E(D)`).
4. *Truncation.* The sum may be restricted to `⌈|U|/2⌉ + |D| ≤ p - 1` (written `< p`), since
   `α_{|U|} (-2)^{|D|} = 0` in `R_p⟦v, q⟧` otherwise; the packaged form over `exAL_corr p L`
   with the terms `exAL_cterm p L ∅ x` is the one used by the later stages.
5. *Events.* For every set `F` of edges, the signed sum over the perfect matchings of the
   decorated torus containing `F` is `Pf A_L · J_A(F)`.
6. *The constrained Pfaffian identity* (Lemma `mod:lem-cofactor`) over the two-variable formal
   ring `R⟦v, q⟧` of every commutative ring `R`: for oriented edges `(u_i, w_i)` whose endpoint
   list `I` has no repetition, `(1 / Pf A_L) ∑_{M ∋ e_1, …, e_r} (-1)^{cr M} ∏_{e ∈ M} A_e =
   (-1)^r (∏_i A_{u_i w_i}) Pf(G_I)`, `G = A_L⁻¹`.
7. *Event ratios.* `J_A(∅) = 1`, `J_A(F) = 0` if `F` is not a matching, and otherwise, for
   every orientation and order of the edges of `F`, `J_A(F) = (-1)^r (∏_i A_{u_i w_i}) Pf(G_I)`:
   a Pfaffian of order `2 |F|` of entries of `A_L⁻¹` times the oriented edge weights.
8. *The inverse.* `Pf A_L` is a unit, `A_L⁻¹` is a two-sided inverse, and it is the reduction
   modulo `2^p` of the inverse over `ℤ⟦v, q⟧`.
9. *Sizes.* A term with `⌈|U|/2⌉ + |D| ≤ p - 1` has `|U| ≤ 2(p-1)`, `|D| ≤ p - 1`, at most
   `2(p-1)` required edges and a Pfaffian of order at most `4(p-1)`. -/
theorem exAL_newton_correction (p L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (exAL_Pp p L = exAL_red p (exAL_P L) ∧
      exAL_Pp p L = ∑ A ∈ (infraEdges L).powerset,
        MvPowerSeries.X 0 ^ A.card * MvPowerSeries.X 1 ^ ((exAL_odd L A).card / 2) ∧
      exAL_Ap p L = (exAL_A L).map (exAL_red p)) ∧
    ((∀ k : ℕ, ((exAL_dfact k : ℕ) : ZMod (2 ^ p)) *
        ∑ j ∈ range (k + 1), (k.choose j : ZMod (2 ^ p)) * exAL_alpha p j = 1) ∧
      (∀ j : ℕ, p ≤ (j + 1) / 2 → exAL_alpha p j = 0) ∧
      ∀ M ∈ exAL_pm L, ((exAL_dfact (exAL_fieldPart L M).card : ℕ) : ZMod (2 ^ p)) *
        ∑ U ∈ (exAL_fieldPart L M).powerset, exAL_alpha p U.card = 1) ∧
    exAL_Pp p L = cubAI_Pf (exAL_Ap p L) *
      ∑ U ∈ (exAL_fieldSet L).powerset, ∑ D ∈ (exAL_marks L).powerset,
        MvPowerSeries.C (exAL_alpha p U.card) * (-2) ^ D.card *
          exAL_J (exAL_Ap p L) (U ∪ cubAJ_reqEdges D) ∧
    (exAL_Pp p L = cubAI_Pf (exAL_Ap p L) *
        ∑ U ∈ (exAL_fieldSet L).powerset,
          ∑ D ∈ (exAL_marks L).powerset.filter (fun D ↦ (U.card + 1) / 2 + D.card < p),
            MvPowerSeries.C (exAL_alpha p U.card) * (-2) ^ D.card *
              exAL_J (exAL_Ap p L) (U ∪ cubAJ_reqEdges D) ∧
      (∀ (U : Finset (Sym2 (exAL_Vtx L))) (D : Finset (Finset (Sym2 (exAL_Vtx L)))),
        p ≤ (U.card + 1) / 2 + D.card →
        MvPowerSeries.C (exAL_alpha p U.card) *
          (-2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^ D.card = 0) ∧
      exAL_Pp p L = cubAI_Pf (exAL_Ap p L) * ∑ x ∈ exAL_corr p L, exAL_cterm p L ∅ x ∧
      ∀ (F₀ : Finset (Sym2 (exAL_Vtx L))) (x : exAL_Corr L),
        exAL_cterm p L F₀ x = MvPowerSeries.C (exAL_alpha p x.1.card) * (-2) ^ x.2.card *
          exAL_J (exAL_Ap p L) (F₀ ∪ (x.1 ∪ cubAJ_reqEdges x.2))) ∧
    (∀ F : Finset (Sym2 (exAL_Vtx L)),
      ∑ M ∈ (exAL_pm L).filter (fun M ↦ F ⊆ M),
          (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_Ap p L e.inf e.sup =
        cubAI_Pf (exAL_Ap p L) * exAL_J (exAL_Ap p L) F) ∧
    (∀ (R : Type u) [CommRing R] (r : ℕ) (u w : Fin r → exAL_Vtx L),
      Function.Injective (cubAI_pairList r u w) →
      Ring.inverse (cubAI_Pf (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
            (MvPowerSeries.X 1))) *
          ∑ M ∈ (exAL_pm L).filter (fun M ↦ ∀ i, s(u i, w i) ∈ M),
            (-1) ^ cubAI_cr M * ∏ e ∈ M, exAL_AL (MvPowerSeries (Fin 2) R) L
              (MvPowerSeries.X 0) (MvPowerSeries.X 1) e.inf e.sup =
        (-1) ^ r * (∏ i, exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
            (MvPowerSeries.X 1) (u i) (w i)) *
          cubAI_Pf ((exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
            (MvPowerSeries.X 1))⁻¹.submatrix (cubAI_pairList r u w) (cubAI_pairList r u w))) ∧
    (exAL_J (exAL_Ap p L) ∅ = 1 ∧
      (∀ F : Finset (Sym2 (exAL_Vtx L)), ¬ cubAJ_IsMatching F → exAL_J (exAL_Ap p L) F = 0) ∧
      ∀ F : Finset (Sym2 (exAL_Vtx L)), cubAJ_IsMatching F →
        ∀ (r : ℕ) (u w : Fin r → exAL_Vtx L), Function.Injective (cubAI_pairList r u w) →
        univ.image (fun i ↦ s(u i, w i)) = F →
        exAL_J (exAL_Ap p L) F = (-1) ^ r * (∏ i, exAL_Ap p L (u i) (w i)) *
          cubAI_Pf ((exAL_Ap p L)⁻¹.submatrix (cubAI_pairList r u w) (cubAI_pairList r u w))) ∧
    (IsUnit (cubAI_Pf (exAL_Ap p L)) ∧ exAL_Ap p L * (exAL_Ap p L)⁻¹ = 1 ∧
      (exAL_Ap p L)⁻¹ * exAL_Ap p L = 1 ∧
      (exAL_Ap p L)⁻¹ = ((exAL_AL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0)
        (MvPowerSeries.X 1))⁻¹).map (MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))))) ∧
    ∀ (U : Finset (Sym2 (exAL_Vtx L))) (D : Finset (Finset (Sym2 (exAL_Vtx L)))),
      U ⊆ exAL_fieldSet L → D ⊆ exAL_marks L → (U.card + 1) / 2 + D.card < p →
      U.card ≤ 2 * (p - 1) ∧ D.card ≤ p - 1 ∧ (U ∪ cubAJ_reqEdges D).card ≤ 2 * (p - 1) ∧
        2 * (U ∪ cubAJ_reqEdges D).card ≤ 4 * (p - 1) := by
  refine ⟨⟨exAL_Pp_eq_red p L, exAL_Pp_eq p L, exAL_Ap_eq_map p L⟩,
    ⟨fun k ↦ exAL_nm_newton_zmod p k, fun j h ↦ exAL_alpha_eq_zero h, fun M _ ↦ ?_⟩, ?_,
    ⟨?_, fun U D h ↦ exAL_coef_eq_zero (U, D) h, ?_, fun F₀ x ↦ rfl⟩,
    fun F ↦ exAL_nc_constrained _ _ _ (exAL_Ap_isUnit p L) F,
    fun R _ r u w hI ↦ exAL_nc_constrained_pfaffian _ _ _ (exAL_AL_isUnit R L).1 r u w hI,
    ⟨exAL_J_empty _, fun F hF ↦ exAL_J_of_not_isMatching _ hF, fun F hF r u w hI hE ↦
      exAL_J_eq_of_enum _ (exAL_Ap_isAlt p L) (exAL_Ap_isUnit p L) hF r u w hI hE⟩,
    ⟨exAL_Ap_isUnit p L, exAL_Ap_mul_inv p L, exAL_Ap_inv_mul p L,
      exAL_AL_inv_map (Int.castRingHom (ZMod (2 ^ p))) L⟩,
    fun U D hU hD h ↦ exAL_nm_bounds (x := (U, D)) (mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_powerset.mpr hU, mem_powerset.mpr hD⟩, h⟩)⟩
  · rw [exAL_nc_sum_selections]
    exact exAL_nm_newton_zmod p _
  · rw [exAL_nm_corrected hL p, exAL_sum_corrAll]
    refine congrArg _ (sum_congr rfl fun U _ ↦ sum_congr rfl fun D _ ↦ ?_)
    rw [exAL_cterm_empty]
    rfl
  · rw [exAL_nm_corrected hL p, exAL_nm_sum_corr, exAL_sum_corr]
    refine congrArg _ (sum_congr rfl fun U _ ↦ sum_congr rfl fun D _ ↦ ?_)
    rw [exAL_cterm_empty]
    rfl
  · rw [exAL_nm_corrected hL p, exAL_nm_sum_corr]

/-- **[J121]** Entry point of the inventory entry J121 (tex l.4053): the statement
`exAL_newton_correction`, the finite-precision correction of the magnetic multiplicity. -/
alias exAL_main_J121 := exAL_newton_correction

/-- **[J122] The logarithmic derivative modulo `2^p`** (equation `field:logder-correction`,
tex l.4055-4060). Let `L ≥ 3`, `p ≥ 0`, and work in `R_p⟦v, q⟧`, `R_p = ZMod (2 ^ p)`, with
`P_L = exAL_Pp p L`, `A_L = exAL_Ap p L`; `𝒟 = exAL_euler i` is the Euler derivative `v ∂_v`
(`i = 0`) or `q ∂_q` (`i = 1`).

1. *Units.* `P_L` and `Pf A_L` are units, and `𝒟 f = x_i ∂_{x_i} f`.
2. *`𝓔_{p,L}`.* `𝓔_{p,L} = P_L / Pf A_L - 1` is the sum of the terms
   `α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))` of the corrections `(U, D) ≠ (∅, ∅)` with
   `⌈|U|/2⌉ + |D| ≤ p - 1`; the empty correction contributes `1` and every other correction has
   an even coefficient; hence `𝓔_{p,L} ∈ 2 R_p⟦v, q⟧`.
3. *Equation `field:logder-correction`.*
   `𝒟 P_L / P_L = (𝒟 P_L / Pf A_L) ∑_{ℓ=0}^{p-1} (-𝓔_{p,L})^ℓ`.
4. *The numerator.* `𝒟 P_L = Pf A_L · ∑_{e₀} ∑_{(U,D)} α_{|U|} (-2)^{|D|}
   J_A({e₀} ∪ U ∪ E(D))`: the same corrected sum with one distinguished edge `e₀` added to the
   requirements, a physical edge for `v ∂_v` and a field edge for `q ∂_q`.
5. *Independent factors.* The right-hand side of the equation is the sum over `ℓ < p`, a
   distinguished edge `e₀`, a correction `x₀` and nonempty corrections `xs 0, …, xs (ℓ-1)` (all
   of weight `< p`) of the products `exAL_logderTerm p L ℓ e₀ x₀ xs =
   (-1)^ℓ · (term of x₀ with e₀) · ∏_j (term of xs j)`, restricted to total weight
   `∑ (⌈|U|/2⌉ + |D|) < p`: the terms of total weight `≥ p` vanish.
6. *Slots.* In a term of total weight `< p` the numbers of distinct required edges of the
   factors add up to at most `2p - 1`, including the distinguished edge. -/
theorem exAL_logder (p L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (IsUnit (exAL_Pp p L) ∧ IsUnit (cubAI_Pf (exAL_Ap p L)) ∧
      ∀ (i : Fin 2) (f : MvPowerSeries (Fin 2) (ZMod (2 ^ p))),
        exAL_euler i f = MvPowerSeries.X i * MvPowerSeries.pderiv i f) ∧
    (exAL_E p L = exAL_Pp p L * Ring.inverse (cubAI_Pf (exAL_Ap p L)) - 1 ∧
      exAL_E p L = ∑ x ∈ exAL_corrPos p L, exAL_cterm p L ∅ x ∧
      (∀ x : exAL_Corr L, x ∈ exAL_corrPos p L ↔ x ∈ exAL_corr p L ∧ x ≠ (∅, ∅)) ∧
      exAL_cterm p L ∅ ((∅, ∅) : exAL_Corr L) = 1 ∧
      (∀ x : exAL_Corr L, x ≠ (∅, ∅) →
        ∃ c : MvPowerSeries (Fin 2) (ZMod (2 ^ p)), exAL_coef p x = 2 * c) ∧
      ∃ c : MvPowerSeries (Fin 2) (ZMod (2 ^ p)), exAL_E p L = 2 * c) ∧
    (∀ i : Fin 2, exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      exAL_euler i (exAL_Pp p L) * Ring.inverse (cubAI_Pf (exAL_Ap p L)) *
        ∑ ℓ ∈ range p, (-exAL_E p L) ^ ℓ) ∧
    ((∀ i : Fin 2, exAL_euler i (exAL_Pp p L) = cubAI_Pf (exAL_Ap p L) *
        ∑ e₀ ∈ exAL_dslot L i, ∑ x ∈ exAL_corr p L, exAL_cterm p L {e₀} x) ∧
      exAL_dslot L 0 = exAL_physSet L ∧ exAL_dslot L 1 = exAL_fieldSet L) ∧
    ((∀ i : Fin 2, exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
        ∑ ℓ ∈ range p, ∑ e₀ ∈ exAL_dslot L i, ∑ x₀ ∈ exAL_corr p L,
          ∑ xs ∈ (Fintype.piFinset (fun _ : Fin ℓ ↦ exAL_corrPos p L)).filter
              (fun xs ↦ exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p),
            exAL_logderTerm p L ℓ e₀ x₀ xs) ∧
      (∀ (ℓ : ℕ) (e₀ : Sym2 (exAL_Vtx L)) (x₀ : exAL_Corr L) (xs : Fin ℓ → exAL_Corr L),
        exAL_logderTerm p L ℓ e₀ x₀ xs =
          (-1) ^ ℓ * exAL_cterm p L {e₀} x₀ * ∏ j, exAL_cterm p L ∅ (xs j)) ∧
      ∀ (ℓ : ℕ) (e₀ : Sym2 (exAL_Vtx L)) (x₀ : exAL_Corr L) (xs : Fin ℓ → exAL_Corr L),
        p ≤ exAL_wt x₀ + ∑ j, exAL_wt (xs j) → exAL_logderTerm p L ℓ e₀ x₀ xs = 0) ∧
    ∀ (ℓ : ℕ) (e₀ : Sym2 (exAL_Vtx L)) (x₀ : exAL_Corr L) (xs : Fin ℓ → exAL_Corr L),
      x₀ ∈ exAL_corrAll L → (∀ j, xs j ∈ exAL_corrAll L) →
      exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p →
      ({e₀} ∪ exAL_req L x₀).card + ∑ j, (exAL_req L (xs j)).card ≤ 2 * p - 1 := by
  refine ⟨⟨exAL_Pp_isUnit p L, exAL_Ap_isUnit p L, fun i f ↦ rfl⟩,
    ⟨rfl, exAL_ld_E_eq hL p, fun x ↦ exAL_ld_mem_corrPos, exAL_cterm_empty_empty p L,
      fun x hx ↦ ?_, exAL_ld_E_two hL p⟩,
    fun i ↦ exAL_ld_logder hL p i,
    ⟨fun i ↦ ?_, exAL_dslot_zero L, exAL_dslot_one L⟩,
    ⟨fun i ↦ exAL_ld_truncate hL p i, fun ℓ e₀ x₀ xs ↦ rfl,
      fun ℓ e₀ x₀ xs h ↦ exAL_ld_term_vanish e₀ x₀ xs h⟩,
    fun ℓ e₀ x₀ xs hx₀ hxs h ↦ exAL_ld_slots e₀ hx₀ hxs h⟩
  · have h1 : 1 ≤ exAL_wt x := by
      have := (exAL_wt_eq_zero_iff x).not.mpr hx
      omega
    exact dvd_trans (dvd_pow_self 2 (by omega)) (exAL_coef_dvd p x)
  · rw [exAL_nm_numerator hL p i]
    exact congrArg _ (sum_congr rfl fun e₀ _ ↦ exAL_nm_sum_corr p L {e₀})

/-- **[J122]** Entry point of the inventory entry J122 (equation `field:logder-correction`,
tex l.4055-4060): the statement `exAL_logder`, the logarithmic derivative modulo `2^p`. -/
alias exAL_main_J122 := exAL_logder

/-- **[J67, the part of stage ExAL]** (summary after Theorem `field:local-auto`, tex l.796).
"A seventh port permits odd incidence in the physical bond set. Pairing the active field ports
introduces a double-factorial multiplicity, which can be removed modulo `2^p` by a finite
marked-edge expansion. […] Appendix `app:field-arithmetic` gives the construction, including a
linear bound in `p` on the number of selected correction edges." For `L ≥ 3` and every `p`:

* the hafnian of the decorated torus with the seven-port gadget is
  `P̃_L = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}`, with the multiplicity `d_k = (2k-1)!!`;
* in `R_p⟦v, q⟧` the polynomial `P_L = ∑_A v^{|A|} q^{|∂A|/2}` without multiplicity is `Pf A_L`
  times the finite sum over the corrections `(U, D)` with `⌈|U|/2⌉ + |D| ≤ p - 1` of
  `α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`;
* each of these corrections selects at most `2(p-1)` field edges and `p - 1` marks and requires
  at most `2(p-1)` edges, and a term of the logarithmic derivative `𝒟 P_L / P_L` requires at
  most `2p - 1` edges in all, including the distinguished edge.

The local rational reduction of the nonlocal part of `A_L` (the remaining clause of J67) belongs
to stage ExAM. -/
theorem exAL_main_J67 (p L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    cubAI_Haf (exAL_W L) = exAL_Ptilde L ∧
    exAL_Pp p L = cubAI_Pf (exAL_Ap p L) * ∑ x ∈ exAL_corr p L, exAL_cterm p L ∅ x ∧
    (∀ x ∈ exAL_corr p L, x.1.card ≤ 2 * (p - 1) ∧ x.2.card ≤ p - 1 ∧
      (exAL_req L x).card ≤ 2 * (p - 1)) ∧
    (∀ i : Fin 2, exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      ∑ ℓ ∈ range p, ∑ e₀ ∈ exAL_dslot L i, ∑ x₀ ∈ exAL_corr p L,
        ∑ xs ∈ (Fintype.piFinset (fun _ : Fin ℓ ↦ exAL_corrPos p L)).filter
            (fun xs ↦ exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p),
          exAL_logderTerm p L ℓ e₀ x₀ xs) ∧
    ∀ (ℓ : ℕ) (e₀ : Sym2 (exAL_Vtx L)) (x₀ : exAL_Corr L) (xs : Fin ℓ → exAL_Corr L),
      x₀ ∈ exAL_corrAll L → (∀ j, xs j ∈ exAL_corrAll L) →
      exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p →
      ({e₀} ∪ exAL_req L x₀).card + ∑ j, (exAL_req L (xs j)).card ≤ 2 * p - 1 := by
  refine ⟨exAL_Haf_W hL, ?_, fun x hx ↦ ?_, fun i ↦ exAL_ld_truncate hL p i,
    fun ℓ e₀ x₀ xs hx₀ hxs h ↦ exAL_ld_slots e₀ hx₀ hxs h⟩
  · rw [exAL_nm_corrected hL p, exAL_nm_sum_corr]
  · obtain ⟨h1, h2, h3, -⟩ := exAL_nm_bounds hx
    exact ⟨h1, h2, h3⟩

/-- **Supplement: the integral logarithmic derivative** (used with equation
`field:logder-correction`, tex l.4056-4059, and equation `field:local-phi`, tex l.776-778). For
`𝒟 = v ∂_v` (`i = 0`) or `𝒟 = q ∂_q` (`i = 1`) and every `L ≥ 1`, the integral series
`exAL_logderZ L i = 𝒟 P_L / P_L ∈ ℤ⟦v, q⟧` is, over `ℚ`, the Euler derivative `𝒟 log P_L` of
the formal logarithm `(PowerSeries.log ℚ).subst (P_L - 1)`; its reduction modulo `2^p` is the
series `𝒟 P_L / P_L` of `R_p⟦v, q⟧` in `exAL_logder`; and the coefficient of `v^m q^k` in an
Euler derivative is `m`, resp. `k`, times the coefficient of the series. -/
theorem exAL_main_logderZ (L : ℕ) [NeZero L] (i : Fin 2) :
    exAL_euler i ((PowerSeries.log ℚ).subst
        (((MvPolynomial.map (Int.castRingHom ℚ) (exAL_P L) : MvPolynomial (Fin 2) ℚ) :
          MvPowerSeries (Fin 2) ℚ) - 1)) =
      MvPowerSeries.map (Int.castRingHom ℚ) (exAL_logderZ L i) ∧
    (∀ p : ℕ, MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (exAL_logderZ L i) =
      exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L)) ∧
    ∀ (R : Type u) [CommRing R] (f : MvPowerSeries (Fin 2) R) (e : Fin 2 →₀ ℕ),
      MvPowerSeries.coeff e (exAL_euler i f) = (e i : R) * MvPowerSeries.coeff e f :=
  ⟨exAL_logderZ_log L i, fun p ↦ exAL_logderZ_mod p L i, fun _ _ f e ↦ exAL_coeff_euler i f e⟩

end Ising3D
