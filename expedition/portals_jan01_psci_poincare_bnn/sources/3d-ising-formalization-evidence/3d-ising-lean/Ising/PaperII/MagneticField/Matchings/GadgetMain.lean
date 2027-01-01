import Ising.PaperII.MagneticField.Matchings.GadgetPf

/-!
# Stage ExAL (local gadget): entry point for the seven-port matching representation

Inventory entry J119 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`
("On the exact solution of the three-dimensional Ising model"), subsection
`field:app-matching` (tex l.4014-4031):

* `exAL_gadget`: the twenty-two-label seven-port gadget; unique local completion of every
  external pattern of even parity; the field stub is active exactly at the odd vertices; the
  multiplicity `d_k = (2k-1)!!`; the hafnian identity `field:haf`; the orientations; `Pf A₀ = 1`
  and integrality of `A₀⁻¹`; the full skew matrix `A_L` and `Pf A_L(0, 0) = 1`.

Supporting statements: `exAL_local_completion` (the cell lemma), `exAL_dfact_zero`,
`exAL_dfact_succ`, `exAL_dfact_odd` (the multiplicities), `exAL_fieldStub_active_iff`.

Conventions: the paper's directions `e₁, e₂, e₃` are `i : Fin 3` (`infraUnit L i`); the weights
`v, q` are elements of any commutative ring, and the paper's matrices over `ℤ[v, q]` are
`exAL_W L`, `exAL_A L` (`MvPolynomial (Fin 2) ℤ`, variable `0` is `v`, variable `1` is `q`);
`∂A` is `exAL_odd L A`; the torus is `InfraSite L = (ℤ/L)³` with edges `infraEdges L`, and the
statements about matchings of the decorated torus assume `L ≥ 3` (for `L ≤ 2` the torus is a
multigraph), as in stage AK.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

universe u

/-- `d_0 = 1`. -/
theorem exAL_dfact_zero : exAL_dfact 0 = 1 := rfl

/-- `d_{k+1} = (2k+1) d_k`, i.e. `d_k = (2k-1)!! = 1 · 3 ⋯ (2k-1)`. -/
theorem exAL_dfact_succ (k : ℕ) : exAL_dfact (k + 1) = (2 * k + 1) * exAL_dfact k := by
  unfold exAL_dfact
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show 2 * k - 1 + 2 = 2 * k + 1 by omega]

/-- Each multiplicity `d_k` is odd (tex l.4034). -/
theorem exAL_dfact_odd (k : ℕ) : Odd (exAL_dfact k) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rw [exAL_dfact_succ]
    exact Odd.mul ⟨k, rfl⟩ ih

/-- **Unique local completion** (tex l.4026). For a set `F` of stubs of a cell (the external
pattern: the stubs matched outside the cell), a set `N` of local edges covering every label
outside `F` exactly once and no label of `F` exists iff `|F|` is even (the seven external bits
sum to zero), and it is then unique: it is `exAL_localMatch F`. -/
theorem exAL_local_completion (F : Finset (Fin 22)) (hF : F ⊆ exAL_stubs) :
    ((∃ N : Finset (Sym2 (Fin 22)), N ⊆ exAL_localEdges ∧
        ∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1) ↔
      Even F.card) ∧
    ∀ N : Finset (Sym2 (Fin 22)), N ⊆ exAL_localEdges →
      (∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1) →
      N = exAL_localMatch F :=
  ⟨⟨fun ⟨N, hN, hdeg⟩ ↦ (exAL_local_unique F hF N hN hdeg).2,
    fun he ↦ ⟨exAL_localMatch F, exAL_local_exists F hF he⟩⟩,
    fun N hN hdeg ↦ (exAL_local_unique F hF N hN hdeg).1⟩

/-- **The field stub is active exactly at the odd vertices** (tex l.4026; `L ≥ 3`): a perfect
matching `M` of the decorated graph contains a field edge at the field stub `(u, 13)` iff `u`
is an odd vertex of the active set of `M`. -/
theorem exAL_fieldStub_active_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    {M : Finset (Sym2 (exAL_Vtx L))} (hM : M ∈ exAL_pm L) (u : InfraSite L) :
    (∃ w : InfraSite L, exAL_fld L u w ∈ M) ↔ u ∈ exAL_odd L (exAL_active L M) := by
  rw [← exAL_mt_fd_ne_zero_iff_exists (exAL_mt_mem_pm.mp hM).1, exAL_mt_fd_ne_zero_iff hL hM]

/-- **[J119] The seven-port matching representation** (subsection `field:app-matching`,
equation `field:haf`, tex l.4014-4031).

*The gadget* (l.4016-4024). Twenty-two labels; the fifteen edges of the five triangles
`(0,2,14), (4,15,16), (6,17,18), (8,19,20), (10,12,21)` and the eleven pairs `(0,1), …, (20,21)`
(seven port/stub pairs, four auxiliary pairs): twenty-six local edges; the stubs are
`1, 3, 5, 7, 9, 11` (physical) and `13` (field).

*Unique local completion* (l.4026). A set `F` of stubs of a cell admits a set of local edges
covering the labels outside `F` exactly once iff `|F|` is even, and this local completion is
unique.

*The decorated torus* (l.4024, 4031; every `L ≥ 1`). Its edges are the local edges inside a
cell, the physical edges `{(u, a_i), (u + e_i, b_i)}` and the field edges `{(u, 13), (w, 13)}`,
`u ≠ w`; the vertices are ordered lexicographically; the skew matrix `A_L(v, q)` is the
block-diagonal copy of `A₀` (local edges oriented by increasing label), plus `±v` on the
physical edges oriented in the positive coordinate directions, plus `±q` on the field edges
oriented by increasing lexicographic cell order.

*Matchings* (l.4026-4030; `L ≥ 3`). In a perfect matching the field stub of a cell is active
exactly when the cell is an odd vertex of the active set `A` of torus edges; the weight is
`v^{|A|} q^{|∂A|/2}`; `|∂A|` is even, the matchings with active set `A` correspond to the
pairings of the field stubs of `∂A`, and there are `d_{|∂A|/2}` of them, `d_k = (2k-1)!!`,
`d_0 = 1`; hence `Haf W_L = P̃_L = ∑_A d_{|∂A|/2} v^{|A|} q^{|∂A|/2}` over `ℤ[v, q]` and over
every commutative ring.

*Unimodularity* (l.4031). The eleven consecutive pairs are the unique perfect matching of the
local graph and do not cross; `Pf A₀ = 1`, `det A₀ = 1`, `A₀⁻¹` is integral (it is the adjugate,
and the rational inverse is its image); for every `L ≥ 1` the full matrix `A_L` is
skew-symmetric with zero diagonal and `Pf A_L` has constant term `1`. -/
theorem exAL_gadget :
    (exAL_triEdges = {s(0, 2), s(0, 14), s(2, 14), s(4, 15), s(4, 16), s(15, 16), s(6, 17),
        s(6, 18), s(17, 18), s(8, 19), s(8, 20), s(19, 20), s(10, 12), s(10, 21), s(12, 21)} ∧
      exAL_refEdges = {s(0, 1), s(2, 3), s(4, 5), s(6, 7), s(8, 9), s(10, 11), s(12, 13),
        s(14, 15), s(16, 17), s(18, 19), s(20, 21)} ∧
      Disjoint exAL_triEdges exAL_refEdges ∧ exAL_localEdges.card = 26 ∧
      exAL_stubs = {1, 3, 5, 7, 9, 11, 13}) ∧
    (∀ F : Finset (Fin 22), F ⊆ exAL_stubs →
      ((∃ N : Finset (Sym2 (Fin 22)), N ⊆ exAL_localEdges ∧
          ∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1) ↔
        Even F.card) ∧
      ∀ N : Finset (Sym2 (Fin 22)), N ⊆ exAL_localEdges →
        (∀ α : Fin 22, (N.filter (fun e ↦ α ∈ e)).card + (if α ∈ F then 1 else 0) = 1) →
        N = exAL_localMatch F) ∧
    (∀ (L : ℕ) [NeZero L] (x y : exAL_Vtx L),
      (s(x, y) ∈ exAL_edges L ↔
        (exAL_site x = exAL_site y ∧ s(exAL_label x, exAL_label y) ∈ exAL_localEdges) ∨
        (∃ i : Fin 3,
          (exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
            exAL_site y = exAL_site x + infraUnit L i) ∨
          (exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
            exAL_site x = exAL_site y + infraUnit L i)) ∨
        (exAL_label x = 13 ∧ exAL_label y = 13 ∧ exAL_site x ≠ exAL_site y)) ∧
      (x < y ↔
        (exAL_site x 0).val < (exAL_site y 0).val ∨
        ((exAL_site x 0).val = (exAL_site y 0).val ∧
          (exAL_site x 1).val < (exAL_site y 1).val) ∨
        ((exAL_site x 0).val = (exAL_site y 0).val ∧
          (exAL_site x 1).val = (exAL_site y 1).val ∧
          (exAL_site x 2).val < (exAL_site y 2).val) ∨
        ((exAL_site x 0).val = (exAL_site y 0).val ∧
          (exAL_site x 1).val = (exAL_site y 1).val ∧
          (exAL_site x 2).val = (exAL_site y 2).val ∧ exAL_label x < exAL_label y)) ∧
      ∀ (R : Type u) [CommRing R] (v q : R),
        exAL_AL R L v q x y =
          (if exAL_site x = exAL_site y then exAL_A0 R (exAL_label x) (exAL_label y) else 0) +
            ∑ i : Fin 3,
              ((if exAL_label x = exAL_out i ∧ exAL_label y = exAL_in i ∧
                  exAL_site y = exAL_site x + infraUnit L i then v else 0) -
                (if exAL_label x = exAL_in i ∧ exAL_label y = exAL_out i ∧
                  exAL_site x = exAL_site y + infraUnit L i then v else 0)) +
            ((if exAL_label x = 13 ∧ exAL_label y = 13 ∧
                exAL_ckey L (exAL_site x) < exAL_ckey L (exAL_site y) then q else 0) -
              (if exAL_label x = 13 ∧ exAL_label y = 13 ∧
                exAL_ckey L (exAL_site y) < exAL_ckey L (exAL_site x) then q else 0))) ∧
    (∀ (L : ℕ) [NeZero L], 3 ≤ L →
      (∀ M ∈ exAL_pm L,
        exAL_active L M ⊆ infraEdges L ∧
        (∀ u : InfraSite L,
          (∃ w : InfraSite L, exAL_fld L u w ∈ M) ↔ u ∈ exAL_odd L (exAL_active L M)) ∧
        ∀ (R : Type u) [CommRing R] (v q : R),
          ∏ e ∈ M, exAL_WL R L v q e.inf e.sup =
            v ^ (exAL_active L M).card * q ^ ((exAL_odd L (exAL_active L M)).card / 2)) ∧
      (∀ A : Finset (Sym2 (InfraSite L)), A ⊆ infraEdges L →
        Even (exAL_odd L A).card ∧
        Set.BijOn (exAL_fieldPart L)
          (↑((exAL_pm L).filter fun M ↦ exAL_active L M = A) :
            Set (Finset (Sym2 (exAL_Vtx L))))
          (↑(cubAI_matchingsOn (exAL_fstubs L (exAL_odd L A))) :
            Set (Finset (Sym2 (exAL_Vtx L)))) ∧
        ((exAL_pm L).filter fun M ↦ exAL_active L M = A).card =
          exAL_dfact ((exAL_odd L A).card / 2)) ∧
      cubAI_Haf (exAL_W L) = exAL_Ptilde L ∧
      ∀ (R : Type u) [CommRing R] (v q : R),
        cubAI_Haf (exAL_WL R L v q) =
          ∑ A ∈ (infraEdges L).powerset,
            ((exAL_dfact ((exAL_odd L A).card / 2) : ℕ) : R) * v ^ A.card *
              q ^ ((exAL_odd L A).card / 2)) ∧
    (exAL_dfact 0 = 1 ∧ ∀ k : ℕ, exAL_dfact (k + 1) = (2 * k + 1) * exAL_dfact k) ∧
    (exAL_refEdges ∈ evenDetMatchings (Fin 22) ∧
      (∀ M ∈ evenDetMatchings (Fin 22), M ⊆ exAL_localEdges → M = exAL_refEdges) ∧
      cubAI_cr exAL_refEdges = 0 ∧
      cubAI_Pf (exAL_A0 ℤ) = 1 ∧ (exAL_A0 ℤ).det = 1 ∧
      exAL_A0 ℤ * (exAL_A0 ℤ)⁻¹ = 1 ∧ (exAL_A0 ℤ)⁻¹ * exAL_A0 ℤ = 1 ∧
      (exAL_A0 ℤ)⁻¹ = (exAL_A0 ℤ).adjugate ∧
      (exAL_A0 ℚ)⁻¹ = ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom ℚ)) ∧
    ∀ (L : ℕ) [NeZero L],
      cubAI_IsAlt (exAL_A L) ∧ cubAI_cr (exAL_refMatching L) = 0 ∧
      cubAI_Pf (exAL_AL ℤ L 0 0) = 1 ∧
      MvPolynomial.constantCoeff (cubAI_Pf (exAL_A L)) = 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun F hF ↦ exAL_local_completion F hF, fun L _ x y ↦ ⟨?_, exAL_lt_iff_lex x y,
      fun R _ v q ↦ exAL_AL_apply R v q x y⟩, fun L _ hL ↦ ⟨fun M hM ↦ ⟨exAL_mt_active_subset M,
      fun u ↦ exAL_fieldStub_active_iff hL hM u, fun R _ v q ↦ exAL_weight_eq hL R v q hM⟩,
      fun A hA ↦ ⟨exAL_even_card_odd (by omega) hA, exAL_fieldPart_bijOn hL hA,
        exAL_card_fibre hL hA⟩, exAL_Haf_W hL, fun R _ v q ↦ exAL_Haf_WL hL R v q⟩,
    ⟨exAL_dfact_zero, exAL_dfact_succ⟩,
    ⟨exAL_refEdges_mem, exAL_refEdges_unique, exAL_cr_refEdges, exAL_Pf_A0 ℤ, exAL_det_A0 ℤ,
      exAL_A0_inv.2.1, exAL_A0_inv.2.2.1, exAL_A0_inv.2.2.2, exAL_A0_inv_map ℚ⟩,
    fun L _ ↦ ⟨exAL_AL_isAlt _ _ _, exAL_cr_refMatching L, exAL_Pf_AL_zero ℤ L,
      exAL_constantCoeff_Pf_A L⟩⟩
  rw [exAL_mt_mem_edges, exAL_mk_mem_localSet, exAL_mk_mem_physSet, exAL_mk_mem_fieldSet]

end Ising3D
