import Ising.PaperII.Arithmetic.TraceFormula.Cubic

/-!
# Stage P2S, part 5: Theorem `thm:kummer` as one statement

Paper II, `sections/03-galois-construction.tex`, lines 224-246; problem 5 of the audit of the main
text. Stage A proves the clauses separately; here they are assembled, with the product
(eq:incidence-product) written out:

* `p2S_kummer_torus`: the torus `(ℤ/L)³` with `V = L³` sites (`d_v = 6`), `Q_G = Q_V = exAH_Q L`;
* `p2S_kummer_site`: a finite `V ⊂ ℤ³` with plus boundary conditions (`d_v` = the number of
  neighbours of `v` in `V`), `Q_G = exAH_QV V`;
* `p2S_kummer_graph`: any finite simple graph with degrees at most six, which contains both cases
  (the torus for `L ≥ 3`).

Dictionary: `k₀ = ℚ(ζ)(t, y) = p2A_k0` with `ζ = p2A_zeta7`, `t = p2A_t0`, `y = p2A_y0`;
`L_G = k₀(z_v) = p2A_L k₀ Λ`, `z_v = p2A_z k₀ v`; `E_G^* = k₀(u_v) = p2A_Estar k₀ Λ 7`,
`u_v = z_v⁷`; `δ_v = p2A_delta k₀ v`; the system (eq:vertex-system) `δ_v Y = P_v Y` has the matrices
`P_v = p2A_P`. The operator `∏_v ∏_{j=1}^{d_v} (1 - δ_v²/j²)` is `p2A_projector k₀ d`. The value of
the integer polynomial `Q_G ∈ ℤ[y][t]` at the elements `t`, `y` of `k₀` is `p2A_ev t y Q_G`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The first clause of Theorem `thm:kummer` for an arbitrary finite set `Λ` of vertices (the edges
play no role in it): `L_G/E_G^*` is a Picard-Vessiot extension for (eq:vertex-system), every
`E_G^*`-automorphism of `L_G` is differential, and the group is `(C_7)^V`. -/
theorem p2S_kummer_group (Λ : Type*) [Fintype Λ] [DecidableEq Λ] :
    p2PV_IsPicardVessiot (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v)
        (fun v : Λ ↦ p2A_P Λ (p2A_Estar p2A_k0 Λ 7) v) ∧
      p2PV_dGal (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v) = ⊤ ∧
      ∃ e : Multiplicative (Λ → ZMod 7) ≃*
          p2PV_dGal (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v),
        ∀ (j : Λ → ZMod 7) (v : Λ),
          (e (Multiplicative.ofAdd j) : p2A_L p2A_k0 Λ ≃ₐ[p2A_Estar p2A_k0 Λ 7] p2A_L p2A_k0 Λ)
              (p2A_z p2A_k0 v) =
            algebraMap p2A_k0 (p2A_L p2A_k0 Λ) (p2A_zeta7 ^ (j v).val) * p2A_z p2A_k0 v := by
  refine ⟨p2A_k0_picardVessiot Λ, p2A_dGal_eq_top p2A_zeta7_primitive,
    p2A_dGalEquiv p2A_zeta7_primitive, fun j v ↦ ?_⟩
  rw [p2A_dGalEquiv_apply]
  exact p2A_sigma_z p2A_zeta7_primitive j v

/-- The normalized trace of stage A is `7^{-V} Tr_{L_G/E_G^*}`. -/
theorem p2S_Tq_eq {Λ : Type*} [Fintype Λ] (Φ : p2A_L p2A_k0 Λ) :
    p2A_Tq p2A_k0 Λ 7 Φ = ((7 : p2A_Estar p2A_k0 Λ 7) ^ Fintype.card Λ)⁻¹ *
      Algebra.trace (p2A_Estar p2A_k0 Λ 7) (p2A_L p2A_k0 Λ) Φ := by
  rw [p2A_Tq, inv_pow, Nat.cast_ofNat]

/-- **Theorem `thm:kummer` for the torus** (`03`, lines 224-246), clause by clause. For the torus
`Λ = (ℤ/L)³`, `V = L³`:
1. `L_G/E_G^*` is a Picard-Vessiot extension for (eq:vertex-system), its differential Galois group
   is the whole Galois group `Gal(L_G/E_G^*)`, and it is isomorphic to `(C_7)^V`, the exponent
   vector `j` acting by `z_v ↦ ζ^{j_v} z_v`;
2. `[L_G : E_G^*] = 7^V`;
3. for the product `Φ_G` of (eq:incidence-product), `Q_G(t, y) = 7^{-V} Tr_{L_G/E_G^*} Φ_G`,
   (eq:trace);
4. `Q_G(t, y) = [∏_v ∏_{j=1}^{6} (1 - δ_v²/j²)] Φ_G`, (eq:vertex-projector). -/
theorem p2S_kummer_torus (L : ℕ) [NeZero L] :
    (p2PV_IsPicardVessiot (p2A_Estar p2A_k0 (InfraSite L) 7)
        (fun v : InfraSite L ↦ p2A_delta p2A_k0 v)
        (fun v : InfraSite L ↦ p2A_P (InfraSite L) (p2A_Estar p2A_k0 (InfraSite L) 7) v) ∧
      p2PV_dGal (p2A_Estar p2A_k0 (InfraSite L) 7) (fun v : InfraSite L ↦ p2A_delta p2A_k0 v) = ⊤ ∧
      ∃ e : Multiplicative (InfraSite L → ZMod 7) ≃*
          p2PV_dGal (p2A_Estar p2A_k0 (InfraSite L) 7) (fun v : InfraSite L ↦ p2A_delta p2A_k0 v),
        ∀ (j : InfraSite L → ZMod 7) (v : InfraSite L),
          (e (Multiplicative.ofAdd j) :
              p2A_L p2A_k0 (InfraSite L) ≃ₐ[p2A_Estar p2A_k0 (InfraSite L) 7]
                p2A_L p2A_k0 (InfraSite L)) (p2A_z p2A_k0 v) =
            algebraMap p2A_k0 (p2A_L p2A_k0 (InfraSite L)) (p2A_zeta7 ^ (j v).val) *
              p2A_z p2A_k0 v) ∧
    Module.finrank (p2A_Estar p2A_k0 (InfraSite L) 7) (p2A_L p2A_k0 (InfraSite L)) = 7 ^ (L ^ 3) ∧
    ∀ Φ : p2A_L p2A_k0 (InfraSite L),
      Φ = (∏ v : InfraSite L, (1 + algebraMap p2A_k0 (p2A_L p2A_k0 (InfraSite L))
            (p2A_t0 * p2A_y0 ^ 3) * (p2A_z p2A_k0 v ^ 6)⁻¹)) *
          ∏ b : InfraSite L × Fin 3, (1 + p2A_z p2A_k0 b.1 +
            p2A_z p2A_k0 (b.1 + infraUnit L b.2) +
            algebraMap p2A_k0 (p2A_L p2A_k0 (InfraSite L)) p2A_y0⁻¹ * p2A_z p2A_k0 b.1 *
              p2A_z p2A_k0 (b.1 + infraUnit L b.2)) →
      algebraMap p2A_k0 (p2A_Estar p2A_k0 (InfraSite L) 7) (p2A_ev p2A_t0 p2A_y0 (exAH_Q L)) =
          ((7 : p2A_Estar p2A_k0 (InfraSite L) 7) ^ (L ^ 3))⁻¹ *
            Algebra.trace (p2A_Estar p2A_k0 (InfraSite L) 7) (p2A_L p2A_k0 (InfraSite L)) Φ ∧
        algebraMap p2A_k0 (p2A_L p2A_k0 (InfraSite L)) (p2A_ev p2A_t0 p2A_y0 (exAH_Q L)) =
          p2A_projector p2A_k0 (fun _ : InfraSite L ↦ 6) Φ := by
  have hcard : Fintype.card (InfraSite L) = L ^ 3 := exAH_pt_card_site L
  refine ⟨p2S_kummer_group (InfraSite L), ?_, ?_⟩
  · rw [p2A_k0_finrank, hcard]
  · rintro Φ rfl
    refine ⟨?_, (p2A_k0_projector_torus L).symm⟩
    rw [← p2A_k0_trace_torus, p2S_Tq_eq, hcard]
    rfl

/-- **Theorem `thm:kummer` for a finite `V ⊂ ℤ³` with plus boundary conditions** (`03`, lines
163-170 and 224-246), clause by clause as in `p2S_kummer_torus`. The sites are the elements of `V`,
the edges the nearest-neighbour pairs inside `V` (`bonds V`, with ends `p2A_siteSrc V b`,
`p2A_siteDst V b`), and `d_v = bondDegree (bonds V) v` counts the neighbours of `v` in `V`. -/
theorem p2S_kummer_site (V : Finset Site) :
    (p2PV_IsPicardVessiot (p2A_Estar p2A_k0 {x // x ∈ V} 7)
        (fun v : {x // x ∈ V} ↦ p2A_delta p2A_k0 v)
        (fun v : {x // x ∈ V} ↦ p2A_P {x // x ∈ V} (p2A_Estar p2A_k0 {x // x ∈ V} 7) v) ∧
      p2PV_dGal (p2A_Estar p2A_k0 {x // x ∈ V} 7)
        (fun v : {x // x ∈ V} ↦ p2A_delta p2A_k0 v) = ⊤ ∧
      ∃ e : Multiplicative ({x // x ∈ V} → ZMod 7) ≃*
          p2PV_dGal (p2A_Estar p2A_k0 {x // x ∈ V} 7)
            (fun v : {x // x ∈ V} ↦ p2A_delta p2A_k0 v),
        ∀ (j : {x // x ∈ V} → ZMod 7) (v : {x // x ∈ V}),
          (e (Multiplicative.ofAdd j) :
              p2A_L p2A_k0 {x // x ∈ V} ≃ₐ[p2A_Estar p2A_k0 {x // x ∈ V} 7]
                p2A_L p2A_k0 {x // x ∈ V}) (p2A_z p2A_k0 v) =
            algebraMap p2A_k0 (p2A_L p2A_k0 {x // x ∈ V}) (p2A_zeta7 ^ (j v).val) *
              p2A_z p2A_k0 v) ∧
    Module.finrank (p2A_Estar p2A_k0 {x // x ∈ V} 7) (p2A_L p2A_k0 {x // x ∈ V}) = 7 ^ V.card ∧
    ∀ Φ : p2A_L p2A_k0 {x // x ∈ V},
      Φ = (∏ v : {x // x ∈ V}, (1 + algebraMap p2A_k0 (p2A_L p2A_k0 {x // x ∈ V})
            (p2A_t0 * p2A_y0 ^ 3) * (p2A_z p2A_k0 v ^ bondDegree (bonds V) v)⁻¹)) *
          ∏ b : {b // b ∈ bonds V}, (1 + p2A_z p2A_k0 (p2A_siteSrc V b) +
            p2A_z p2A_k0 (p2A_siteDst V b) +
            algebraMap p2A_k0 (p2A_L p2A_k0 {x // x ∈ V}) p2A_y0⁻¹ *
              p2A_z p2A_k0 (p2A_siteSrc V b) * p2A_z p2A_k0 (p2A_siteDst V b)) →
      algebraMap p2A_k0 (p2A_Estar p2A_k0 {x // x ∈ V} 7) (p2A_ev p2A_t0 p2A_y0 (exAH_QV V)) =
          ((7 : p2A_Estar p2A_k0 {x // x ∈ V} 7) ^ V.card)⁻¹ *
            Algebra.trace (p2A_Estar p2A_k0 {x // x ∈ V} 7) (p2A_L p2A_k0 {x // x ∈ V}) Φ ∧
        algebraMap p2A_k0 (p2A_L p2A_k0 {x // x ∈ V}) (p2A_ev p2A_t0 p2A_y0 (exAH_QV V)) =
          p2A_projector p2A_k0 (fun v : {x // x ∈ V} ↦ bondDegree (bonds V) v) Φ := by
  have hcard : Fintype.card {x // x ∈ V} = V.card := Fintype.card_coe V
  refine ⟨p2S_kummer_group {x // x ∈ V}, ?_, ?_⟩
  · rw [p2A_k0_finrank, hcard]
  · rintro Φ rfl
    rw [← p2A_PhiSite_eq]
    refine ⟨?_, (p2A_k0_projector_site V).symm⟩
    rw [← p2A_k0_trace_site, p2S_Tq_eq, hcard]

/-- **Theorem `thm:kummer` for a finite simple graph `G = (Λ, E_G)` with all degrees at most six**
(`03`, lines 163-246), clause by clause as in `p2S_kummer_torus`; `V = |Λ|`, `d_v` is the degree,
the edge factor of `e = {v, w}` is `1 + z_v + z_w + y⁻¹ z_v z_w` (`p2A_edgeFactor k₀ y⁻¹ e`), and
`Q_G(t, y) = Σ_S t^{|S|} y^{3|S| - e_G(S)}` (eq:Qdef); the exponent is a natural number because
`e_G(S) ≤ 3|S|`. -/
theorem p2S_kummer_graph {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (G : SimpleGraph Λ)
    [DecidableRel G.Adj] (hG : ∀ v, G.degree v ≤ 6) :
    (p2PV_IsPicardVessiot (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v)
        (fun v : Λ ↦ p2A_P Λ (p2A_Estar p2A_k0 Λ 7) v) ∧
      p2PV_dGal (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v) = ⊤ ∧
      ∃ e : Multiplicative (Λ → ZMod 7) ≃*
          p2PV_dGal (p2A_Estar p2A_k0 Λ 7) (fun v : Λ ↦ p2A_delta p2A_k0 v),
        ∀ (j : Λ → ZMod 7) (v : Λ),
          (e (Multiplicative.ofAdd j) : p2A_L p2A_k0 Λ ≃ₐ[p2A_Estar p2A_k0 Λ 7] p2A_L p2A_k0 Λ)
              (p2A_z p2A_k0 v) =
            algebraMap p2A_k0 (p2A_L p2A_k0 Λ) (p2A_zeta7 ^ (j v).val) * p2A_z p2A_k0 v) ∧
    Module.finrank (p2A_Estar p2A_k0 Λ 7) (p2A_L p2A_k0 Λ) = 7 ^ Fintype.card Λ ∧
    ∀ (Φ : p2A_L p2A_k0 Λ) (Q : p2A_k0),
      Φ = (∏ v : Λ, (1 + algebraMap p2A_k0 (p2A_L p2A_k0 Λ) (p2A_t0 * p2A_y0 ^ 3) *
            (p2A_z p2A_k0 v ^ G.degree v)⁻¹)) *
          ∏ e ∈ G.edgeFinset, p2A_edgeFactor p2A_k0 p2A_y0⁻¹ e →
      Q = ∑ S : Finset Λ, p2A_t0 ^ S.card *
          p2A_y0 ^ (3 * S.card - (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card) →
      algebraMap p2A_k0 (p2A_Estar p2A_k0 Λ 7) Q =
          ((7 : p2A_Estar p2A_k0 Λ 7) ^ Fintype.card Λ)⁻¹ *
            Algebra.trace (p2A_Estar p2A_k0 Λ 7) (p2A_L p2A_k0 Λ) Φ ∧
        algebraMap p2A_k0 (p2A_L p2A_k0 Λ) Q =
          p2A_projector p2A_k0 (fun v : Λ ↦ G.degree v) Φ := by
  refine ⟨p2S_kummer_group Λ, p2A_k0_finrank Λ, ?_⟩
  intro Φ Q hΦ hQ
  have hQ' : Q = p2A_QGraph G (fun _ ↦ p2A_t0 * p2A_y0 ^ 3) (fun _ ↦ p2A_y0⁻¹) := by
    rw [hQ, p2A_QGraph]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hle : (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card ≤ 3 * S.card := by
      rw [← p2A_graph_inner_card]
      exact p2A_inner_card_le _ _ (fun v ↦ by rw [p2A_graph_deg]; exact hG v) S
    rw [Finset.prod_const, Finset.prod_const, mul_pow, ← pow_mul, mul_assoc, inv_pow,
      pow_sub₀ _ p2A_y0_ne_zero hle]
  have hΦ' : Φ = p2A_PhiGraph G (fun _ ↦ p2A_t0 * p2A_y0 ^ 3) (fun _ ↦ p2A_y0⁻¹) := hΦ
  rw [hQ', hΦ', ← p2S_Tq_eq]
  exact ⟨(p2A_trace_graph G p2A_zeta7_primitive _ _ fun v ↦ (hG v).trans_lt (by norm_num)).symm,
    (p2A_projector_graph G _ _).symm⟩

end

end Ising3D
