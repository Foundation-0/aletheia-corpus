/- Reading edition
Applies Zorn’s lemma to graphs of partial ring maps. A map into an
algebraically closed field extends to a valuation ring of the ambient field.
-/

import P.AbelianHeights.F.FunctionFieldGaloisCharacters

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open Function

namespace valuation_extension_of_ring_map

open IsLocalRing

variable {K Ω : Type} [Field K] [Field Ω]

def IsFunctionalGraph (G : Subring (K × Ω)) : Prop := ∀ c : Ω, ((0 : K), c) ∈ G → c = 0

lemma IsFunctionalGraph.eq {G : Subring (K × Ω)} (hG : IsFunctionalGraph G) {a : K} {b c : Ω}
    (hb : (a, b) ∈ G) (hc : (a, c) ∈ G) : b = c := by
  have h : ((0 : K), b - c) ∈ G := by simpa using G.sub_mem hb hc
  exact sub_eq_zero.mp (hG _ h)

lemma extend2 [IsAlgClosed Ω] (B : Subring K) [IsLocalRing B] (g : B →+* Ω)
    (hg : ∀ b, g b = 0 ↔ b ∈ maximalIdeal B) (x : K)
    (hx : (maximalIdeal B).map (algebraMap B (Algebra.adjoin B {x})) ≠ ⊤) :
    ∃ h : Algebra.adjoin B {x} →+* Ω, ∀ b : B, h (algebraMap B _ b) = g b := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hx
  have hcomap : M.comap (algebraMap B (Algebra.adjoin B {x})) = maximalIdeal B :=
    ((maximalIdeal.isMaximal B).eq_of_le (Ideal.comap_ne_top _ hM.ne_top)
      (Ideal.map_le_iff_le_comap.mp hle)).symm
  have : M.LiesOver (maximalIdeal B) := ⟨hcomap.symm⟩
  let : Field (Algebra.adjoin B {x} ⧸ M) := Ideal.Quotient.field M
  let : Field (B ⧸ maximalIdeal B) := Ideal.Quotient.field _
  have : Algebra.FiniteType B (Algebra.adjoin B {x}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton x)
  have : Algebra.FiniteType (B ⧸ maximalIdeal B) (Algebra.adjoin B {x} ⧸ M) :=
    algebra_finiteType_of_liesOver M (maximalIdeal B)
  have : Module.Finite (B ⧸ maximalIdeal B) (Algebra.adjoin B {x} ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsIntegral (B ⧸ maximalIdeal B) (Algebra.adjoin B {x} ⧸ M) :=
    Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsAlgebraic (B ⧸ maximalIdeal B) (Algebra.adjoin B {x} ⧸ M) :=
    Algebra.IsIntegral.isAlgebraic
  let φ : B ⧸ maximalIdeal B →+* Ω :=
    Ideal.Quotient.lift (maximalIdeal B) g (fun a ha => (hg a).mpr ha)
  let : Algebra (B ⧸ maximalIdeal B) Ω := φ.toAlgebra
  let L : (Algebra.adjoin B {x} ⧸ M) →ₐ[B ⧸ maximalIdeal B] Ω := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk M), fun b => ?_⟩
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← Ideal.Quotient.algebraMap_mk_of_liesOver M (maximalIdeal B), L.commutes]
  exact Ideal.Quotient.lift_mk _ _ _

end valuation_extension_of_ring_map

open valuation_extension_of_ring_map IsLocalRing in
theorem valuation_extension_of_ring_map : ValuationRingExtension := by
  intro R K Ω _ _ _ _ j f hj
  classical
  let G₀ : Subring (K × Ω) := (j.prod f).range
  have hG₀ : IsFunctionalGraph G₀ := by
    rintro c ⟨r, hr⟩
    simp only [RingHom.prod_apply, Prod.mk.injEq] at hr
    have hr0 : r = 0 := hj (by rw [hr.1, map_zero])
    rw [← hr.2, hr0, map_zero]
  obtain ⟨G, hG0LeG, hmax⟩ := zorn_le_nonempty₀
    {G : Subring (K × Ω) | IsFunctionalGraph G ∧ G₀ ≤ G} (by
      intro c hcs hc y hy
      have hcNonempty : c.Nonempty := ⟨y, hy⟩
      refine ⟨sSup c, ⟨fun t ht => ?_, (hcs hy).2.trans (le_sSup hy)⟩, fun z hz => le_sSup hz⟩
      obtain ⟨H, hH, htMemH⟩ := (Subring.mem_sSup_of_directedOn hcNonempty hc.directedOn).mp ht
      exact (hcs hH).1 t htMemH) G₀ ⟨hG₀, le_rfl⟩
  have hGf : IsFunctionalGraph G := hmax.1.1
  have hGMaximal : ∀ H : Subring (K × Ω), IsFunctionalGraph H → G ≤ H → H ≤ G :=
    fun H hH hle => hmax.2 ⟨hH, hG0LeG.trans hle⟩ hle
  let B : Subring K := G.map (RingHom.fst K Ω)
  have hB : ∀ b : B, ∃ c : Ω, ((b : K), c) ∈ G := by
    rintro ⟨_, ⟨⟨a, c⟩, h, rfl⟩⟩
    exact ⟨c, h⟩
  let liftFun : B → Ω := fun b => (hB b).choose
  have hgf : ∀ b : B, ((b : K), liftFun b) ∈ G := fun b => (hB b).choose_spec
  have hgu : ∀ (b : B) c, ((b : K), c) ∈ G → liftFun b = c := fun b c h => hGf.eq (hgf b) h
  let g : B →+* Ω :=
    { toFun := liftFun
      map_one' := hgu 1 1 G.one_mem
      map_mul' := fun a b => hgu _ _ (G.mul_mem (hgf a) (hgf b))
      map_zero' := hgu 0 0 G.zero_mem
      map_add' := fun a b => hgu _ _ (G.add_mem (hgf a) (hgf b)) }
  have hGraphMem : ∀ {a : K} {c : Ω}, (a, c) ∈ G → ∃ h : a ∈ B, g ⟨a, h⟩ = c :=
    fun {a c} hac => ⟨⟨(a, c), hac, rfl⟩, hgu _ _ hac⟩
  have hNeZeroOfGNe : ∀ b : B, g b ≠ 0 → (b : K) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hloc : ∀ b : B, g b ≠ 0 → (b : K)⁻¹ ∈ B := by
    intro b hb
    have hw : ((b : K), g b) ∈ G := hgf b
    let w : K × Ω := ((b : K), g b)
    let H : Subring (K × Ω) :=
      { carrier := {y | ∃ n : ℕ, w ^ n * y ∈ G}
        mul_mem' := by
          rintro y z ⟨m, hm⟩ ⟨n, hn⟩
          exact ⟨m + n, by convert G.mul_mem hm hn using 1; ring⟩
        one_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro y z ⟨m, hm⟩ ⟨n, hn⟩
          refine ⟨m + n, ?_⟩
          convert G.add_mem (G.mul_mem (G.pow_mem hw n) hm) (G.mul_mem (G.pow_mem hw m) hn)
            using 1
          ring
        zero_mem' := ⟨0, by simp⟩
        neg_mem' := by
          rintro y ⟨m, hm⟩
          exact ⟨m, by simpa [mul_neg] using G.neg_mem hm⟩ }
    have hH : IsFunctionalGraph H := by
      rintro c ⟨n, hn⟩
      have hn' : ((0 : K), g b ^ n * c) ∈ G := by simpa [w, Prod.pow_mk] using hn
      exact (mul_eq_zero.mp (hGf _ hn')).resolve_left (pow_ne_zero _ hb)
    have hGH : G ≤ H := fun y hy => ⟨0, by simpa using hy⟩
    have hz : ((b : K)⁻¹, (g b)⁻¹) ∈ H := by
      refine ⟨1, ?_⟩
      have h1 : w ^ 1 * ((b : K)⁻¹, (g b)⁻¹) = 1 := by
        simp only [pow_one, w, Prod.mk_mul_mk, mul_inv_cancel₀ (hNeZeroOfGNe b hb),
          mul_inv_cancel₀ hb, Prod.mk_one_one]
      rw [h1]
      exact G.one_mem
    exact (hGraphMem (hGMaximal H hH hGH hz)).1
  have hunit : ∀ b : B, IsUnit b ↔ g b ≠ 0 := by
    intro b
    refine ⟨fun h => (h.map g).ne_zero, fun hb => ?_⟩
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨_, hloc b hb⟩, Subtype.ext (mul_inv_cancel₀ (hNeZeroOfGNe b hb))⟩
  have : IsLocalRing B := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases ha : g a = 0
    · exact Or.inr ((hunit _).mpr (by simp [ha]))
    · exact Or.inl ((hunit _).mpr ha)
  have hg : ∀ b, g b = 0 ↔ b ∈ maximalIdeal B := by
    intro b
    rw [mem_maximalIdeal, mem_nonunits_iff, hunit, not_not]
  have key : ∀ x : K, (maximalIdeal B).map (algebraMap B (Algebra.adjoin B {x})) ≠ ⊤ →
      x ∈ B := by
    intro x hx
    obtain ⟨h, hh⟩ := extend2 B g hg x hx
    let H : Subring (K × Ω) := (((Algebra.adjoin B {x}).val : _ →+* K).prod h).range
    have hH : IsFunctionalGraph H := by
      rintro c ⟨s, hs⟩
      simp only [RingHom.prod_apply, Prod.mk.injEq] at hs
      have hs0 : s = 0 := Subtype.ext hs.1
      rw [← hs.2, hs0, map_zero]
    have hGH : G ≤ H := by
      rintro ⟨a, c⟩ hac
      obtain ⟨ha, rfl⟩ := hGraphMem hac
      exact ⟨algebraMap B _ ⟨a, ha⟩, by simp only [RingHom.prod_apply, hh]; rfl⟩
    have hxGraphMem : (x, h ⟨x, Algebra.self_mem_adjoin_singleton B x⟩) ∈ G :=
      hGMaximal H hH hGH ⟨⟨x, _⟩, rfl⟩
    exact (hGraphMem hxGraphMem).1
  have hIntClosed : ∀ x : K, IsIntegral B x → x ∈ B := by
    intro x hx
    apply key
    have : Algebra.IsIntegral B (Algebra.adjoin B {x}) := Algebra.IsIntegral.adjoin (by simpa)
    obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := Algebra.adjoin B {x}) (maximalIdeal B) (le_maximalIdeal (RingHom.ker_ne_top _))
    intro htop
    apply hQ.ne_top
    rw [eq_top_iff, ← htop, Ideal.map_le_iff_le_comap]
    exact e.ge
  have hMemOrInvMem : ∀ x : K, x ∈ B ∨ x⁻¹ ∈ B := by
    intro x
    refine or_iff_not_imp_left.mpr fun hx => hIntClosed _ ?_
    have hx0 : x ≠ 0 := fun e => hx (e ▸ B.zero_mem)
    let := invertibleOfNonzero hx0
    have htop : (maximalIdeal B).map (algebraMap B (Algebra.adjoin B {x})) = ⊤ :=
      not_not.mp fun h => hx (key x h)
    have ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top x _
      (maximalIdeal.isMaximal B).ne_top (top_unique (htop.ge.trans le_self_add))
    have H : IsUnit p.leadingCoeff := of_not_not fun h => by simpa using sub_mem h hp
    exact ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
  let O : ValuationSubring K := { B with mem_or_inv_mem' := hMemOrInvMem }
  have hbase : ∀ r, (j r, f r) ∈ G := fun r => hG0LeG ⟨r, rfl⟩
  exact ⟨O, g, fun a => (hGraphMem (hbase a)).1, fun a => (hGraphMem (hbase a)).2⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
