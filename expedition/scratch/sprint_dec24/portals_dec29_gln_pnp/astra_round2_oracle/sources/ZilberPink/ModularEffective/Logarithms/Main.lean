import Mathlib
import ZilberPink.ModularEffective.Defs
import ZilberPink.ModularEffective.Logarithms.Embedding

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open Filter Topology MvPolynomial ModularEffective.B
open ZilberPinkModular.Z (AnalyticOnUnitIntervalAlgebra OpenUnitInterval)

noncomputable section

theorem log_holds : TangentPointEmbedsInComplex → EffectiveModularPolynomials → ModularLogarithms := by
  intro hE hΦ
  unfold ModularLogarithms
  intro n k x J T1 I hP
  classical
  obtain ⟨z, him, hj, hrel, hcst, hmob⟩ := exists_arcs_const_moebius_relations hΦ k x J T1 I hP
  choose! o c0 c1 c2 c3 ho hmo using hmob
  have hdom : IsDomain AnalyticOnUnitIntervalAlgebra := ZilberPinkModular.Z.UltrafilterGermLemmas.R3a_holds
  have hR3c : ZilberPinkModular.Z.R3c := ZilberPinkModular.Z.UltrafilterGermLemmas.R3c_holds
  obtain ⟨D0, hD0, hker⟩ := @hR3c hdom
  obtain ⟨s0⟩ : Nonempty OpenUnitInterval := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let gv : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, c3 i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing AnalyticOnUnitIntervalAlgebra) (EmbeddingIndex₂ n) Empty (fractionRingCoordinates z him gv)
    (fun j => D0 (fractionRingCoordinates z him gv j)) Empty.elim hP.cnt fun G hG => by rw [← derivation_aeval_eq_sum_pderiv_subfield D0 _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing AnalyticOnUnitIntervalAlgebra) = fractionRingCoordinates z him gv j := fun j => (hy j).1
  have hl1 : ∀ j, (l' j : FractionRing AnalyticOnUnitIntervalAlgebra) = D0 (fractionRingCoordinates z him gv j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (wI q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (tr_rel z him gv hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨tr_ram z him gv D0 hD0 φ D y' l' hy1 hl1 hD s0 i, (derivation_eq_zero_iff_arc_const z him gv D0 hker φ D y' l' hl1 hD i).trans (hcst i),
        tr_const z him gv D0 φ D y' l' hl1 hD i, fun hi =>
          ⟨ho i hi, map_moebius_relation z him gv φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end ModularEffective
