/- Reading edition
Assembles the main bounds for disjoint marked points and a nonzero derivation by
organizing the points into a single injective family.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.G.GoodChartDataConstruction

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V IsLocalRing GoodChartData
open scoped Classical

theorem main_bounds_of_marked_point_data (h : WithEveryAtom) : CurveHeightHypotheses.MainBounds := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : HypGeneration := h.toHypGeneration
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → Place2 K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, hFZero, s₀⟩ := exists_stable_model g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := exists_stable_nonvanishing g hW hFZero s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.hExistsPoint K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.hLaw2 K L (Q 0) (centerAt (Q 0) f)
  obtain ⟨J, hJ⟩ := e1.1 o
  choose! z hConstReduction hProductReduction hzSpec18 using h.hExistsWitness3 K L W hW f _ Q ν ht 0 J hJ
  have ins := fun k hk => h.hWitnessBound4 K L W hW f _ Q ν ht 0 J hJ k _ (hConstReduction k hk) (hzSpec18 k hk)
  have e : localizedCoordinateSubring W f (compositeValuationSubring W (Q 0)) = markedSubring ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, hSysFirst, hSysSecond, hSysThird, sys⟩ := h.hSystem2 K L W hW f ν.tr (Q 0) (centerAt (Q 0) f)
    (fun c => by simp [c, Place2.ord2] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * genus2 K L) (4 * genus2 K L + 1)).image fun k => z k * centerAt (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at hSysSecond
  obtain ⟨η, hEta, hEtaBound, hEtaPos, hEtaMulLe, hEtaLt⟩ := h.coordDual K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.valuationBounds K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, centerAt (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (hSysSecond i)).2 _ e, sys, fun k hk => ⟨hConstReduction k hk.1,
    hSysFirst (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (hSysSecond i)).1, hSysThird, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.everyAtom2 K L W hW f _ Q ν ht st d C hd hC η (divisor_space_mono ?_ hEta) hEtaBound⟩
  · have := (e2 J hJ (z k)).2.1 k (by simpa using mem_riemann_roch_iff_valuation_le.1 (hConstReduction k hk.1) (Q 0))
    rw [zpow_natCast, hProductReduction k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at hEta
  · have : d (centerAt (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact valuation_eq_one_of_unit2 hEtaPos (le hEtaMulLe) (le hEtaLt)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end ArithmeticCore.Pipeline.CurveHeightHypotheses
