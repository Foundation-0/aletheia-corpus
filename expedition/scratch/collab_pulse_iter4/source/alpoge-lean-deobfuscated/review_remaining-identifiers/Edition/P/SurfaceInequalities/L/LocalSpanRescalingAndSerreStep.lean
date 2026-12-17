/- Reading edition
Shows that equal valuation-ring spans of scaled families stay equal after rescaling,
proves local insertion lemmas at low and high scales, and assembles the Serre uniformity
step.
-/

import P.SurfaceInequalities.S.ScaledSpanMembership
import P.SurfaceInequalities.L.LocalDropGenericPointRescaling
import P.SurfaceInequalities.S.ScalingInvarianceOfFamilies
import P.SurfaceInequalities.V.VanishingWeightsSpanMembership

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem toFamily_rescale_of_span_eq {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = scaledSpan V a S') (c : F) : scaledSpan V c S = scaledSpan V (c * a) S' :=
  le_antisymm (scaled_span_le fun _ hs => smul_mem_of_toFamily_mem c (fun _ h => smul_mem_scaled_span _ h) (h ▸ Submodule.subset_span hs))
    (scaled_span_le fun s hs => mul_smul c a s ▸ smul_mem_of_span_mem c (fun _ h => smul_mem_scaled_span _ h) (h ▸ smul_mem_scaled_span a hs))

theorem mem_of_pow_mem_of_pos {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (SubFamily K ρ)} {Λ : Set (K × K)} {p l : SubFamily K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : scaledSpan V a E ⊔ scaledSpan V (a / (u * x)) G' = scaledSpan V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ scaledSpan V (u * x ^ N) E, (a / (u * x)) • y ∈ scaledSpan V a E := fun y =>
    smul_mem_of_toFamily_mem _ fun s => smul_mem_toFamily_of_div ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (mem_of_pow_mem_of_pos hN h.mem7) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (scaled_span_mono (Set.subset_insert _ _)) (scaled_span_le fun v hvMem => ?_)) (scaled_span_le ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v hvMem)
    rw [smul_add]
    refine add_mem (smul_mem_of_toFamily_mem _ ?_ hy) (scaled_span_mono (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ smul_mem_scaled_span a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (smul_mem_of_span_mem _ (fun _ => smul_mem_scaled_span _) hy)
    · exact Submodule.mem_sup_left (smul_mem_scaled_span a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : scaledSpan V a (insert (x⁻¹ • p) E) ⊔ scaledSpan V (a / (u * x ^ N / x)) G =
      scaledSpan V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ scaledSpan V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine smul_mem_of_toFamily_mem _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := mem_of_pow_mem_of_pos hN (by convert h.sqMem using 1; ring)
      convert smul_mem_of_mem_integer this (smul_mem_scaled_span a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact smul_mem_toFamily_of_div ha (by convert mem_of_pow_mem_of_pos hN h.mem7 using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (scaled_span_mono (Set.subset_insert _ _)) (scaled_span_le fun g hg => ?_)) (scaled_span_le ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (scaled_span_mono (Set.subset_insert _ _) (key g hg)) ?_
    convert smul_mem_of_mem_integer (h1 g hg) (smul_mem_scaled_span a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, hgNe13, g1⟩ := h2
      convert smul_mem_of_mem_integer g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (smul_mem_scaled_span (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (smul_mem_scaled_span a hs)

end

open LocalDropAssembly.GeneratorTransferWithFiberShift budget7 in
theorem wide_scale_reduction_of_inputs : WideScaleReductionOfInputs := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D paddedTensor hIsFormula Q h hDefinable hScalars
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.scaledDerivation
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = mapConstant Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, hRBoundLeft, hRBoundRight⟩ := hR K
  obtain ⟨k, hk⟩ := o.projectiveIndex.indexWitness L Ω t hb _ ν ⊤ h.degreeSub
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, hZSpec⟩ := h.hPreserved3
  set D₁ := D - hIsFormula + Q + (k : ℚ) • eval2 K t with hDOneDef
  obtain ⟨H', hHSpec⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • eval2 K t) (D + -hIsFormula) (by simpa [hDOneDef] using hScalars)
    (by convert r2 _ _ hDefinable (hRBoundLeft k (eval2 K t) (by positivity) (r1 _ _)) using 1; rw [hDOneDef]; abel)
  obtain ⟨R, s1, s2⟩ := hRBoundRight (D + (N : ℚ) • -hIsFormula - -hIsFormula - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -hIsFormula - -hIsFormula) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, BogomolovMiyaokaYauTheory.IsUnitBounded b.1 V → ∃ θ x p, ∃ l : SubFamily K r, RepresentsDivisorValuation paddedTensor V θ ∧ RepresentsDivisorValuation (-hIsFormula) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, RepresentsDivisorValuation D₁ V a → unitSubmodule H' V = scaledSpan V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, RepresentsDivisorValuation (D₁ + R) V a → unitSubmodule H V = scaledSpan V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, contractPair κ g ∈ scaledSpan V a (logDerivativePair A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, hLocU, hThetaProp2, hxProp3, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨hGenPos, -, -, hPoleProp⟩ := poleChoice_generalPosition_props o.gen t0 b V ((o.projectiveIndex.under L Ω t hb K V).2 b hV) k
    have u0 := ne_zero_of_realizes hLocU
    have x0 := ne_zero_of_realizes hxProp3
    have xV := mem_of_pow_mem_of_pos h.pos hl.mem7
    have low : ∀ a, RepresentsDivisorValuation D₁ V a → unitSubmodule H' V = scaledSpan V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [hHSpec V a _ _ ga ((g2 _ _ k).1 hGenPos) (generalPosition_add_mul hLocU hxProp3), ← hl.low h.pos u0 x0 (ne_zero_of_realizes ga), Finset.coe_image]
      congr 1
      refine le_antisymm (scaled_span_le ?_) (scaled_span_le ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← mul_pow_smul_up_inv_pow_smul t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ hPoleProp)]
        exact smul_mem_scaled_span a ⟨_, inv_pow_smul_le_one h.degreeSub b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (pow_smul_le_max_pow h.degreeSub b k he)
        rw [show a • up K e = (a / algebraMap Ω K (GeneratorTransferWithFiberShift.poleChoice b) ^ k) • up K (GeneratorTransferWithFiberShift.poleChoice b ^ k • e) by
          rw [up_smul, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k hPoleProp)], e1, up_sum_smul2, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact smul_mem_of_mem_integer (hV _ (hc q)) (smul_mem_scaled_span _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, hThetaProp2, hxProp3, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', hAction14⟩ := exists_generalPosition D₁ V
    have a0 := ne_zero_of_realizes ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (ne_zero_of_realizes hThetaProp2)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga hAction14 ((g1 _ _ (generalPosition_add_mul hLocU ((g2 _ _ N).1 hxProp3))).2.2.2 _ _ hxProp3).2
    rw [toFamily_rescale_of_span_eq (low a' hAction14), div_mul_cancel₀ _ (ne_zero_of_realizes hAction14)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (ne_zero_of_realizes hThetaProp2) (fun g hg => (valuation_le_iff_div_mem5 V n0).1
      (top ▸ Finset.le_sup (f := fun g : SubFamily K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have hgNe13 : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, hgNe13, (valuation_le_iff_div_mem5 V hgNe13).1 (top.symm.trans e).le⟩
    have sub : logDerivativePair A A' '' Ψ ⊆ logDerivativePair A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← rhoLinear_apply, map_add]
    refine add_mem (map_mem_of_scaled_images _ ?_ hy) (map_mem_of_scaled_images _ (fun g hg => smul_mem_of_toFamily_mem _ (fun s hs => smul_mem_toFamily_of_div a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine smul_mem_of_toFamily_mem _ (fun s hs => smul_mem_toFamily_of_div a0 (mem_of_pow_mem_of_pos h.pos ?_) (sub hs)) hl.hLogP5
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := hZSpec b
        have := rho_smul_up_rescaled hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, rhoLinear_apply, this]
        refine smul_mem_of_mem_integer (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact smul_mem_scaled_span a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.degreeSub, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga hAction14 w => ?_⟩
  · obtain ⟨θ, x, p, l, hThetaProp2, hxProp3, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := exists_generalPosition (D₁ + R) V
    refine ⟨a, θ, x, ga, hThetaProp2, hxProp3, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [scaledSpan, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.projectiveIndex.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [scaledSpan, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.projectiveIndex.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, hThetaProp2, hxProp3, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      linear_map_mem_of_mem_span (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' hAction14, (e a ga).1, scaledSpan, scaledSpan, InfiniteDepthScaling.mem_span_smul_image_iff (ne_zero_of_realizes hAction14), InfiniteDepthScaling.mem_span_smul_image_iff (ne_zero_of_realizes ga),
      inv_smul_smul₀ (ne_zero_of_realizes hAction14), inv_smul_smul₀ (ne_zero_of_realizes ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [valSubring_smul_eq_coe_smul, z y hy, l1, ne_zero_of_realizes hThetaProp2, ne_zero_of_realizes hxProp3] using h0
    rwa [valSubring_smul_eq_coe_smul, this, zero_smul, zero_add]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
