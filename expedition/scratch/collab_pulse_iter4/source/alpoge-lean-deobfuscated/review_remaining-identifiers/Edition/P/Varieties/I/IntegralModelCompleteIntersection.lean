/- Reading edition
Proves from the good reduction inputs that every finite generating family of the integral
model of a smooth saturated homogeneous ideal forms a local complete intersection of the
expected codimension.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.C.CompleteIntersectionAfterClearing
set_option autoImplicit false

namespace ProjectiveVarieties2.F
open MvPolynomial ProjectiveVarieties2.W.primeEmbedding2
theorem integral_model_isLci : GoodReductionInputs → IntegralModelIsLci := fun o N n K _ _ O _ I coordWeight _ scaleChain st _ hWeightIdentity q G e k _ φ x hx => by
  have p2 : ∀ f, IsSaturated2 I f → f ∈ I := fun f m => st.le (show f ∈ hom_isSaturated I from m)
  have p1 : I.IsPrime := by
    obtain ⟨P, h2, h3, -⟩ := scaleChain.integral K (RingHom.id K)
    rw [show (map (RingHom.id K) : Poly2 N K →+* Poly2 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at h3
    exact (Ideal.ext fun f => (h3 f).trans ⟨p2 f, fun hf => TangentIdeal.le_saturation2 I hf⟩ : P = I) ▸ h2
  obtain ⟨L, _, ψ, ξ, hξ⟩ : ∃ (L : Type) (_ : Field L) (ψ : K →+* L) (ξ : Fin N → L), ∀ f, eval₂ ψ ξ f = 0 ↔ f ∈ I :=
    ⟨FractionRing (Poly2 N K ⧸ I), inferInstance, ((algebraMap (Poly2 N K ⧸ I) _).comp (Ideal.Quotient.mk I)).comp C, (algebraMap (Poly2 N K ⧸ I) _).comp (Ideal.Quotient.mk I) ∘ X, fun f => by
      rw [← eval₂_comp_left, eval₂_eta, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]⟩
  obtain ⟨H, h, h1, h2, h3⟩ : ∃ (H : Fin (N - (n + 1)) → Poly2 N K) (h : Poly2 N K), (∀ t, H t ∈ I) ∧ h ∉ I ∧ ∀ f ∈ I, h * f ∈ gen H := by
    have on : On2 I ψ ξ := ⟨fun h0 => p1.ne_top ((Ideal.eq_top_iff_one _).2 (p2 1 fun l => ⟨1, (hξ _).1 (by simp [h0])⟩)), fun f => (hξ f).2⟩
    obtain ⟨m, H, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
    obtain rfl : gen H = I := e
    have fr : ∀ (k : Type) [Field k] (φ : K →+* k) x, On2 (gen H) φ x → (∃ (ι : Fin (N - (n + 1)) → Fin m) (κ : _), eval₂ φ x (jacobianMinor H ι κ) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1) + 1) → Fin m) (κ : _), eval₂ φ x (jacobianMinor H ι κ) = 0 := fun k _ φ x hx => by
      obtain ⟨w, h1, h2⟩ := scaleChain.smooth k φ x hx.1 hx.2
      exact ((((o.gen N K _ H).1 k φ x).2 hx).2 n w ⟨h1, h2⟩).2
    obtain ⟨ι, κ, h, h1, h2⟩ := o.saturation6 N _ K _ H (fun k _ φ x hx => (fr k φ x hx).1) (fun ι κ => TangentIdeal.le_saturation2 _ ((hξ _).1 ((fr L ψ ξ on).2 ι κ))) L ψ ξ on
    exact ⟨H ∘ ι, h, fun t => Ideal.subset_span ⟨ι t, rfl⟩, fun h0 => h2 ((hξ _).2 (Ideal.mul_mem_right _ _ h0)), fun f hf => JacobianTransfer.mul_mem_of_mul_generators_mem h1 hf⟩
  have hGenPrime : (gen G).IsPrime := e ▸ Ideal.comap_isPrime _ _
  have mG : ∀ f, f ∈ gen G ↔ map (algebraMap O K) f ∈ I := fun f => e ▸ Iff.rfl
  have hGenMem : ∀ j, G j ∈ gen G := fun j => Ideal.subset_span ⟨j, rfl⟩
  rw [← e] at hWeightIdentity
  obtain ⟨w, hWidthBound, hDist⟩ := hWeightIdentity k φ x hx.1 hx.2
  obtain ⟨ι, κ, h0⟩ := ((((o.gen N O _ G).1 k φ x).2 hx).2 n w ⟨hWidthBound, hDist⟩).2.1
  obtain ⟨P, hBoundedPreds, hIsFormula, hEvalEq⟩ := o.cutInput N _ O k φ (G ∘ ι) κ x (fun j => hx.2 _ (hGenMem _)) h0
  obtain ⟨tagCapacity, hTagCapacity, -⟩ := (o.gen N O _ (G ∘ ι)).2.2.2 K (algebraMap O K)
  obtain ⟨u, u1, hu⟩ := swap ψ ξ H (quarterMin (algebraMap O K) (G ∘ ι)) h κ (fun t => (hξ _).2 (h1 t)) (fun t => (hξ _).2 ((mG _).1 (hGenMem _))) (fun e => h2 ((hξ _).1 e))
    (fun t => h3 _ ((mG _).1 (hGenMem _))) fun e => h0 (hx.2 (jacobianMinor (G ∘ ι) id κ) ((mG _).2 (hTagCapacity _ id κ ▸ (hξ _).1 e)))
  obtain ⟨h₀, v, v0, e'⟩ := clear (A := O) (u * h)
  have n0 : h₀ ∉ P := fun m => by
    obtain ⟨g, hgMem, g1⟩ := (hEvalEq _).1 m
    have := (hξ _).2 ((mG _).1 ((hGenPrime.mem_or_mem (Ideal.span_mono (Set.range_comp_subset_range ι G) g1)).resolve_left fun z => hgMem (hx.2 g z)))
    rw [e', eval₂_mul, eval₂_mul, eval₂_C] at this
    exact mul_ne_zero (mul_ne_zero u1 fun e => h2 ((hξ _).1 e)) ((map_ne_zero ψ).2 v0) this
  choose g hgMem g1 using fun j => (hEvalEq (G j)).1 (by
    obtain ⟨a, a0, a1⟩ := exists_const_mul_mem_of_map_mem (K := K) (gen (G ∘ ι)) (h₀ * G j) (by
      rw [← tagCapacity, map_mul, e', mul_right_comm, mul_assoc u]
      exact Ideal.mul_mem_right _ _ (JacobianTransfer.mul_mem_of_mul_generators_mem hu (h3 _ ((mG _).1 (hGenMem j)))))
    exact (hBoundedPreds.mem_or_mem ((hBoundedPreds.mem_or_mem ((hEvalEq _).2 ⟨1, by simp, by rwa [one_mul]⟩)).resolve_left fun z => a0 (hIsFormula a z))).resolve_left n0)
  refine ⟨ι, κ, ∏ j, g j, fun j => Ideal.mem_of_dvd _ (mul_dvd_mul_right (Finset.dvd_prod_of_mem g (Finset.mem_univ j)) _) (g1 j), ?_⟩
  rw [eval₂_mul, eval₂_prod]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hgMem j) h0
end ProjectiveVarieties2.F
