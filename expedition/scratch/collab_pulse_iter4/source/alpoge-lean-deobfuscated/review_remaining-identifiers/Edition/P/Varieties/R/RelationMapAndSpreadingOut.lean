/- Reading edition
Shows the canonical-form relation polynomials commute with coefficient ring maps, and uses
this with saturation, generator, Cramer and criterion laws to spread smooth canonical
systems over finitely generated subrings.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.F.FiniteDataSpreadingOut

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial SmoothHypersurfaces2 SpreadingOutProperties

theorem SpreadingOutProperties.map_rel (cr : JacobianDerivationLaws) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : ChartPolynomialFamily N n a A) (G : Fin c → Poly2 N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (quarterMin ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => jacobianDerivation3 G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => jacobianDerivation3 (quarterMin ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem smooth_spreads_out_of_laws : SaturationLaws → GeneratorLaws → JacobianDerivationLaws → CanonicalCriterion → SmoothSpreadsOut := by
  intro hBase gb cr ci N n d a b E J _ _ G₀ ⟨hom, hHomSpec, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → Poly2 N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      On2 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have hPowInSpan : ∀ (J : Type) [Fintype J] (F : J → Poly2 N E) f, vanishesOnCommonZeros F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (hBase N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : HoldsOverLargeSubrings E fun A _ ι => ∀ G : J → Poly2 N A, quarterMin ι G = G₀ → IsLocalCompleteIntersection (N - (n + 1)) G ∧ ∃ e γ, DeterminantChartData n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (quarterMin ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (vanishesOnCommonZeros_spreadsOut hPowInSpan (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, hWidthBound, hDistBound, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨hWidthBound, hDistBound⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ On2 (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ hHomSpec le can.1).1 can
  obtain ⟨m, t, ht⟩ := SpreadingOutProperties.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × Poly2 N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * jacobianMinor G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := hHomSpec k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := SpreadingOutProperties.lift fun i => (t i).1.2.2
  have a2 := SpreadingOutProperties.lift (Function.uncurry γ₀)
  have a3 := nz hPowInSpan ht
  have hAllPairs := HoldsOverLargeSubrings.all fun i => HoldsOverLargeSubrings.all fun j => mem_span_spreadsOut ((t i).2 j)
  have hNz := nz hPowInSpan (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have hAllDecide := HoldsOverLargeSubrings.all fun ι : Fin (N - (n + 1)) → J => HoldsOverLargeSubrings.all fun κ => HoldsOverLargeSubrings.all fun μ => HoldsOverLargeSubrings.all fun l => HoldsOverLargeSubrings.all fun l' => HoldsOverLargeSubrings.all fun S => HoldsOverLargeSubrings.all fun S' =>
    vanishesOnCommonZeros_spreadsOut hPowInSpan (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.conj2 (a2.conj2 (a3.conj2 (hAllPairs.conj2 (hNz.conj2 hAllDecide))))).mono ?_
  rintro A _ ι inj ⟨⟨h, hScaledLe⟩, ⟨γ, hCapacityLe⟩, hIndexCardLe, hCostLe, hSizeLe, hFirstBound⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => hCapacityLe (l, S)
  have s : IsLocalCompleteIntersection (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := hIndexCardLe G (fun i => h i * jacobianMinor G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (hScaledLe i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => hCostLe i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (hScaledLe i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => hFirstBound ι' κ μ l l' S S' G _ (fun _ => rfl) (SpreadingOutProperties.map_rel cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := hSizeLe G γ (fun _ => rfl) hCapacityLe k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end ProjectiveVarieties2
