/- Reading edition
Defines saturated homogeneous ideals, tangent spaces, local complete intersection and
canonical-form predicates for projective varieties, and states their laws under
saturation, linear changes, field extension, specialization and analytic rationality.
-/

import P.Varieties.H.HolomorphicFamiliesOfCanonicalCones

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces2
open Filter hiding map

namespace ProjectiveVarieties2

abbrev Poly2 (N : ℕ) (A : Type) [CommRing A] : Type := MvPolynomial (Fin N) A

abbrev ChartPolynomialFamily (N n a : ℕ) (A : Type) [CommRing A] : Type := Fin N → (Fin a → Fin (n + 1) → Fin N) → Poly2 N A

section Defs
variable {N n a : ℕ} {A J : Type} [CommRing A]

def hom_isSaturated (I : Ideal (Poly2 N A)) : Ideal (Poly2 N A) where
  carrier := {f | IsSaturated2 I f}
  add_mem' := fun {f g} hf hg l => by
    obtain ⟨u, hu⟩ := hf l
    obtain ⟨v, hVSpec⟩ := hg l
    refine ⟨u + v, ?_⟩
    rw [show X l ^ (u + v) * (f + g) = X l ^ v * (X l ^ u * f) + X l ^ u * (X l ^ v * g) by ring]
    exact I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hVSpec)
  zero_mem' := fun _ => ⟨0, by simp⟩
  smul_mem' := fun c f hf l => by
    obtain ⟨u, hu⟩ := hf l
    refine ⟨u, ?_⟩
    rw [show X l ^ u * c • f = c * (X l ^ u * f) by rw [smul_eq_mul]; ring]
    exact I.mul_mem_left _ hu

def gen (G : J → Poly2 N A) : Ideal (Poly2 N A) := Ideal.span (Set.range G)

def quarterMin {B : Type} [CommRing B] (φ : A →+* B) (G : J → Poly2 N A) : J → Poly2 N B := fun j => map φ (G j)

def On2 (I : Ideal (Poly2 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) : Prop :=
  x ≠ 0 ∧ ∀ f ∈ I, eval₂ φ x f = 0

def IsAdaptedBasis2 (I : Ideal (Poly2 N A)) {k : Type} [Field k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k) :
    Prop := LinearIndependent k w ∧ (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent2 I φ x

def Val (e : ℕ) (γ : ChartPolynomialFamily N n a A) {k : Type} [CommRing k] (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (c : k) : Prop := ∀ l S, eval₂ φ x (γ l S) = c * x l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det

def MinorsNonvanishing (c : ℕ) (G : J → Poly2 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), On2 (gen G) φ x →
  ∃ (ι : Fin c → J) (κ : Fin c → Fin N), eval₂ φ x (jacobianMinor G ι κ) ≠ 0

def IsLocalCompleteIntersection (c : ℕ) (G : J → Poly2 N A) : Prop := ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
  On2 (gen G) φ x → ∃ (ι : Fin c → J) (κ : Fin c → Fin N) (h : Poly2 N A), (∀ j, h * G j ∈ gen (G ∘ ι)) ∧
    eval₂ φ x (h * jacobianMinor G ι κ) ≠ 0

def IsNondegenerate3 (I : Ideal (Poly2 N A)) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : A →+* k) (l : Fin N → k),
  (∀ x, On2 I φ x → ∑ i, l i * x i = 0) → l = 0

def IsSmoothCanonical (n d a b : ℕ) (G : J → Poly2 N A) : Prop := (∀ j, (G j).IsHomogeneous d) ∧ IsLocalCompleteIntersection (N - (n + 1)) G ∧
  ∃ e γ, DeterminantChartData n a b e (gen G) γ

def IsNiceSystem (n d a b : ℕ) (G : J → Poly2 N A) : Prop := IsSmoothCanonical n d a b G ∧ IsNondegenerate3 (gen G) ∧ IsLinearlyNormal (hom_isSaturated (gen G)) ∧
  ∀ f ∈ hom_isSaturated (gen G), f.IsHomogeneous d → f ∈ Submodule.span A (Set.range G)

def jacobianDerivation3 {c : ℕ} (G : Fin c → Poly2 N A) (κ : Fin c → Fin N) (j : Fin N) (f : Poly2 N A) : Poly2 N A :=
  jacobianMinor (Fin.cons f G : Fin (c + 1) → Poly2 N A) id (Fin.cons j κ)

def rel {c : ℕ} (e : ℕ) (γ : ChartPolynomialFamily N n a A) (G : Fin c → Poly2 N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N)
    (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) : Poly2 N A :=
  X l' ^ e * (∏ t, (Matrix.of fun i j => jacobianDerivation3 G κ (μ i) (X (S' t j))).det) * γ l S -
    X l ^ e * (∏ t, (Matrix.of fun i j => jacobianDerivation3 G κ (μ i) (X (S t j))).det) * γ l' S'

def IsLocalRepresentative (G ξ : J → Poly2 N A) : Prop := ∃ (e : ℕ) (g : Fin N → Fin N → Poly2 N A), (∀ i l, (g i l).IsHomogeneous (e + 1)) ∧
  (∀ i l l', IsSaturated2 (gen G) (X l' ^ e * g i l - X l ^ e * g i l')) ∧
    ∀ j l, IsSaturated2 (gen G) (∑ i, pderiv i (G j) * g i l - X l ^ e * ξ j)

def HoldsGenerically (A : Type) [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) : Prop :=
  ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → P L φ

def homogeneousRank {L : Type} [Field L] (I : Ideal (Poly2 N L)) (k : ℕ) : ℕ :=
  Module.finrank L ↥(I.restrictScalars L ⊓ homogeneousSubmodule (Fin N) L k)

end Defs

def SaturationLaws : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (Poly2 N A)), I ≤ hom_isSaturated I ∧ hom_isSaturated (hom_isSaturated I) = hom_isSaturated I ∧
  (∀ I', I ≤ I' → hom_isSaturated I ≤ hom_isSaturated I') ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (On2 (hom_isSaturated I) φ x ↔ On2 I φ x) ∧ (On2 I φ x → tangent2 (hom_isSaturated I) φ x = tangent2 I φ x)) ∧
  (∀ f, (∀ (k : Type) [Field k] (φ : A →+* k) x, On2 I φ x → eval₂ φ x f = 0) → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ I) ∧
  (∀ n a b e γ, DeterminantChartData n a b e (hom_isSaturated I) γ ↔ DeterminantChartData n a b e I γ) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (hom_isSaturated I).map (map ψ) ≤ hom_isSaturated (I.map (map ψ)) ∧
    (∀ (k : Type) [Field k] (φ : B →+* k) x, (On2 (I.map (map ψ)) φ x ↔ On2 I (φ.comp ψ) x) ∧
      (On2 I (φ.comp ψ) x → tangent2 (I.map (map ψ)) φ x = tangent2 I (φ.comp ψ) x)) ∧
    (∀ n a b e γ, DeterminantChartData n a b e I γ → DeterminantChartData n a b e (I.map (map ψ)) fun l S => map ψ (γ l S)) ∧
    (IsNondegenerate3 I → IsNondegenerate3 (I.map (map ψ))) ∧ ∀ n d a b, importedIsModel n d a b I → importedIsModel n d a b (hom_isSaturated (I.map (map ψ))))

def GeneratorLaws : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → Poly2 N A),
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (On2 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0) ∧ (On2 (gen G) φ x →
    (∀ w, w ∈ tangent2 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0) ∧
    ∀ (n : ℕ) (w : Fin (n + 1) → Fin N → k), IsAdaptedBasis2 (gen G) φ x w → n + 1 ≤ N ∧
      (∃ (ι : Fin (N - (n + 1)) → J) (κ : _), eval₂ φ x (jacobianMinor G ι κ) ≠ 0) ∧
      ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (jacobianMinor G ι κ) = 0)) ∧
  (∀ d : J → ℕ, (∀ j, (G j).IsHomogeneous (d j)) → (∀ f ∈ gen G, ∀ k, homogeneousComponent k f ∈ gen G) ∧
    (∀ f ∈ hom_isSaturated (gen G), ∀ k, homogeneousComponent k f ∈ hom_isSaturated (gen G)) ∧ ∀ f ∈ gen G, ∀ k, f.IsHomogeneous k →
      ∃ q : J → Poly2 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ f = ∑ j, q j * G j) ∧
  (∀ d c, (∀ j, (G j).IsHomogeneous d) → ∀ (ι : Fin c → J) κ, (jacobianMinor G ι κ).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B), gen (quarterMin ψ G) = (gen G).map (map ψ) ∧
    (∀ c (ι : Fin c → J) κ, jacobianMinor (quarterMin ψ G) ι κ = map ψ (jacobianMinor G ι κ)) ∧
    (∀ c, (MinorsNonvanishing c G → MinorsNonvanishing c (quarterMin ψ G)) ∧ (IsLocalCompleteIntersection c G → IsLocalCompleteIntersection c (quarterMin ψ G))) ∧
    ∀ n d a b, IsSmoothCanonical n d a b G → IsSmoothCanonical n d a b (quarterMin ψ G)

def FieldExtensionLaws : Prop := ∀ (N : ℕ) (K L : Type) [Field K] [Field L] [Algebra K L] (I : Ideal (Poly2 N K)),
  (I.map (map (algebraMap K L))).comap (map (algebraMap K L)) = I ∧
  hom_isSaturated (I.map (map (algebraMap K L))) = (hom_isSaturated I).map (map (algebraMap K L)) ∧
  ∀ (ι κ : Type) [Fintype ι] (M : κ → ι → Poly2 N K) (g : ι → Poly2 N L) (π : L →ₗ[K] K),
    (∀ j, ∑ i, map (algebraMap K L) (M j i) * g i ∈ I.map (map (algebraMap K L))) →
      ∃ g' : ι → Poly2 N K, (∀ i α, (g' i).coeff α = π ((g i).coeff α)) ∧ ∀ j, ∑ i, M j i * g' i ∈ I

def MoveLaws : Prop := ∀ (N : ℕ) (A : Type) [CommRing A] (I : Ideal (Poly2 N A)) (g : GL (Fin N) A), move 1 I = I ∧
  (∀ f, subst g.val f ∈ move g I ↔ f ∈ I) ∧ (∀ h, move h (move g I) = move (g * h) I) ∧
  hom_isSaturated (move g I) = move g (hom_isSaturated I) ∧ (∀ (J : Type) (G : J → Poly2 N A), gen (fun j => subst g.val (G j)) = move g (gen G)) ∧
  (∀ (B : Type) [CommRing B] (ψ : A →+* B), (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ))) ∧
  (∀ (k : Type) [Field k] (φ : A →+* k) x, (On2 (move g I) φ x ↔ On2 I φ ((g.val.map φ).mulVec x)) ∧
    ∀ w, w ∈ tangent2 (move g I) φ x ↔ (g.val.map φ).mulVec w ∈ tangent2 I φ ((g.val.map φ).mulVec x)) ∧
  (IsNondegenerate3 I → IsNondegenerate3 (move g I)) ∧ (hom_isSaturated I = I → IsLinearlyNormal I → IsLinearlyNormal (move g I))

def CanonicalMoveTransfer : Prop := ∀ (N n a b : ℕ) (A : Type) [CommRing A] (I : Ideal (Poly2 N A)) (g : GL (Fin N) A),
  (∀ e γ, DeterminantChartData n a b e I γ → ∃ e' γ', DeterminantChartData n a b e' (move g I) γ' ∧
    ∀ (k : Type) [Field k] (φ : A →+* k) x (w : Fin (n + 1) → Fin N → k) c,
      Val e γ φ ((g.val.map φ).mulVec x) (fun i => (g.val.map φ).mulVec (w i)) c → Val e' γ' φ x w c) ∧
  ∀ d, importedIsModel n d a b I → importedIsModel n d a b (move g I)

def SmoothMoveInvariance : Prop := ∀ (N c : ℕ) (A J J' : Type) [CommRing A] [Fintype J] [Fintype J'] (G : J → Poly2 N A)
  (G' : J' → Poly2 N A) (g : GL (Fin N) A), gen G' = move g (gen G) →
    (MinorsNonvanishing c G → MinorsNonvanishing c G') ∧ (IsLocalCompleteIntersection c G → IsLocalCompleteIntersection c G')

def JacobianDerivationLaws : Prop := ∀ (N c : ℕ) (A : Type) [CommRing A] (G : Fin c → Poly2 N A) (κ : Fin c → Fin N) (j : Fin N),
  (∀ f, jacobianDerivation3 G κ j f = ∑ i, pderiv i f * jacobianDerivation3 G κ j (X i)) ∧ (∀ i, jacobianDerivation3 G κ j (G i) = 0) ∧
  (∀ i, i ∉ Set.range κ → jacobianDerivation3 G κ j (X i) = if i = j then jacobianMinor G id κ else 0) ∧
  (∀ d, (∀ i, (G i).IsHomogeneous d) → ∀ i, (jacobianDerivation3 G κ j (X i)).IsHomogeneous (c * (d - 1))) ∧
  ∀ (B : Type) [CommRing B] (ψ : A →+* B) f, jacobianDerivation3 (quarterMin ψ G) κ j (map ψ f) = map ψ (jacobianDerivation3 G κ j f)

def LocalAlgebraicityStatement : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → Poly2 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (jacobianMinor G id κ) ≠ 0 →
  (∀ (f : Poly2 N k) (r : ℕ), ∃ q : Poly2 N k, (∀ α ∈ q.support, α.degree < r ∧ ∀ i, α (κ i) = 0) ∧
    f - aeval (fun i => X i - C (x i)) q ∈ gen G ⊔ RingHom.ker (eval x) ^ r) ∧
  ∀ (I : Ideal (Poly2 N k)) f, (∀ r : ℕ, f ∈ I ⊔ RingHom.ker (eval x) ^ r) → ∃ h, eval x h ≠ 0 ∧ h * f ∈ I

def LocalPrimeComponent : Prop := ∀ (N c : ℕ) (k : Type) [Field k] (G : Fin c → Poly2 N k) (κ : Fin c → Fin N) (x : Fin N → k),
  (∀ i, eval x (G i) = 0) → eval x (jacobianMinor G id κ) ≠ 0 →
    ∃ P : Ideal (Poly2 N k), P.IsPrime ∧ ∀ f, f ∈ P ↔ ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G

def NullstellensatzSaturation : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [Fintype J] (G : J → Poly2 N k), IsLocalCompleteIntersection c G → ∀ f,
  (∀ (K : Type) [Field K] [IsAlgClosed K] (φ : k →+* K), (∀ x, On2 (gen G) φ x → eval₂ φ x f = 0) → IsSaturated2 (gen G) f)

def CompleteIntersectionCriterion : Prop := ∀ (N c : ℕ) (k J : Type) [Field k] [CharZero k] [Fintype J] (G : J → Poly2 N k), MinorsNonvanishing c G →
  (∀ (ι : Fin (c + 1) → J) κ, IsSaturated2 (gen G) (jacobianMinor G ι κ)) → IsLocalCompleteIntersection c G

def CanonicalCriterion : Prop := ∀ (N n a b e : ℕ) (A J : Type) [CommRing A] [Fintype J] (G : J → Poly2 N A) (γ : ChartPolynomialFamily N n a A),
  IsLocalCompleteIntersection (N - (n + 1)) G → n + 1 ≤ N → (∀ l S, (γ l S).IsHomogeneous (e + a * (n + 1) + b)) →
    (DeterminantChartData n a b e (gen G) γ ↔ ∀ (k : Type) [Field k] (φ : A →+* k) x, On2 (gen G) φ x →
      (∃ l S, eval₂ φ x (γ l S) ≠ 0) ∧
        ∀ (ι : Fin (N - (n + 1)) → J) κ μ l l' S S', eval₂ φ x (rel e γ (G ∘ ι) κ μ l l' S S') = 0)

def ProjectiveNullstellensatz : Prop := ∀ (N : ℕ) (A J L : Type) [CommRing A] [Fintype J] [Field L] (G : J → Poly2 N A) (d : J → ℕ)
  (φ : A →+* L), (∀ j, (G j).IsHomogeneous (d j)) → (∀ (k : Type) [Field k] (ψ : L →+* k) x, ¬ On2 (gen G) (ψ.comp φ) x) →
    ∃ (u : A) (e : ℕ), φ u ≠ 0 ∧ ∀ l : Fin N, (C u : Poly2 N A) * (X l : Poly2 N A) ^ e ∈ gen G

def GenericSyzygyBasis : Prop := ∀ (N : ℕ) (A J ι κ : Type) [CommRing A] [IsDomain A] [Fintype J] [Fintype ι] [Fintype κ]
  (G : J → Poly2 N A) (d : J → ℕ) (M : κ → ι → Poly2 N A) (r : ι → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
  ∃ (q : ℕ) (z : Fin q → ι → Poly2 N A), (∀ t, (∀ i, (z t i).IsHomogeneous (r i)) ∧ ∀ j, ∑ i, M j i * z t i ∈ gen G) ∧
    HoldsGenerically A fun L _ φ => ∀ g : ι → Poly2 N L, (∀ i, (g i).IsHomogeneous (r i)) →
      (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (quarterMin φ G)) → ∃ c : Fin q → L, ∀ i, g i = ∑ t, C (c t) * map φ (z t i)

def GridBoundary : Prop := ∀ (N : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  [Fintype J] (G : J → Poly2 N A) (d : J → ℕ), (∀ j, (G j).IsHomogeneous (d j)) →
    HoldsGenerically A fun _ _ φ => ∀ k, homogeneousRank (gen (quarterMin φ G)) k = homogeneousRank (gen (quarterMin (algebraMap A E) G)) k

def LinearFormNonZeroDivisor : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → Poly2 N E) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ (l : Fin N → ℤ) (e : ℕ), ∀ k ≥ e, ∀ f : Poly2 N E, f.IsHomogeneous k →
    (∑ i, C (l i : E) * X i) * f ∈ gen G → f ∈ gen G

def IsRegularFrom {N : ℕ} {L : Type} [Field L] (e₀ : ℕ) (I : Ideal (Poly2 N L)) : Prop := ∀ k ≥ e₀,
  (∀ f : Poly2 N L, f.IsHomogeneous k → IsSaturated2 I f → f ∈ I) ∧ ∀ (e : ℕ) (g : Fin N → Poly2 N L),
    (∀ l, (g l).IsHomogeneous (e + k)) → (∀ l l', IsSaturated2 I (X l' ^ e * g l - X l ^ e * g l')) →
      ∃ f : Poly2 N L, f.IsHomogeneous k ∧ ∀ l, IsSaturated2 I (g l - X l ^ e * f)

def RegularityCriterion : Prop := ∀ (N e : ℕ) (L : Type) [Field L] (I : Ideal (Poly2 N L)) (l l' : Poly2 N L), l.IsHomogeneous 1 →
  l'.IsHomogeneous 1 → (∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) →
  (∀ k ≥ e, ∀ f : Poly2 N L, f.IsHomogeneous k → (l * f ∈ I → f ∈ I) ∧
    (l' * f ∈ I ⊔ Ideal.span {l} → f ∈ I ⊔ Ideal.span {l})) → IsRegularFrom e I

def weightedSimplex : Prop := ∀ (N : ℕ) (A J : Type) [CommRing A] [IsDomain A] [CharZero A] [Fintype J] (G : J → Poly2 N A) (d : J → ℕ),
  (∀ j, (G j).IsHomogeneous (d j)) → ∃ e₀, HoldsGenerically A fun _ _ φ => IsRegularFrom e₀ (gen (quarterMin φ G))

def GenericSmoothLift : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → Poly2 N A), (∀ j, (G j).IsHomogeneous d) →
    HoldsGenerically A fun _ _ φ => IsSmoothCanonical n d a b (quarterMin φ G) → IsSmoothCanonical n d a b (quarterMin (algebraMap A E) G)

def GenericLciLift : Prop := ∀ (N c d : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → Poly2 N A), (∀ j, (G j).IsHomogeneous d) →
    HoldsGenerically A fun _ _ φ => IsLocalCompleteIntersection c (quarterMin φ G) → IsLocalCompleteIntersection c (quarterMin (algebraMap A E) G)

def GenericNiceLift : Prop := ∀ (N n d a b : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [CharZero A] [Field E] [Algebra A E]
  [IsFractionRing A E] [Fintype J] (G : J → Poly2 N A), (∀ j, (G j).IsHomogeneous d) →
    HoldsGenerically A fun _ _ φ => IsNiceSystem n d a b (quarterMin φ G) → IsNiceSystem n d a b (quarterMin (algebraMap A E) G)

def NiceInvariance : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [Fintype J] (G : J → Poly2 N K), IsNiceSystem n d a b G →
  (∀ (L : Type) [Field L] (φ : K →+* L), IsNiceSystem n d a b (quarterMin φ G)) ∧ ∀ (G' : J → Poly2 N K) (g : GL (Fin N) K),
    Submodule.span K (Set.range G') = Submodule.span K (Set.range fun j => subst g.val (G j)) → IsNiceSystem n d a b G'

def SmoothSpreadsOut : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → Poly2 N E), IsSmoothCanonical n d a b G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → Poly2 N A), Function.Injective ι →
    T ⊆ Set.range ι → quarterMin ι G = G₀ → IsSmoothCanonical n d a b G

def NondegenerateSpreadsOut : Prop := ∀ (N : ℕ) (E J : Type) [Field E] [Fintype J] (G₀ : J → Poly2 N E), IsNondegenerate3 (gen G₀) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → Poly2 N A), Function.Injective ι →
    T ⊆ Set.range ι → quarterMin ι G = G₀ → IsNondegenerate3 (gen G)

def IndependenceSpreads : Prop := ∀ (N d p : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G₀ : J → Poly2 N E)
  (basisPolys : Fin p → J → Poly2 N E), (∀ j, (G₀ j).IsHomogeneous d ∧ ∀ i, (basisPolys i j).IsHomogeneous d) →
  (∀ v : Fin p → E, IsLocalRepresentative G₀ (∑ i, v i • basisPolys i) → v = 0) →
  ∃ T : Set E, T.Finite ∧ ∀ (A : Type) [CommRing A] (ι : A →+* E) (G : J → Poly2 N A) (ξ : Fin p → J → Poly2 N A),
    Function.Injective ι → T ⊆ Set.range ι → quarterMin ι G = G₀ → (∀ i, quarterMin ι (ξ i) = basisPolys i) →
      ∀ (L : Type) [Field L] (φ : A →+* L) (v : Fin p → L), IsLocalRepresentative (quarterMin φ G) (∑ i, v i • quarterMin φ (ξ i)) → v = 0

def NiceGeneratorsOfIdeal : Prop := ∀ (N n d a b : ℕ) (K J : Type) [Field K] [CharZero K] [Fintype J] (I : Ideal (Poly2 N K))
  (G : J → Poly2 N K), importedIsModel n d a b I → IsLinearlyNormal I →
  (∀ f, f ∈ Submodule.span K (Set.range G) ↔ f ∈ I ∧ f.IsHomogeneous d) → IsNiceSystem n d a b G ∧ hom_isSaturated (gen G) = I

def ComplexChart : Prop := ∀ (N c : ℕ) (G : Fin c → ComplexPolynomial N) (κ : Fin c → Fin N) (x : Fin N → ℂ), (∀ i, eval x (G i) = 0) →
  eval x (jacobianMinor G id κ) ≠ 0 → ∃ σ : (Fin N → ℂ) → Fin N → ℂ, AnalyticAt ℂ σ x ∧ ∀ᶠ y in 𝓝 x,
    (∀ i, eval (σ y) (G i) = 0) ∧ (∀ i, i ∉ Set.range κ → σ y i = y i) ∧ ((∀ i, eval y (G i) = 0) → σ y = y)

def AnalyticToAlgebraicDivision : Prop := ∀ (N c : ℕ) (G : Fin c → ComplexPolynomial N) (κ : Fin c → Fin N) (x : Fin N → ℂ) (f g : ComplexPolynomial N)
  (y : (Fin N → ℂ) → ℂ), (∀ i, eval x (G i) = 0) → eval x (jacobianMinor G id κ) ≠ 0 → AnalyticAt ℂ y x →
  (∀ᶠ z in 𝓝 x, (∀ i, eval z (G i) = 0) → eval z f = eval z g * y z) →
    ∃ u f' : ComplexPolynomial N, eval x u ≠ 0 ∧ u * f - f' * g ∈ gen G

def PolynomialGrowthRationality : Prop := ∀ (N : ℕ) (P : Ideal (ComplexPolynomial N)) (u : ComplexPolynomial N) (y : (Fin N → ℂ) → ℂ) (B : ℝ) (k : ℕ), P.IsPrime →
  u ∉ P → IsLocallyAnalyticOn {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0} y →
  (∀ x, (∀ f ∈ P, eval x f = 0) → eval x u ≠ 0 → ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) →
    ∃ f g : ComplexPolynomial N, g ∉ P ∧ ∀ x, (∀ f ∈ P, eval x f = 0) → eval x f = eval x g * y x

def LocalRationalityOnCone : Prop := ∀ (N c k : ℕ) (J : Type) [Fintype J] (G : J → ComplexPolynomial N) (y : (Fin N → ℂ) → ℂ) (B : ℝ),
  IsLocalCompleteIntersection c G → IsLocallyAnalyticOn (vanishingLocus2 G) y → (∀ x ∈ vanishingLocus2 G, ‖y x‖ ≤ B * (1 + ‖x‖) ^ k) → ∀ x ∈ vanishingLocus2 G,
    ∃ u f : ComplexPolynomial N, eval x u ≠ 0 ∧ ∀ z ∈ vanishingLocus2 G, eval z f = eval z u * y z

def AnalyticFieldGivesTransfer : Prop := ∀ (N c d : ℕ) (J : Type) [Fintype J] (G ξ : J → ComplexPolynomial N) (Y : Fin N → (Fin N → ℂ) → ℂ),
  (∀ j, (G j).IsHomogeneous d) → IsLocalCompleteIntersection c G → (∀ i, IsLocallyAnalyticOn (vanishingLocus2 G) (Y i)) →
  (∀ x ∈ vanishingLocus2 G, (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
    ∀ j, ∑ i, eval x (pderiv i (G j)) * Y i x = eval x (ξ j)) → IsLocalRepresentative G ξ

end ProjectiveVarieties2
