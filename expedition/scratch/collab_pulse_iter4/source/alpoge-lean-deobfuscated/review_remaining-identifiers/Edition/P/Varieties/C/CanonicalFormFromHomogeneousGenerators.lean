/- Reading edition
Combines homogeneous component, coordinate selection and saturation lemmas to produce
canonical data for a prime ideal pulled back along a valuation subring inclusion.
-/

import P.Varieties.V.ValuationModelsOfProjectiveForms

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.D.CanonicalFormConstruction
open MvPolynomial
variable {N n d a b : ℕ} {K : Type} [Field K]

theorem homogeneousComponent_mul_homogeneous4 {G : Poly2 N K} (h : G.IsHomogeneous d) (n : ℕ) (q : Poly2 N K) :
    homogeneousComponent (n + d) (q * G) = homogeneousComponent n q * G := by
  induction q using MvPolynomial.induction_on' with
  | monomial s a =>
    have m := isHomogeneous_monomial (d := s) a rfl
    rw [homogeneousComponent_of_mem (m.mul h), homogeneousComponent_of_mem m]
    simp only [add_left_inj, ite_mul, zero_mul]
  | add p q a b => rw [add_mul, map_add, map_add, a, b, add_mul]

theorem exists_injective_avoiding_range (h : n + 1 ≤ N) (κ : Fin (N - (n + 1)) → Fin N) : ∃ μ : Fin (n + 1) → Fin N, μ.Injective ∧ ∀ i, μ i ∉ Set.range κ := by
  classical
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ {i // ¬ i ∈ Set.range κ}) := Function.Embedding.nonempty_of_card_le (by
    have := Fintype.card_range_le κ
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_fin] at this ⊢
    refine Nat.le_sub_of_add_le ((Nat.add_le_add_left (le_trans (le_of_eq ?_) this) _).trans (by omega))
    exact Fintype.card_congr (Equiv.refl _))
  exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩

section
variable {O : ValuationSubring K} {I : Ideal (Poly2 N K)} {P : Ideal (Poly2 N O)} {E : ℕ} (p0 : P.IsPrime) (hComapLe3 : I.comap (map O.subtype) ≤ P)
  (pm : ∀ c : O, O.valuation c < 1 → C c ∈ P) (hHomogNotMem : ∀ (f : Poly2 N K) (m : ℕ), E ≤ m → f.IsHomogeneous m → f ∉ I →
    ∃ (c : K) (f₀ : Poly2 N O), f₀.IsHomogeneous m ∧ f₀ ∉ P ∧ f - C c * map O.subtype f₀ ∈ I)
include p0 hComapLe3 pm hHomogNotMem

theorem exists_mul_sub_mem_of_mem_sup (hI : ∀ f ∈ I, ∀ k, homogeneousComponent k f ∈ I) {t u : Poly2 N O} {T M : ℕ} (ht : t.IsHomogeneous T)
    (hu : u.IsHomogeneous M) (hUnit2 : u ∉ P) (h : map O.subtype t ∈ I ⊔ Ideal.span {map O.subtype u}) (l : Fin N) :
    ∃ v, X l ^ (E + M) * t - v * u ∈ I.comap (map O.subtype) := by
  obtain ⟨j, hjMem4, _, hw, s⟩ := Submodule.mem_sup.1 h
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hw
  have k := hI _ (I.mul_mem_left (X l ^ (E + M)) hjMem4) (E + T + M)
  rw [eq_sub_of_add_eq s, mul_sub, ← mul_assoc, map_sub, homogeneousComponent_mul_homogeneous4 (hu.map _),
    homogeneousComponent_of_mem ((isHomogeneous_X_pow l (E + M)).mul (ht.map _)), ite_eq_left (by omega)] at k
  have hHomog := homogeneousComponent_isHomogeneous (E + T) (X l ^ (E + M) * w)
  generalize homogeneousComponent (E + T) (X l ^ (E + M) * w) = v at k hHomog
  simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X]
  by_cases hvMem14 : v ∈ I
  · exact ⟨0, by simpa using I.add_mem k (I.mul_mem_right (map O.subtype u) hvMem14)⟩
  obtain ⟨c, v₀, -, v1, v2⟩ := hHomogNotMem v _ le_self_add hHomog hvMem14
  have k := I.add_mem k (I.mul_mem_right (map O.subtype u) v2)
  rw [sub_mul, sub_add_sub_cancel] at k
  by_cases hNotMem60 : c ∈ O
  · exact ⟨C ⟨c, hNotMem60⟩ * v₀, by rwa [map_mul, map_C]⟩
  have c1 : O.valuation c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun q => hNotMem60 ((O.valuation_le_one_iff c).1 q))
  have c2 : C c⁻¹ * C c = (1 : Poly2 N K) := by rw [← C_mul, inv_mul_cancel₀ fun z : c = 0 => hNotMem60 (z ▸ O.zero_mem), C_1]
  lift c⁻¹ to O using (O.valuation_le_one_iff _).1 c1.le with c'
  have := P.sub_mem (P.mul_mem_right (X l ^ (E + M) * t) (pm c' c1)) (hComapLe3 (show C c' * (X l ^ (E + M) * t) - v₀ * u ∈ _ by
    simp only [Ideal.mem_comap, map_sub, map_mul, map_pow, map_X, map_C, O.subtype_apply]
    convert I.mul_mem_left (C (c' : K)) k using 1
    linear_combination (map O.subtype v₀ * map O.subtype u) * c2))
  rw [sub_sub_cancel] at this
  exact ((p0.mem_or_mem this).elim v1 hUnit2).elim

theorem exists_canonical_comap_valuationSubring (hGraded13 : SaturationLaws) (gb : GeneratorLaws) (cr : JacobianDerivationLaws) (ci : CanonicalCriterion) (cl : IdealBaseChangeCompat) (m : importedIsModel n d a b I)
    (pr : I.IsPrime ∧ hom_isSaturated I = I ∧ ∀ l, X l ∉ I) (hXNotMem : ∀ l, X l ∉ P) {q : ℕ} (G : Fin q → Poly2 N O) (hG : ∀ j, (G j).IsHomogeneous d)
    (nN : n + 1 ≤ N) (hSatEq : hom_isSaturated (gen G) = I.comap (map O.subtype)) (rk : MinorsNonvanishing (N - (n + 1)) G)
    (hRankSpec : ∀ (k : Type) [Field k] (φ : O →+* k), IsLocalCompleteIntersection (N - (n + 1)) (quarterMin φ G))
    (hRelEval : ∀ (k : Type) [Field k] (φ : O →+* k) e (γ : ChartPolynomialFamily N n a O) (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S',
      map φ (rel e γ (G ∘ ι) κ μ l l' S S') = rel e (fun l S => map φ (γ l S)) (quarterMin φ G ∘ ι) κ μ l l' S S')
    (sp : ∀ (k : Type) [Field k] (φ : O →+* k) (x : Fin N → k), x ≠ 0 → ∃ (k' : Type) (_ : Field k') (φ' : O →+* k') (x' : Fin N → k'),
      x' ≠ 0 ∧ (On2 (I.comap (map O.subtype)) φ' x' → On2 P φ' x') ∧ ∀ (f : Poly2 N O) (m : ℕ), f.IsHomogeneous m → eval₂ φ x f = 0 →
        eval₂ φ' x' f = 0) : ∃ e γ, DeterminantChartData n a b e (I.comap (map O.subtype)) γ := by
  classical
  have can := fun hI t u T M => exists_mul_sub_mem_of_mem_sup p0 hComapLe3 pm hHomogNotMem hI (t := t) (u := u) (T := T) (M := M)
  generalize hIndexJ : I.comap (map O.subtype) = J at hSatEq sp hComapLe3 can ⊢
  replace hIndexJ := hIndexJ.symm
  obtain ⟨hPrime, hIdeal, hXNotMem2⟩ := pr
  obtain ⟨e₀, γ₀, c1⟩ := m.canonical
  have hMapEq : J.map (map O.subtype) = I := hIndexJ ▸ (cl N K K O O (RingHom.id _) I fun _ => rfl).1
  have hSatEq2 : hom_isSaturated (gen (quarterMin O.subtype G)) = I := by
    rw [((gb N O _ G).2.2.2 K O.subtype).1]
    refine le_antisymm (((hGraded13 N K _).2.2.1 I ((Ideal.map_mono ((hGraded13 N O _).1.trans hSatEq.le)).trans hMapEq.le)).trans hIdeal.le) ?_
    rw [← hMapEq, ← hSatEq]
    exact ((hGraded13 N O _).2.2.2.2.2.2 K O.subtype).1
  have pt := (ci N n a b e₀ K _ _ _ (hRankSpec K O.subtype) nN c1.1).1 (((hGraded13 N K _).2.2.2.2.2.1 n a b e₀ _).1 (hSatEq2 ▸ c1))
  have r1 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel e₀ γ₀ (quarterMin O.subtype G ∘ ι) κ μ l l' S S' ∈ I := fun ι κ μ l l' S S' => by
    obtain ⟨r, h⟩ := (hGraded13 N K (gen (quarterMin O.subtype G))).2.2.2.2.1 _ (fun k _ φ x o => (pt k φ x o).2 ι κ μ l l' S S') l
    exact (hPrime.mem_or_mem (hPrime.mem_of_pow_mem r (((hGraded13 N K _).1.trans hSatEq2.le) h))).resolve_left (hXNotMem2 l)
  have hNonvanish : ∀ (k : Type) [Field k] (ψ : K →+* k) x, On2 I ψ x → ∃ l S, x l ≠ 0 ∧ eval₂ ψ x (γ₀ l S) ≠ 0 := fun k _ ψ x hOn => by
    obtain ⟨l', S, ne⟩ := (pt k ψ x (((hGraded13 N K _).2.2.2.1 k ψ x).1.1 (hSatEq2 ▸ hOn))).1
    obtain ⟨w, c, -, -, c0, v⟩ := c1.2 k ψ x hOn.1 hOn.2
    obtain ⟨l, xl⟩ := Function.ne_iff.1 hOn.1
    rw [v] at ne
    exact ⟨l, S, xl, (v l S).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ xl)) (right_ne_zero_of_mul ne))⟩
  have ex : (Finset.univ.filter fun p : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ₀ p.1 p.2 ∉ I).Nonempty := by_contra fun no => by
    obtain ⟨r, h⟩ := (hGraded13 N K I).2.2.2.2.1 1 (fun k _ φ x o => by_contra fun _ => by
      obtain ⟨l, S, -, ne⟩ := hNonvanish k φ x o
      exact no ⟨(l, S), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z => ne (o.2 _ z)⟩⟩) ⟨0, by omega⟩
    exact hXNotMem2 _ (mul_one (X _ : Poly2 N K) ▸ hPrime.mem_of_pow_mem r h)
  have hMulNotMem : ∀ l f, f ∉ I → X l ^ E * f ∉ I := fun l f h z => (hPrime.mem_or_mem z).elim (fun z => hXNotMem2 l (hPrime.mem_of_pow_mem _ z)) h
  choose! c f₀ f1 f2 hSupport40 using fun (p : Fin N × (Fin a → Fin (n + 1) → Fin N)) h =>
    hHomogNotMem _ _ le_self_add ((isHomogeneous_X_pow p.1 E).mul (c1.1 p.1 p.2)) (hMulNotMem p.1 _ h)
  obtain ⟨p₀, m₀, hMaxVal⟩ := Finset.exists_max_image _ (fun p => O.valuation (c p)) ex
  replace m₀ := (Finset.mem_filter.1 m₀).2
  have c0 : c p₀ ≠ 0 := fun z => hMulNotMem p₀.1 _ m₀ (by simpa [z] using hSupport40 p₀ m₀)
  have mk : ∀ l S, ∃ g : Poly2 N O, g.IsHomogeneous (E + e₀ + a * (n + 1) + b) ∧ X l ^ E * γ₀ l S - C (c p₀) * map O.subtype g ∈ I ∧
      ((l, S) = p₀ → g ∉ P) := fun l S => by
    by_cases h : γ₀ l S ∈ I
    · exact ⟨0, isHomogeneous_zero _ _ _, by rw [map_zero, mul_zero, sub_zero]; exact I.mul_mem_left _ h, fun z => (m₀ (z ▸ h)).elim⟩
    obtain ⟨t, htEq⟩ := (O.valuation_le_iff _ _).1 (hMaxVal (l, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    refine ⟨C t * f₀ (l, S), ?_, ?_, fun z k => ?_⟩
    · simpa only [add_assoc] using (f1 (l, S) h).C_mul t
    · rw [map_mul, map_C, ← mul_assoc, ← C_mul, mul_comm (c p₀), O.subtype_apply, htEq]
      exact hSupport40 (l, S) h
    · rw [z] at htEq
      rw [show t = 1 from Subtype.ext ((mul_eq_right₀ c0).1 htEq), map_one, one_mul] at k
      exact f2 (l, S) h k
  choose γ hGammaMem13 hGammaRel hGammaSelf using mk
  have r2 : ∀ (ι : Fin (N - (n + 1)) → Fin q) κ μ l l' S S', rel (E + e₀) γ (G ∘ ι) κ μ l l' S S' ∈ J := fun ι κ μ l l' S S' => by
    rw [hIndexJ, Ideal.mem_comap, hRelEval, ← I.unit_mul_mem_iff_mem (c0.isUnit.map C)]
    have := r1 ι κ μ l l' S S'
    unfold rel at this ⊢
    generalize ∏ t, (Matrix.of fun i j => jacobianDerivation3 (quarterMin O.subtype G ∘ ι) κ (μ i) (X (S' t j))).det = D' at this ⊢
    generalize ∏ t, (Matrix.of fun i j => jacobianDerivation3 (quarterMin O.subtype G ∘ ι) κ (μ i) (X (S t j))).det = D at this ⊢
    convert I.add_mem (I.sub_mem (I.mul_mem_left (X l ^ E * X l' ^ E) this) (I.mul_mem_left (X l' ^ (E + e₀) * D') (hGammaRel l S)))
      (I.mul_mem_left (X l ^ (E + e₀) * D) (hGammaRel l' S')) using 1
    ring
  have g2 : ∀ (k : Type) [Field k] (ψ : K →+* k) x, On2 I ψ x → ∃ l S, eval₂ (ψ.comp O.subtype) x (γ l S) ≠ 0 := fun F _ ψ x o => by
    obtain ⟨l, S, xl, ne⟩ := hNonvanish F ψ x o
    refine ⟨l, S, fun z => ?_⟩
    have := o.2 _ (hGammaRel l S)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_map, z, mul_zero, sub_zero, eval₂_pow, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) ne this
  have nz : ∀ (k : Type) [Field k] (φ : O →+* k) x, On2 (gen G) φ x → ∃ l S, eval₂ φ x (γ l S) ≠ 0 := fun F _ φ' x' hOn2 => by
    by_contra no
    obtain ⟨F, _, φ, x, x0, hSpec, z⟩ := sp F φ' x' hOn2.1
    replace hOn2 := ((gb N O _ G).1 F φ x).1.2 ⟨x0, fun j => z _ _ (hG j) (hOn2.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩
    have o : On2 J φ x := hSatEq ▸ ((hGraded13 N O _).2.2.2.1 F φ x).1.2 hOn2
    replace hSpec := hSpec o
    obtain ⟨ι, κ, ne⟩ := rk F φ x hOn2
    obtain ⟨μ, μ1, μ2⟩ := exists_injective_avoiding_range nN κ
    obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
    replace xl : x l ≠ 0 := xl
    have hCombMem : ∀ l' S', ∃ D, X l ^ (E + e₀) * (jacobianMinor G ι κ ^ (n + 1)) ^ a * γ l' S' - D * γ l (fun _ => μ) ∈ J := fun l' S' => ⟨_, by
      have := r2 ι κ μ l' l S' fun _ => μ
      have dg : (Matrix.of fun i j => jacobianDerivation3 (G ∘ ι) κ (μ i) (X (μ j))) = Matrix.diagonal fun _ => jacobianMinor G ι κ := Matrix.ext fun i j => by
        rw [Matrix.of_apply, (cr N _ O _ κ _).2.2.1 _ (μ2 j), Matrix.diagonal_apply]
        exact if_congr (μ1.eq_iff.trans eq_comm) rfl rfl
      unfold rel at this
      rwa [Finset.prod_const, dg, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at this⟩
    have u0 : eval₂ φ x (γ l fun _ => μ) = 0 := z _ _ (hGammaMem13 _ _) (by_contra fun c => no ⟨_, _, c⟩)
    have u1 := hGammaMem13 l fun _ => μ
    generalize γ l (fun _ => μ) = u at hCombMem u0 u1
    have hu : u ∉ P := fun c => by
      obtain ⟨D, r⟩ := hCombMem p₀.1 p₀.2
      have := add_mem (hComapLe3 r) (Ideal.mul_mem_left _ D c)
      rw [sub_add_cancel] at this
      exact (p0.mem_or_mem this).elim (fun c => (p0.mem_or_mem c).elim (fun c => hXNotMem l (p0.mem_of_pow_mem _ c))
        fun c => ne (hSpec.2 _ (p0.mem_of_pow_mem _ (p0.mem_of_pow_mem _ c)))) (hGammaSelf _ _ rfl)
    obtain ⟨r, hr⟩ := (hGraded13 N K (I ⊔ Ideal.span {map O.subtype u})).2.2.2.2.1 (map O.subtype (X l * jacobianMinor G ι κ))
      (fun F' _ ψ y o' => by_contra fun c => by
        rw [eval₂_map, eval₂_mul, eval₂_X] at c
        obtain ⟨l', S', ne'⟩ := g2 F' ψ y ⟨o'.1, fun f h => o'.2 f (Ideal.mem_sup_left h)⟩
        obtain ⟨D, r⟩ := hCombMem l' S'
        have := o'.2 _ (Ideal.mem_sup_left (Ideal.mem_comap.1 (hIndexJ.le r)))
        have hMem := o'.2 _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
        rw [eval₂_map] at this hMem
        rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_mul, hMem, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_pow, eval₂_X] at this
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul c))
          (pow_ne_zero _ (pow_ne_zero _ (right_ne_zero_of_mul c)))) ne' this) l
    obtain ⟨v, t⟩ := can (hSatEq2 ▸ ((gb N K _ _).2.1 _ fun j => (hG j).map O.subtype).2.1) _ u _ _
      (((isHomogeneous_X _ l).mul ((isHomogeneous_X _ l).mul ((gb N O _ G).2.2.1 d _ hG ι κ))).pow r) u1 hu
      (by rwa [map_pow, map_mul, map_X]) l
    have := o.2 _ t
    rw [eval₂_sub, eval₂_mul, eval₂_mul, u0, mul_zero, sub_zero, eval₂_pow, eval₂_pow, eval₂_mul, eval₂_mul, eval₂_X] at this
    exact mul_ne_zero (pow_ne_zero _ xl) (pow_ne_zero _ (mul_ne_zero xl (mul_ne_zero xl ne))) this
  refine ⟨E + e₀, γ, hSatEq ▸ ((hGraded13 N O _).2.2.2.2.2.1 n a b _ γ).2 ⟨hGammaMem13, fun k _ φ x x0 h => ?_⟩⟩
  have hGen := ((hGraded13 N O (gen G)).2.2.2.2.2.2 k φ).2.1
  rw [← ((gb N O _ G).2.2.2 k φ).1] at hGen
  obtain ⟨w, s, hWidthBound, hGeodesic, hTernary, hScaleLe⟩ := ((ci N n a b _ k _ _ _ (hRankSpec k φ) nN fun l S => (hGammaMem13 l S).map φ).2 fun F _ ψ y o => by
    have o := (hGen F ψ y).1.1 o
    simp only [← hRelEval, eval₂_map]
    exact ⟨nz F _ y o, fun ι κ μ l l' S S' => (((hGraded13 N O _).2.2.2.1 F _ y).1.2 o).2 _ (hSatEq.ge (r2 ι κ μ l l' S S'))⟩).2 k (RingHom.id k) x x0
      ((hGen k (RingHom.id k) x).1.2 ⟨x0, h⟩).2
  exact ⟨w, s, hWidthBound, hGeodesic.trans ((hGen k (RingHom.id k) x).2 ⟨x0, h⟩), hTernary, fun l S => (eval₂_map φ x (RingHom.id k) _).symm.trans (hScaleLe l S)⟩
end

end ProjectiveVarieties2.D.CanonicalFormConstruction
