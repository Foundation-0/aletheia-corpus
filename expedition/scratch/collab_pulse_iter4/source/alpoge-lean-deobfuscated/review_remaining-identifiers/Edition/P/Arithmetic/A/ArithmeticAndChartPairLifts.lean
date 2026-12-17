/- Reading edition
Constructs bounded coefficient sets sufficient to lift arithmetic data and chart pair
tables along ring homomorphisms with controlled polynomial size.
-/

module
public import P.Arithmetic.S.ScaledChartAndLineClassLifts

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {S : Type} [CommRing S] {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup} {ψ φ : Type} [Finite ψ] [Finite φ]
include hG

theorem RationalEquationData.PolynomialSizeBound.exists_small_lifting_set {t : RationalEquationData S} (ht : t.PolynomialSizeBound (trivialSize S) (G^[i] b)) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 20] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* S), ν.HasSmallLifts ρ Z →
        ∃ t₀ : RationalEquationData R, t₀.filtrationRingMap ρ = t ∧ t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  refine ⟨bivariateCoeffSet t.num ∪ bivariateCoeffSet t.den ∪ bivariateCoeffSet t.leftPoly3 ∪ bivariateCoeffSet t.rightPoly3 ∪
    coeffRange t.n ∪ coeffRange t.poly8 ∪ coeffRange t.a ∪ bivariateCoeffSet t.χ ∪ {t.lcInv}, ?_, fun R _ ν ρ h => ?_⟩
  · have hu {j : ℕ} {Z W : Set S} (hDataZ : Z.encard ≤ (G^[j] b : ℕ)) (hW : W.encard ≤ (G^[i + 5] b : ℕ))
        (hj : i + 5 ≤ j) : (Z ∪ W).encard ≤ (G^[j + 1] b : ℕ) :=
      hG.encard_union_le_iterate hDataZ (hG.encard_le_iterate_mono hW hj)
    have h₂ {q : S[X][Y]} (hq : (trivialSize S).bivariatePolySize.size q ≤ G^[i] b) :
        (bivariateCoeffSet q).encard ≤ (G^[i + 5] b : ℕ) := (trivialSize S).encard_bivariateCoeffSet_le_iterate hG hq
    have h₁ {q : S[X]} (hq : (trivialSize S).doubleCoverPoly.size q ≤ G^[i] b) :
        (coeffRange q).encard ≤ (G^[i + 5] b : ℕ) := hG.encard_le_iterate_mono ((trivialSize S).encard_coeffs_le_iterate hG hq) (by omega)
    have hl : ({t.lcInv} : Set S).encard ≤ (G^[i + 5] b : ℕ) :=
      hG.encard_le_iterate_mono (hG.encard_singleton_le_iterate (i := i) t.lcInv) (by omega)
    exact hG.encard_le_iterate_mono (hu (hu (hu (hu (hu (hu (hu (hu (h₂ ht.num) (h₂ ht.den) le_rfl) (h₂ ht.leftPoly3)
      (by omega)) (h₂ ht.rightPoly3) (by omega)) (h₁ ht.poly) (by omega)) (h₁ ht.poly8) (by omega))
      (h₁ ht.inverse) (by omega)) (h₂ ht.eqn) (by omega)) hl (by omega)) (by omega)
  · obtain ⟨num, hnum, hNum⟩ := (h.mono fun x hx => by simp [hx]).exists_renaming_transport hG ht.num
    obtain ⟨den, hden, hDen⟩ := (h.mono fun x hx => by simp [hx]).exists_renaming_transport hG ht.den
    obtain ⟨pc, hpc, hPc⟩ := (h.mono fun x hx => by simp [hx]).exists_renaming_transport hG ht.leftPoly3
    obtain ⟨wc, hwc, hWcSpec⟩ := (h.mono fun x hx => by simp [hx]).exists_renaming_transport hG ht.rightPoly3
    obtain ⟨n, hn, hns⟩ := (h.mono fun x hx => by simp [hx]).exists_poly_lift_size_le_iterate hG ht.poly
    obtain ⟨w, hw, hws⟩ := (h.mono fun x hx => by simp [hx]).exists_poly_lift_size_le_iterate hG ht.poly8
    obtain ⟨a, ha, hA⟩ := (h.mono fun x hx => by simp [hx]).exists_poly_lift_size_le_iterate hG ht.inverse
    obtain ⟨χ, hχ, hχs⟩ := (h.mono fun x hx => by simp [hx]).exists_renaming_transport hG ht.eqn
    obtain ⟨l, hl, hls⟩ := h.exists_preimage_size_le_iterate hG (i := i) (z := t.lcInv) (by simp)
    refine ⟨⟨num, den, pc, wc, n, w, t.degree12, a, χ, l⟩, ?_,
      ⟨hNum, hDen, hPc, hWcSpec, hns, hws, hG.up ht.degree12 (by omega), hA, hχs, hls⟩⟩
    cases t
    simp only [RationalEquationData.filtrationRingMap, hnum, hden, hpc, hwc, hn, hw, ha, hχ, hl]

theorem ChartPairTables.PolynomialSizeBound.exists_small_lifting_set {t : ChartPairTables s ψ φ S} (ht : t.PolynomialSizeBound (trivialSize S) (G^[i] b))
    (hs : s.PolynomialSizeBound (G^[i] b)) (hψ : Nat.card ψ ≤ G^[i] b) (hφ : Nat.card φ ≤ G^[i] b) :
    ∃ Z : Set S, Z.encard ≤ (G^[i + 40] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : RingSize2 R) (ρ : R →+* S), ν.HasSmallLifts ρ Z →
        ∃ t₀ : ChartPairTables s ψ φ R, t₀.filtrationRingMap ρ = t ∧ t₀.PolynomialSizeBound ν (G^[i + 5] b) := by
  obtain ⟨smallSet, hSmallBound, hb⟩ := ChartBranchData.PolynomialSizeBound.exists_small_lifting_set hG ht.base hs
  obtain ⟨classSet, hZc, hc⟩ := ScaledChartTables.PolynomialSizeBound.exists_small_lifting_set hG ht.classes hs hφ
  choose exceptional4 hZNonneg2 hP using fun f => RationalEquationData.PolynomialSizeBound.exists_small_lifting_set hG (ht.pair f)
  refine ⟨smallSet ∪ classSet ∪ (⋃ f, exceptional4 f) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.part x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => t.complement2 x.1 x.2.1 x.2.2), ?_, fun R _ ν ρ h => ?_⟩
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.natCard_fin_le_iterate hs.branch.values
    have hx : Nat.card (φ × Fin s.β.r × Fin s.β.r) ≤ G^[i + 32] b :=
      hG.up (hG.card_prod_le_iterate_succ (hG.up hφ (by omega)) (hG.card_prod_le_iterate_succ hr hr)) (by omega)
    have hU : (⋃ f, exceptional4 f).encard ≤ (G^[i + 31] b : ℕ) :=
      hG.encard_le_iterate_mono (hG.encard_i_union_le_iterate (hG.up hψ (by omega)) hZNonneg2) (by omega)
    have h₁ := hG.encard_union_le_iterate (hG.encard_union_le_iterate hSmallBound hZc) hU
    have h₂ := hG.encard_union_le_iterate h₁ (hG.encard_range_le_iterate hx fun x => t.part x.1 x.2.1 x.2.2)
    exact hG.encard_le_iterate_mono (hG.encard_union_le_iterate h₂
      (hG.encard_range_le_iterate (hG.up hx (by omega)) fun x => t.complement2 x.1 x.2.1 x.2.2)) (by omega)
  · obtain ⟨b₀, hb₀, hB0⟩ := hb R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx))))
    obtain ⟨c₀, hc₀, hC0⟩ := hc R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
    choose P₀ hP₀ hPZeroMem2 using fun f =>
      hP f R ν ρ (h.mono fun x hx => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨f, hx⟩))))
    choose u hu hus using fun f k l =>
      h.exists_preimage_size_le_iterate hG (i := i) (Set.mem_union_left _ (Set.mem_union_right _ ⟨(f, k, l), rfl⟩))
    choose v hWitness hvs using fun f k l => h.exists_preimage_size_le_iterate hG (i := i) (Set.mem_union_right _ ⟨(f, k, l), rfl⟩)
    refine ⟨⟨b₀, c₀, P₀, u, v⟩, ?_, ⟨hB0, hC0, hPZeroMem2, hus, hvs⟩⟩
    cases t
    simp only [ChartPairTables.filtrationRingMap, hb₀, hc₀, hP₀, hu, hWitness]

end ArithmeticCore.FrobeniusProjectiveFiltration
