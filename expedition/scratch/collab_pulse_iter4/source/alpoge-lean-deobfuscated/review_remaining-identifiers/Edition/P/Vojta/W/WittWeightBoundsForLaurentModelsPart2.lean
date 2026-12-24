/- Reading edition
Proves weight-bound closure properties for Witt coordinate polynomials, including lifts to
zero coordinates, homogenization and inclusion maps, and constructs ring-hom-compatible
Laurent term models used to build uniform auxiliary polynomials.
-/

module
public import P.Vojta.L.LaurentFrameFrobeniusDecompositionsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.V.Vojta
    ArithmeticCore.V.Vojta.TransferCertificate ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem one_mem_weight_at_most_zero11 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [show (1 : CoordPolynomial K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, indexWeight, map_zero]

private theorem mem_weight_at_most_of_le17 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) :
    Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 hQ b hb).trans h

private theorem X_mem_weight_at_most_coord_weight2 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : CoordIndex dep) :
    (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 (coordWeight p v) := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem prod_pow_mem_weight_at_most {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → CoordPolynomial K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ weightAtMost p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ weightAtMost p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero11 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem bind_one_mem_weight_at_most {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ}
    {K : Type} [CommRing K] (φ : CoordIndex dep → CoordPolynomial K depPrime) (hφ : ∀ w, φ w ∈ weightAtMost p depPrime K 1 (coordWeight p w))
    {γ : ℝ} {R : CoordPolynomial K dep} (hR : R ∈ weightAtMost p dep K 1 γ) : bind₁ φ R ∈ weightAtMost p depPrime K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le17 (prod_pow_mem_weight_at_most _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (mem_weightAtMost_iff.1 hR a ha)
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem ev_C4 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : CoordinateFamily p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem pow_pred_mul_coord_weight_zero_eq_one {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem sum_exponents_le_of_total_degree_le {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def wittCoordIdx {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : CoordIndex fun _ : ι => n := ⟨(i, j), h⟩

section PositiveTruncation
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem X_zero_coord_mem_weight_at_most {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (wittCoordIdx i 0 hn) : CoordPolynomial K fun _ : ι => n) ∈
      weightAtMost p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : coordWeight p (wittCoordIdx i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [coordWeight, wittCoordIdx]
  rw [← e]
  exact X_mem_weight_at_most_coord_weight2 _

omit [Fact p.Prime] in
private theorem ev_X_zero_coord {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : CoordinateFamily p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (wittCoordIdx i 0 hn)) = (z i).coeff 0 := by
  rw [ev_X]
  rfl

private def zeroCoordLift {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    CoordPolynomial K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (wittCoordIdx l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem ev_zero_coord_lift {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : CoordinateFamily p κ S) :
    ev K _ z (zeroCoordLift hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [zeroCoordLift, map_sum, map_mul, map_prod, map_pow, ev_C4, ev_X_zero_coord]

private theorem zero_coord_lift_pow_mem_weight_at_most {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    zeroCoordLift hn G ^ p ^ (n - 1) ∈ weightAtMost p (fun _ : κ => n) K 1 d := by
  have h1 : zeroCoordLift hn G ∈
      weightAtMost p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le17 (prod_pow_mem_weight_at_most Finset.univ
      (fun l => X (wittCoordIdx l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => X_zero_coord_mem_weight_at_most hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast sum_exponents_le_of_total_degree_le hG hα) (by positivity)
  refine mem_weight_at_most_of_le17 (pow_mem_weight_le h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_pred_mul_coord_weight_zero_eq_one hn, one_mul]

private def homogenizedZeroCoordLift {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    CoordPolynomial K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (wittCoordIdx (.inr (some l)) 0 hn) ^ α l) *
    X (wittCoordIdx (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem ev_homogenized_zero_coord_lift {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : CoordinateFamily p (ζ ⊕ Option Φ) S) :
    ev K _ z (homogenizedZeroCoordLift (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [homogenizedZeroCoordLift, map_sum, map_mul, map_prod, map_pow, ev_C4, ev_X_zero_coord]

private theorem homogenized_zero_coord_lift_weight_bound {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    homogenizedZeroCoordLift (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ weightAtMost p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : homogenizedZeroCoordLift (ζ := ζ) hn d G ∈
      weightAtMost p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := sum_exponents_le_of_total_degree_le hG hα
    have hP := prod_pow_mem_weight_at_most (p := p) Finset.univ
      (fun l => (X (wittCoordIdx (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        CoordPolynomial K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => X_zero_coord_mem_weight_at_most (p := p) hn _
    have hX := pow_mem_weight_le (X_zero_coord_mem_weight_at_most (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have hPolyEq := mul_mem_weightAtMost hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le17 hPolyEq (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine mem_weight_at_most_of_le17 (pow_mem_weight_le h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, pow_pred_mul_coord_weight_zero_eq_one hn, one_mul]

end PositiveTruncation

private theorem pow_mul_homogenized_sum_eq_aeval {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := sum_exponents_le_of_total_degree_le hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def inlWittPoly {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : CoordPolynomial K fun _ : ζ => n) :
    CoordPolynomial K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : CoordIndex (fun _ : ζ => n) => X (wittCoordIdx (.inl w.1.1) w.1.2 w.2)) R

private theorem ev_inl_witt_poly {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : CoordinateFamily p (ζ ⊕ Option Φ) S) (R : CoordPolynomial K fun _ : ζ => n) :
    ev K _ z (inlWittPoly (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem inl_witt_poly_mem_weight_at_most {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : CoordPolynomial K fun _ : ζ => n} (hR : R ∈ weightAtMost p _ K 1 γ) :
    inlWittPoly (Φ := Φ) K R ∈ weightAtMost p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bind_one_mem_weight_at_most _ (fun w => ?_) hR
  have e : coordWeight p (wittCoordIdx (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = coordWeight p w := by
    simp only [coordWeight, wittCoordIdx]
  rw [← e]
  exact X_mem_weight_at_most_coord_weight2 _

section Components
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : MonomialChartData Φ η ψ ζ)

private def evalSplitLaurentPowers {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def evalSplitLaurentMonomial {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * evalSplitLaurentPowers y μ.2

private def splitHomogeneousFactor {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  evalSplitLaurentMonomial y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def splitExtendedCoordinates {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (evalSplitLaurentMonomial y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem map_eval_split_laurent_powers {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (evalSplitLaurentPowers y e) = evalSplitLaurentPowers (fun l => φ (y l)) e := by
  simp only [evalSplitLaurentPowers, map_prod, map_mul, map_pow]

private theorem map_eval_split_laurent_monomial {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (evalSplitLaurentMonomial y μ) = evalSplitLaurentMonomial (fun l => φ (y l)) μ := by
  simp only [evalSplitLaurentMonomial, map_mul, map_eval_split_laurent_powers]

private theorem map_split_homogeneous_factor {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (splitHomogeneousFactor 𝒞 b D y f) = splitHomogeneousFactor 𝒞 b D (fun l => φ (y l)) f := by
  simp only [splitHomogeneousFactor, map_mul, map_pow, map_eval_split_laurent_monomial]

private theorem map_split_extended_coordinates {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (splitExtendedCoordinates 𝒞 inv y f i) = splitExtendedCoordinates 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [splitExtendedCoordinates, h, map_eval_split_laurent_monomial]
  · simp [splitExtendedCoordinates]
  · simp [splitExtendedCoordinates]

private theorem eval_split_laurent_powers_eq_prod_zpow {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    evalSplitLaurentPowers (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem split_homogeneous_factor_eq_of_units {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    splitHomogeneousFactor 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.frameScale b D v u f := by
  simp only [splitHomogeneousFactor, evalSplitLaurentMonomial, eval_split_laurent_powers_eq_prod_zpow, Sum.elim_inl, MonomialChartData.frameScale, MonomialChartData.evalBeta,
    evalLaurentMonomial]

private theorem split_extended_coordinates_eq_of_units {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    splitExtendedCoordinates 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.normalizedFrameCoords inv v u f := by
  have hm : evalSplitLaurentMonomial (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      evalLaurentMonomial v u :=
    funext fun μ => by simp only [evalSplitLaurentMonomial, eval_split_laurent_powers_eq_prod_zpow, Sum.elim_inl, evalLaurentMonomial]
  funext i
  rcases i with i | o
  · simp only [splitExtendedCoordinates, MonomialChartData.normalizedFrameCoords, MonomialChartData.evalLaurentEntry, Sum.elim_inl, hm]
  · simp only [splitExtendedCoordinates, MonomialChartData.normalizedFrameCoords, Sum.elim_inr, Sum.elim_inl]

end Components

private theorem vanishes_on_ideal_map {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : VanishesOnIdeal I c) :
    VanishesOnIdeal I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem coeff_zero_mul_inv_coeff_zero {γ Φ : Type} {s : ℕ} {𝓜 : ImportedModel γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (PrimeFieldClosure p)} (hc : VanishesOnIdeal I c) {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    {T : CoordinateFamily p (Fin s) S} {Θ : WittVector p S} {v : CoordinateFamily p Φ S} (h : IsWittPoint 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (vanishes_on_ideal_map (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem pow_mul_pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem coeff_zero_eq_of_truncate_eq {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem generic_section_from_components : GenericSectionFromComponents := by
  intro hComp hBase γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc hcCond
  classical
  obtain ⟨m, residueExtension, hF, hA, hShiftInv, hTheta, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : ModelRelationsHold 𝓜 I := hV.1
  have hPowNe : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold HasGenericHomogeneousRepresentation at hcCond
  choose Q hQ using fun i => hcCond (residueExtension i) (hShiftInv i) (hTheta i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : UniformCoordPolynomial (PrimeFieldClosure p) n Φ := ∑ j, zeroCoordLift hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let wittVec : ψ × Φ → CoordPolynomial (PrimeFieldClosure p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, homogenizedZeroCoordLift (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      inlWittPoly (Φ := Φ) (PrimeFieldClosure p) (R j f.1) ^ b
  have hPdeg : P ∈ weightAtMost p (fun _ : Φ => n) (PrimeFieldClosure p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => mem_weight_at_most_of_le17 (mul_mem_weightAtMost
      (zero_coord_lift_pow_mem_weight_at_most hn (Γ j) (2 * g) (hrep j).2.2.1) (pow_mem_weight_le (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have hWittMem : ∀ f, wittVec f ∈
      weightAtMost p (fun _ : ζ ⊕ Option Φ => n) (PrimeFieldClosure p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => mem_weight_at_most_of_le17 (mul_mem_weightAtMost
      (homogenized_zero_coord_lift_weight_bound hn (2 * g) (Γ j) (hrep j).2.2.1)
      (pow_mem_weight_le (inl_witt_poly_mem_weight_at_most (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have hEvalEq : ∀ {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (v : CoordinateFamily p Φ S), ev (PrimeFieldClosure p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, ev_zero_coord_lift]
  have hEvalFactor : ∀ i, ev (PrimeFieldClosure p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [hEvalEq, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow hPowNe, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hEvalNe : ∀ i, ev (PrimeFieldClosure p) _ (vr i) P ≠ 0 := fun i => by
    rw [hEvalFactor]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have hFieldEval : ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] (v' : CoordinateFamily p Φ Ω') (i : Fin m)
      (χ : residueExtension i →ₐ[PrimeFieldClosure p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : residueExtension i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have hEvalCond : GenericallyNonvanishing 𝓜 p n c P := by
    intro Ω' _ _ T' thetaBase2 v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' thetaBase2 v' hW hinj
    have hz : ev (PrimeFieldClosure p) (fun _ : Φ => n) (CoordinateFamily.map (χ : residueExtension i →+* Ω') (vr i)) = ev (PrimeFieldClosure p) _ v' :=
      ev_eq_of_truncate_eq fun l => hFieldEval Ω' v' i χ hχ l
    rw [← hz, ← ev_map_eq]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : residueExtension i →+* Ω'))).2 (hEvalNe i)
  let U := wittVariables p (fun _ : Φ ⊕ η ⊕ η => n) (PrimeFieldClosure p)
  let Diff : ψ × Φ → UniformCoordPolynomial (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (PrimeFieldClosure p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (splitHomogeneousFactor 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ (splitExtendedCoordinates 𝒞 𝓜.inv U f) (wittVec f)
  have hEvalMap : ∀ f {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (x : CoordinateFamily p (Φ ⊕ η ⊕ η) S),
      ev (PrimeFieldClosure p) _ x (Diff f) = ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) P -
        (splitHomogeneousFactor 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (PrimeFieldClosure p) _ (splitExtendedCoordinates 𝒞 𝓜.inv x f) (wittVec f) := by
    intro f S _ _ x
    set φ := ev (PrimeFieldClosure p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : UniformCoordPolynomial (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => truncate_map_ev_genericWitt (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := PrimeFieldClosure p) x l
    have h1 : φ (ev (PrimeFieldClosure p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) P := by
      rw [ev_map_eq]
      exact DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => hU (.inl l)) P
    have h2 : φ ((splitHomogeneousFactor 𝒞 b (2 * g) U f).coeff 0) = (splitHomogeneousFactor 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : UniformCoordPolynomial (PrimeFieldClosure p) n (Φ ⊕ η ⊕ η) →+* S)
        (splitHomogeneousFactor 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, map_split_homogeneous_factor]
      refine coeff_zero_eq_of_truncate_eq hn ?_
      rw [map_split_homogeneous_factor 𝒞 (WittVector.truncate n), map_split_homogeneous_factor 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (PrimeFieldClosure p) _ (splitExtendedCoordinates 𝒞 𝓜.inv U f) (wittVec f)) =
        ev (PrimeFieldClosure p) _ (splitExtendedCoordinates 𝒞 𝓜.inv x f) (wittVec f) := by
      rw [ev_map_eq]
      refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) (wittVec f)
      change WittVector.truncate n (WittVector.map _ (splitExtendedCoordinates 𝒞 𝓜.inv U f i)) = _
      rw [map_split_extended_coordinates, map_split_extended_coordinates 𝒞 (WittVector.truncate n),
        map_split_extended_coordinates 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, hEvalCond, fun f => ⟨wittVec f, hWittMem f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (PrimeFieldClosure p) Ω'] T' thetaBase2 (v' : CoordinateFamily p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), IsWittPoint 𝓜 p c T' thetaBase2 v' →
      Function.Injective (ev (PrimeFieldClosure p) (fun _ : Fin s => n) T') → ev (PrimeFieldClosure p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' thetaBase2 v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' thetaBase2 v' hW' hinj
    let _ : Algebra (residueExtension i) Ω' := (χ : residueExtension i →+* Ω').toAlgebra
    have : IsScalarTower (PrimeFieldClosure p) (residueExtension i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (PrimeFieldClosure p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (PrimeFieldClosure p) _ (Sum.elim (CoordinateFamily.map (algebraMap (residueExtension i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine ev_eq_of_truncate_eq fun l => ?_
      rcases l with l | l
      · exact (hFieldEval Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, hEvalMap, sub_eq_zero, split_homogeneous_factor_eq_of_units, split_extended_coordinates_eq_of_units]
    simp only [Sum.elim_inl]
    have hCoeffZero : ∀ l, (CoordinateFamily.map (algebraMap (residueExtension i) Ω') (vr i) l).coeff 0 =
        algebraMap (residueExtension i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (CoordinateFamily.map (algebraMap (residueExtension i) Ω') (vr i) f.2).coeff 0 *
        (CoordinateFamily.map (algebraMap (residueExtension i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [hCoeffZero, hCoeffZero, ← map_mul, coeff_zero_mul_inv_coeff_zero hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (CoordinateFamily.map (algebraMap (residueExtension i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (residueExtension i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [hCoeffZero]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [hEvalEq, MonomialChartData.frameScale, pow_mul_pow_coeff_zero]
    simp only [wittVec, map_sum, map_mul, map_pow, ev_homogenized_zero_coord_lift, ev_inl_witt_poly, Finset.mul_sum,
      MonomialChartData.normalizedFrameCoords, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      pow_mul_homogenized_sum_eq_aeval (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (PrimeFieldClosure p) _ (CoordinateFamily.map (algebraMap (residueExtension j) Ω') (vr j)) (Q j) =
          algebraMap (residueExtension j) Ω' (ev (PrimeFieldClosure p) _ (vr j) (Q j)) :=
        (ev_map_eq (IsScalarTower.toAlgHom (PrimeFieldClosure p) (residueExtension j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', scaledWittEval]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow hPowNe, zero_mul, zero_mul]
  have hz := hBase γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [hEvalMap, sub_eq_zero, split_homogeneous_factor_eq_of_units, split_extended_coordinates_eq_of_units] at hz
  simp only [Sum.elim_inl] at hz
  rw [scaledWittEval]
  exact hz

end ArithmeticCore.V.FourPointHypotheses
