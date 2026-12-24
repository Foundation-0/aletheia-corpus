/- Reading edition
Establishes monotonicity properties for atlas bounds and logarithmic derivative frames,
controls evaluation of inverses and bounds algebraic sizes of quotients and products.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2

theorem exceptional_mono {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : Exceptional2 e t) :
    Exceptional2 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

theorem alg_of_size_mono2 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

theorem containsBoundedElements_anti {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : RationalPoint2 K F}
    (hz : ContainsAlgebraicElementsOfSize e' y z) : ContainsAlgebraicElementsOfSize e y z :=
  fun f hf => hz f (alg_of_size_mono2 h hf)

theorem size_mono27 {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ} {𝒜 : V.Atlas2 q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.Size2 g) : 𝒜.Size2 g' :=
  ⟨h𝒜.1.trans h, fun i j => alg_of_size_mono2 h (h𝒜.2 i j)⟩

theorem has_log_deriv_frame_mono {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {shiftDerivation : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : HasLogDerivFrame g τ shiftDerivation t b) : HasLogDerivFrame g' τ shiftDerivation t b := by
  intro O hO
  obtain ⟨u, hu, hWitness⟩ := hb O hO
  exact ⟨u, fun i => alg_of_size_mono2 h (hu i), hWitness⟩

theorem succ_le_growth4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem val_eq_of_mem8 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem val_mul_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_of_mem8 z ha, val_eq_of_mem8 z hb, val_eq_of_mem8 z (mul_mem ha hb), ← map_mul]
  rfl

theorem val_inv_of_alg_of_size_ne_zero {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : RationalPoint2 K F} {g : ℕ} (hz : ContainsAlgebraicElementsOfSize (G g) y z)
    {c : K} (hc : AlgOfSize2 g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : AlgOfSize2 (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have hCMem : c ∈ z.A := hz c (alg_of_size_mono2 ((Nat.le_succ g).trans (succ_le_growth4 hG g)) hc)
  have hInvMem : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← val_mul_of_mem z hCMem hInvMem, mul_inv_cancel₀ h0]
    rw [val_eq_of_mem8 z (one_mem _)]
    exact map_one z.φ
  exact ⟨hCMem, hInvMem, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem alg_of_size_div_and_mul {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : AlgOfSize2 g y κ)
    (hφ : AlgOfSize2 g y φ) (hh : AlgOfSize2 g y h) :
    AlgOfSize2 (G (G g)) y (κ / φ) ∧ AlgOfSize2 (G (G (G g))) y (κ / φ * h) := by
  let E : IndependentParameterField := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (succ_le_growth4 hG g)
  have hGLeGG : G g ≤ G (G g) := (Nat.le_succ _).trans (succ_le_growth4 hG _)
  have hInvAlg : AlgOfSize2 (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have hDivAlg : AlgOfSize2 (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (alg_of_size_mono2 hg hκ) hInvAlg).2.1 :)
  exact ⟨hDivAlg, ((hS.1 E (G (G g)) (κ / φ) h hDivAlg (alg_of_size_mono2 (hg.trans hGLeGG) hh)).2.1 :)⟩

end ArithmeticCore.Complete2.AtlasInequalityTransfer
