/- Reading edition
Homogenizes auxiliary polynomials in tower coordinates and combines two support weight
bounds to construct a frame polynomial of weight at most D + k.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open AuxiliaryTheory MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.Approximation3
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace SystemBoundWithLead
variable {Φ : Type} {s m : ℕ}

def towerCoordIndex : Φ ⊕ WittReductionVar s m → CoordIndex (fun _ : TowerConstants2 Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def homogenizingCoord2 : CoordIndex (fun _ : TowerConstants2 Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def coordPrimePower (p : ℕ) (v : CoordIndex (fun _ : TowerConstants2 Φ s => m + 1)) : ℕ := p ^ v.1.2

def weightedHomogenization3 {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K) :
    CoordPolynomial K (fun _ : TowerConstants2 Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain towerCoordIndex b +
    Finsupp.single homogenizingCoord2 (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b)) (R.coeff b)

theorem indexWeight_constantDepth (p : ℕ) [Fact p.Prime] (a : WittMultiIndex (fun _ : TowerConstants2 Φ s => m + 1)) :
    indexWeight p (1 : TowerConstants2 Φ s → ℝ) a = (Finsupp.weight (coordPrimePower p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, coordPrimePower, coordWeight, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem weight_retarget_coord (p : ℕ) (x : Φ ⊕ WittReductionVar s m) :
    coordPrimePower p (towerCoordIndex x) = (Sum.elim 1 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [coordPrimePower, towerCoordIndex, wittReductionWeight]

theorem combined_weight_eq_sum (p : ℕ) (b : Φ ⊕ WittReductionVar s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem weight_retarget_add_homogenizer (p : ℕ) (b : Φ ⊕ WittReductionVar s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (coordPrimePower p) (Finsupp.mapDomain towerCoordIndex b + Finsupp.single homogenizingCoord2 n) =
      Finsupp.weight (Sum.elim 1 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • coordPrimePower p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [weight_retarget_coord]
  simp [coordPrimePower, homogenizingCoord2]

theorem homogenize_mem_weight_at_most (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K) (hD : WittAuxiliary.WeightedDegreeAtMost (Sum.elim 1 0) (D * p ^ m) R)
    (hk : WittAuxiliary.WeightedDegreeAtMost (Sum.elim 0 (wittReductionWeight p)) (k * p ^ m) R) :
    weightedHomogenization3 (D * p ^ m) R ∈ weightAtMost p (fun _ : TowerConstants2 Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [weightAtMost, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, indexWeight_constantDepth,
    weight_retarget_add_homogenizer, combined_weight_eq_sum]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (wittReductionWeight p) : Φ ⊕ WittReductionVar s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem mul_aeval_weighted_homogenization {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ WittReductionVar s m) K) (hN : WittAuxiliary.WeightedDegreeAtMost (Sum.elim 1 0) N R)
    (Z : CoordIndex (fun _ : TowerConstants2 Φ s => m + 1) → S) (y : Φ ⊕ WittReductionVar s m → S) (a : S) (ha : a * Z homogenizingCoord2 = 1)
    (hg : ∀ g, y (.inl g) = a * Z (towerCoordIndex (.inl g))) (hl : ∀ x, y (.inr x) = Z (towerCoordIndex (.inr x))) :
    a ^ N * aeval Z (weightedHomogenization3 N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [weightedHomogenization3, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) x) * Z (towerCoordIndex x) := by
    rintro (g | x) <;> simp [hg, hl]
  have hProdEq : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b * b.prod fun x k => Z (towerCoordIndex x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), hProdEq]
  have hsplit : a ^ N * Z homogenizingCoord2 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b)) *
          Z homogenizingCoord2 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z homogenizingCoord2 ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ WittReductionVar s m → ℕ) b)) *
        b.prod fun x k => Z (towerCoordIndex x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end SystemBoundWithLead

open SystemBoundWithLead in
theorem frame_construction : frameConstructionStatement := by
  unfold frameConstructionStatement
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ hKappa
  obtain ⟨R₀, hD, hk, hR₀⟩ := hKappa
  refine ⟨weightedHomogenization3 (D * p ^ m) R₀, homogenize_mem_weight_at_most p D k R₀ hD hk, ?_⟩
  unfold FrameExponentData.CoordDual
  intro S _ _ T Θ v u c' hdl hW hCond
  obtain ⟨hfr, hURoot, hUGen, huniv⟩ := hU
  let τ : WittVector p (PrimeCoordinates.PrimeFieldClosure p) →+* WittVector p S := WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S)
  have hEvalComp : VanishesOnIdeal I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, hChiEval, hChiUnique⟩ := huniv (WittVector p S) τ T Θ v hdl hW hCond
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v hEvalComp hdl hW hCond
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, hChiUnique]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.expTower 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.expTower 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, hChiEval, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [FrameExponentData.expTower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [FrameExponentData.expTower, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have hEvEq : ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (PrimeCoordinates.PrimeFieldClosure p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, hURoot, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.squareInterp κ.frame)).coeff 0 = (v (𝓜.twistedBlock κ.frame)).coeff 0 := by
    rw [hUGen, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [hEvEq, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := mul_aeval_weighted_homogenization (D * p ^ m) R₀ hD (fun w => (κ.expTower 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (wittVarEval p (u κ.side : WittVector p S)
      (fun i => κ.expTower 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.expTower 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [homogenizingCoord2, FrameExponentData.expTower, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, towerCoordIndex, FrameExponentData.expTower, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have hCoeffMul : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.evalFrameMonomial 𝓜 l D v u).coeff 0 = (v (𝓜.twistedBlock κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [FrameExponentData.evalFrameMonomial, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.expTower 𝓜 v u w.1.1).coeff w.1.2) (weightedHomogenization3 (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, hCoeffMul, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (PrimeCoordinates.PrimeFieldClosure p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end ArithmeticCore.V.AuxiliaryTower
