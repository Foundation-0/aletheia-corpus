/- Reading edition
Factors the chain modulus, expresses top coordinates through weighted digit sums, and
proves surjectivity of the map retaining the low residue and all later digits.
-/

module

public import P.ZeroEstimates.D.DisjointSwapRenamingConstruction
public import P.ZeroEstimates.M.MixedRadixZModEquivalences

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZetaTheory.ChainDigitDecomposition.TopDigits
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

def geometricSum : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def exponentBound : ℕ := 2 * G.e * G.n - G.n

theorem le_two_mul_exponent_mul : G.n ≤ 2 * G.e * G.n := by
  have := G.hECondition3
  nlinarith

theorem unit_b_eq_cast_pow_mul_geometric_sum (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.totalLift = (((G.q₀ : ℕ) ^ G.n * geometricSum G : ℕ) : 𝓞 L) := by
  unfold ChainGluingData.totalLift ChainGluingData.piSuffixProd geometricSum
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.hECondition3; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem geometric_sum_coprime_base (hn : 0 < G.n) : Nat.Coprime (geometricSum G) (G.q₀ : ℕ) := by
  unfold geometricSum
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.hECondition3
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem s_eq_pow_mul_pow_exponent_bound : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ exponentBound G := by
  unfold ChainGluingData.S exponentBound
  rw [← pow_add]
  congr 1
  have := le_two_mul_exponent_mul G
  omega

theorem initial_modulus_factorization : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ exponentBound G * G.B₀) := by
  unfold ChainGluingData.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := le_two_mul_exponent_mul G
  unfold exponentBound
  omega

theorem remaining_modulus_eq {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ exponentBound G * G.B₀ := by
  have h := (initial_modulus_factorization G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def digitSum (x : ∀ k : ℕ, ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem repr_lambda_eq_weightedDigitSum (ω : SampleDomain) (d : D) :
    b.repr (DisjointSwapHelpers.lam G ω) d = (digitSum G (fun k => G.X k ω) d : ℤ) := by
  unfold DisjointSwapHelpers.lam digitSum
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * lift2 b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • lift2 b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, repr_integerLift]
  push_cast
  ring

theorem top_apply_eq_digit_sum (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : SampleDomain) (d : D) :
    DisjointSwapHelpers.top G j ω d = ((digitSum G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * geometricSum G * (G.modulus5 j ω d).val +
      G.S * (G.baseCondition3 j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold DisjointSwapHelpers.top coordReduce
  rw [unit_b_eq_cast_pow_mul_geometric_sum G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * geometricSum G : ℕ) : 𝓞 L) * lift2 b (G.modulus5 j ω) =
      (((G.q₀ : ℕ) ^ G.n * geometricSum G : ℕ) : ℤ) • lift2 b (G.modulus5 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * lift2 b (G.baseCondition3 j ω) = ((G.S : ℕ) : ℤ) • lift2 b (G.baseCondition3 j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, repr_integerLift, repr_lambda_eq_weightedDigitSum]
  push_cast
  ring

def digitSumResidue (x : ∀ k : ℕ, ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ResidueVector D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (digitSum G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def digitSumQuotientResidue (M' : ℕ) (x : ∀ k : ℕ, ResidueVector D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : ResidueVector D M' :=
  fun d => ((digitSum G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def geometricSumCombination (M' : ℕ) (r : ResidueVector D G.topModulus) (z : ResidueVector D G.B₀) : ResidueVector D M' :=
  fun d => ((geometricSum G * (r d).val + (G.q₀ : ℕ) ^ exponentBound G * (z d).val : ℕ) : ZMod M')

theorem cast_low_add_mul_mod (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem nondegenerate_high_digit_tag (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ exponentBound G * G.B₀ = M')
    {R : SampleDomain → ResidueVector D G.topModulus} {Z : SampleDomain → ResidueVector D G.B₀} (h : Uniform2 (pair2 R Z)) :
    Uniform2 (fun ω => geometricSumCombination G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, hSecondNondegenerate, hIndep⟩ := nondegenerate_pair_iff.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ exponentBound G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ exponentBound G with hQ
  have hIndepMapped := Indep.shearMatrix hSecondNondegenerate hIndep.symm fun r : ResidueVector D G.topModulus =>
    Equiv.addRight (fun d => ((geometricSum G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.topModulus := by
    unfold ChainGluingData.topModulus
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold exponentBound; omega)) _
  have hcop : Nat.Coprime (geometricSum G) Q := (geometric_sum_coprime_base G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (geometricSum G) hcop
  let φ : ResidueVector D G.topModulus →+ ResidueVector D Q :=
    { toFun := fun r d => (geometricSum G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have hPhiSurjective : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (geometricSum G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (geometricSum G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : Uniform2 (fun ω => φ (R ω)) := hR.comp (uniform_fibers_surjective_add_hom φ hPhiSurjective)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((geometricSum G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    hIndepMapped.2.symm.mono (fun ω ω' e => congrArg φ e) (Locality.factors_through_self _)
  have hPairNondegenerate := nondegenerate_pair_iff.mpr ⟨hlo, hIndepMapped.1, hind⟩
  have hu := Locality.nondegenerate_comp_equiv hPairNondegenerate (TowerDigitHelpers.copySumMixedRadixEquiv Q G.B₀ M' hM')
  have heq : (fun ω => geometricSumCombination G M' (R ω) (Z ω)) = fun ω => TowerDigitHelpers.copySumMixedRadixEquiv Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((geometricSum G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [TowerDigitHelpers.copySumMixedRadixEquiv_apply]
    dsimp only
    have h1 : φ (R ω) d = ((geometricSum G * (R ω d).val : ℕ) : ZMod Q) := by
      show (geometricSum G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((geometricSum G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + geometricSum G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold geometricSumCombination
    subst hM'
    rw [cast_low_add_mul_mod]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (geometricSum G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem base_pow_dvd_weighted_modulus (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.stepModulus k := by
  unfold ChainGluingData.s ChainGluingData.stepModulus
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.hECondition3
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def weightedDigitSum (x : ∀ k : Fin G.n, ResidueVector D (G.stepModulus k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def digitSumAndTailHom : (∀ k : Fin G.n, ResidueVector D (G.stepModulus k)) →+
    ResidueVector D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, ResidueVector D (G.stepModulus k.1)) where
  toFun x := (fun d => (weightedDigitSum G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [weightedDigitSum]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [weightedDigitSum, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.stepModulus k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (base_pow_dvd_weighted_modulus G k k.2)
    have hDigitSumCast : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.stepModulus k) +
        G.s ^ (k : ℕ) * G.stepModulus k * (((x k d).val + (y k d).val) / G.stepModulus k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.stepModulus k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.stepModulus k), hz, zero_mul, add_zero]
    have hDigitSumEq : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.stepModulus k) +
        G.s ^ (k : ℕ) * G.stepModulus k * (((x k d).val + (y k d).val) / G.stepModulus k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← hDigitSumCast, hDigitSumEq, Nat.cast_add]

theorem low_digit_tail_hom_surjective (hn : 0 < G.n) : Function.Surjective (digitSumAndTailHom G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, heSpec⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let encodedSum : ResidueVector D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (heSpec ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, ResidueVector D (G.stepModulus k) := fun k =>
    if h : 1 ≤ k.1 then heSpec ⟨k, h⟩ else fun d => (((e d - encodedSum d).val : ℕ) : ZMod (G.stepModulus k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun coord => ?_)⟩
  · show ((weightedDigitSum G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold weightedDigitSum
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - encodedSum d := by
      have hx0 : x i0 = fun d => (((e d - encodedSum d).val : ℕ) : ZMod (G.stepModulus i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - encodedSum d).val < G.stepModulus i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using base_pow_dvd_weighted_modulus G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        encodedSum d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hOneLeK : 1 ≤ k.1 := by
        have hkNeI0 : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply hkNeI0
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos hOneLeK]
    rw [h0, hr, sub_add_cancel]
  · show x coord.1 = heSpec coord
    simp only [x, dif_pos coord.2]

theorem weightedDigitSum_eq_fin_sum (ω : SampleDomain) (d : D) : digitSum G (fun k => G.X k ω) d = weightedDigitSum G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end ZetaTheory.ChainDigitDecomposition.TopDigits
