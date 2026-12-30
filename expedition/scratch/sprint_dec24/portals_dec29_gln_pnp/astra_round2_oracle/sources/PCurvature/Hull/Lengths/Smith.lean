import Mathlib
import PCurvature.Hull.Statement

noncomputable section
namespace PCurvatureTheory.Hull.Lengths
open NumberField Module Real Matrix IsDedekindDomain
open Fintype (card)
variable {F R S κ κ' Λ Λ' : Type} [Field F] [NumberField F] [CommRing R] [CommRing S] [Fintype κ] [Fintype κ'] [Fintype Λ] [Fintype Λ']
set_option linter.unusedSectionVars false

section
variable {a : Matrix Λ κ R} {b : Matrix Λ' κ' R}

variable (a b) in
def Factors : Prop := ∃ (p : Matrix Λ Λ' R) (q : Matrix κ' κ R), p * b * q = a

theorem Factors.map (φ : R →+* S) : Factors a b → Factors (a.map φ) (b.map φ)
  | ⟨p, q, e⟩ => ⟨p.map φ, q.map φ, by simp [← e]⟩

theorem exists_smith [IsDomain R] [IsPrincipalIdealRing R] (a : Matrix Λ κ R) :
    ∃ (k : ℕ) (d : Fin k → R), (∀ j, d j ≠ 0) ∧ Factors a (diagonal d) ∧ Factors (diagonal d) a := by
  classical
  obtain ⟨k, b, c, f, d, e⟩ := (LinearMap.range a.mulVecLin).smithNormalForm (Pi.basisFun R Λ)
  choose q h using fun j => (c j).2
  refine ⟨k, d, fun j z => c.ne_zero j (Subtype.ext (by simp [e, z])),
    ⟨.of fun u j => b (f j) u, .of fun j v => c.repr (a.mulVecLin.rangeRestrict (Pi.single v 1)) j, ?_⟩,
    LinearMap.toMatrix' (.pi fun j => b.coord (f j)), (of q)ᵀ, ?_⟩
  · ext u v
    have := congrArg (·.1 u) (c.sum_repr (a.mulVecLin.rangeRestrict (Pi.single v 1)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, e] at this
    rw [mul_apply]; simpa [mul_comm] using this
  · ext i j
    change ((_ * a) *ᵥ q j) i = _
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← a.mulVecLin_apply, h, e]
    obtain rfl | n := eq_or_ne i j <;> simp [*]

variable (a) in
def count : ℕ := (Set.range a.mulVec).ncard

theorem count_pos [Finite R] (a : Matrix Λ κ R) : 0 < count a := (Set.ncard_pos (Set.toFinite _)).2 (Set.range_nonempty _)

theorem Factors.count_le [Finite R] : Factors a b → count a ≤ count b := by
  rintro ⟨p, q, rfl⟩
  refine (Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := p.mulVec))
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨q *ᵥ x, rfl⟩, by simp [Matrix.mul_assoc]⟩

theorem count_add_le [Finite R] (a b : Matrix Λ κ R) : count (a + b) ≤ count a * count b := by
  refine (Set.ncard_le_ncard ?_).trans ((Set.ncard_image_le (f := fun x => x.1 + x.2)).trans_eq Set.ncard_prod)
  rintro _ ⟨x, rfl⟩
  exact ⟨(_, _), ⟨⟨x, rfl⟩, x, rfl⟩, (add_mulVec ..).symm⟩

theorem count_diagonal [DecidableEq κ] (d : κ → R) : count (diagonal d) = ∏ j, (Set.range (d j * ·)).ncard := by
  rw [count, show (diagonal d).mulVec = Pi.map fun j => (d j * ·) from funext₂ (mulVec_diagonal d), Set.range_piMap]
  exact (Nat.card_congr (Equiv.Set.univPi _)).trans Nat.card_pi

theorem count_prod {S' : Type} [CommRing S'] (φ : R →+* S) (ψ : R →+* S') (h : Function.Bijective (φ.prod ψ)) (a : Matrix Λ κ R) :
    count a = count (a.map φ) * count (a.map ψ) := by
  unfold count
  rw [← Set.ncard_prod, ← Set.range_prodMap,
    ← Set.ncard_image_of_injective _ ((Equiv.arrowProdEquivProdArrow ..).injective.comp h.1.comp_left), ← Set.range_comp,
    ← ((Equiv.arrowProdEquivProdArrow κ _ _).surjective.comp h.2.comp_left).range_comp]
  congr 2
  ext x u <;> exact RingHom.map_mulVec ..
end

variable {𝔞 𝔟 : Ideal (𝓞 F)} (𝔭 : HeightOneSpectrum (𝓞 F)) (n : ℕ) (a : Matrix Λ κ (𝓞 F))

variable (𝔞) in
def len : ℝ := log (count (a.map (Ideal.Quotient.mk 𝔞)))

theorem len_mul (h : IsCoprime 𝔞 𝔟) (ha : 𝔞 ≠ 0) (hb : 𝔟 ≠ 0) : len (𝔞 * 𝔟) a = len 𝔞 a + len 𝔟 a := by
  have := 𝔞.finiteQuotientOfFreeOfNeBot ha; have := 𝔟.finiteQuotientOfFreeOfNeBot hb
  let e := Ideal.quotientMulEquivQuotientProd 𝔞 𝔟 h
  rw [len, count_prod ((RingHom.fst ..).comp e.toRingHom) ((RingHom.snd ..).comp e.toRingHom) e.bijective, Nat.cast_mul,
    log_mul (mod_cast (count_pos _).ne') (mod_cast (count_pos _).ne')]
  rfl

theorem len_prod (s : Finset (HeightOneSpectrum (𝓞 F))) (n : _ → ℕ) : len (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ n 𝔭) a = ∑ 𝔭 ∈ s, len (𝔭.asIdeal ^ n 𝔭) a := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top, len, count, Set.range_eq_singleton (y := 0) fun _ => Subsingleton.elim ..]; simp
  | cons 𝔭 s m h =>
    rw [Finset.prod_cons, Finset.sum_cons, ← h]
    exact len_mul a (.prod_right fun 𝔮 k => 𝔭.isCoprime_pow_of_ne 𝔮 (by grind) _ _) (pow_ne_zero _ 𝔭.ne_bot)
      (Finset.prod_ne_zero_iff.2 fun 𝔮 _ => pow_ne_zero _ 𝔮.ne_bot)

instance instFiniteQuotientRingOfIntegersIdealHPowNatAsIdeal : Finite (𝓞 F ⧸ 𝔭.asIdeal ^ n) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ 𝔭.ne_bot)

def logNorm : ℝ := log (Ideal.absNorm 𝔭.asIdeal)

theorem logNorm_pos : 0 < logNorm 𝔭 := log_pos (mod_cast HeightOneSpectrum.one_lt_absNorm 𝔭)

theorem exists_order {y : 𝓞 F} (h : y ≠ 0) : ∃ v : ℕ, 𝔭.intValuation y = .exp (-v) := ⟨_, 𝔭.intValuation_if_neg h⟩

theorem abs_of_order {y : 𝓞 F} {v : ℕ} (h : 𝔭.intValuation y = .exp (-v)) : HeightOneSpectrum.adicAbv F 𝔭 y = exp (-(v * logNorm 𝔭)) := by
  rw [HeightOneSpectrum.adicAbv_def, RingOfIntegers.coe_eq_algebraMap, 𝔭.valuation_of_algebraMap, h, exp_neg, exp_nat_mul, logNorm,
    exp_log (mod_cast one_pos.trans (HeightOneSpectrum.one_lt_absNorm 𝔭))]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, show (WithZero.unzero (WithZero.exp_ne_zero (a := (-v : ℤ)))).toAdd = -v from rfl]; simp

open Classical in
def left (t : ℝ) (y : 𝓞 F) : ℝ := if y = 0 then 0 else max (t + log (HeightOneSpectrum.adicAbv F 𝔭 y)) 0

theorem left_le (y : 𝓞 F) : left 𝔭 (n * logNorm 𝔭) y ≤ n * logNorm 𝔭 := by
  have := logNorm_pos 𝔭
  unfold left; split_ifs with h
  · positivity
  obtain ⟨v, h⟩ := exists_order 𝔭 h
  rw [abs_of_order 𝔭 h]; simp [this]

theorem left_nonneg (t y) : 0 ≤ left 𝔭 t y := by unfold left; positivity

theorem le_left {y : 𝓞 F} (m : y ∉ 𝔭.asIdeal ^ n) (t) : t - n * logNorm 𝔭 ≤ left 𝔭 t y := by
  have z : y ≠ 0 := by rintro rfl; simp at m
  obtain ⟨v, h⟩ := exists_order 𝔭 z
  rw [← 𝔭.intValuation_le_pow_iff_mem, h, WithZero.exp_le_exp] at m
  rw [left, ite_eq_right z, abs_of_order 𝔭 h, log_exp, ← sub_eq_add_neg]
  have := logNorm_pos 𝔭
  exact le_max_of_le_left (by gcongr; omega)

theorem len_diagonal [DecidableEq κ] (d : κ → 𝓞 F) : len (𝔭.asIdeal ^ n) (diagonal d) = ∑ j, left 𝔭 (n * logNorm 𝔭) (d j) := by
  rw [len, diagonal_map (map_zero _), count_diagonal, Nat.cast_prod,
    log_prod fun _ _ => mod_cast ((Set.ncard_pos (Set.toFinite _)).2 (Set.range_nonempty _)).ne']
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize d j = y
  unfold left; split_ifs with h
  · simp [h]
  obtain ⟨v, h⟩ := exists_order 𝔭 h
  let f := (𝔭.asIdeal ^ n).mkQ ∘ₗ LinearMap.mulLeft (𝓞 F) y
  have k : LinearMap.ker f = 𝔭.asIdeal ^ (n - v) := by
    ext x
    obtain rfl | z := eq_or_ne x 0
    · simp
    obtain ⟨w, z⟩ := exists_order 𝔭 z
    refine (Ideal.Quotient.eq_zero_iff_mem (a := y * x)).trans ?_
    simp only [← 𝔭.intValuation_le_pow_iff_mem, map_mul, h, z, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
  have : (Set.range (Ideal.Quotient.mk (𝔭.asIdeal ^ n) y * ·)).ncard = Ideal.absNorm (LinearMap.ker f) := by
    rw [← Ideal.Quotient.mk_surjective.range_comp]; exact Nat.card_congr f.quotKerEquivRange.symm.toEquiv
  rw [this, k, map_pow, Nat.cast_pow, log_pow, ← logNorm, abs_of_order 𝔭 h, log_exp]
  have := logNorm_pos 𝔭
  obtain l | l := le_total n v <;> simp [l, this, sub_mul, ← sub_eq_add_neg]

theorem exists_diagonal : ∃ k ≤ (a.map (algebraMap _ F)).rank, ∃ d : Fin k → 𝓞 F, letI φ := Ideal.Quotient.mk (𝔭.asIdeal ^ n)
    Factors (a.map φ) ((diagonal d).map φ) ∧ Factors ((diagonal d).map φ) (a.map φ) ∧ len (𝔭.asIdeal ^ n) a = ∑ j, left 𝔭 (n * logNorm 𝔭) (d j) := by
  let R := Localization.AtPrime 𝔭.asIdeal
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ 𝔭.ne_bot R
  obtain ⟨k, d, z, h, h'⟩ := exists_smith (a.map (algebraMap _ R))
  let φ : R →+* _ := IsLocalization.lift (M := 𝔭.asIdeal.primeCompl) (g := Ideal.Quotient.mk (𝔭.asIdeal ^ n))
    fun y => Ideal.Quotient.isUnit_mk_pow_of_notMem _ y.2
  let ψ : R →+* F := IsLocalization.lift (M := 𝔭.asIdeal.primeCompl) (g := algebraMap _ F)
    fun y => IsLocalization.map_units F (⟨y, 𝔭.asIdeal.primeCompl_le_nonZeroDivisors y.2⟩ : nonZeroDivisors (𝓞 F))
  choose c e using fun j => Ideal.Quotient.mk_surjective (φ (d j))
  refine ⟨k, ?_, c, ?_⟩
  · obtain ⟨p, q, e⟩ := h'.map ψ
    rw [show (a.map _).map ψ = a.map (algebraMap _ F) by ext : 1; simp [ψ], diagonal_map (map_zero _)] at e
    refine le_trans ?_ ((rank_mul_le_left _ q).trans (rank_mul_le_right p _))
    classical
    have : Function.Injective ψ := (IsLocalization.lift_injective_iff _).2 (by simp)
    simp [e, rank_diagonal, map_eq_zero_iff _ this, z]
  replace h := And.intro (h.map φ) (h'.map φ)
  rw [show (a.map _).map φ = a.map (Ideal.Quotient.mk _) by ext : 1; simp [φ],
    show (diagonal d).map φ = (diagonal c).map (Ideal.Quotient.mk _) by simp [e]] at h
  exact ⟨h.1, h.2, by rw [← len_diagonal, len, h.1.count_le.antisymm h.2.count_le, len]⟩

theorem len_le : len (𝔭.asIdeal ^ n) a ≤ (a.map (algebraMap _ F)).rank * (n * logNorm 𝔭) := by
  obtain ⟨k, l, d, -, -, e⟩ := exists_diagonal 𝔭 n a
  have := logNorm_pos 𝔭
  grw [e, ← l, Finset.sum_le_sum fun j _ => left_le 𝔭 n (d j)]; simp

theorem len_add_le (b) : len (𝔭.asIdeal ^ n) (a + b) ≤ len (𝔭.asIdeal ^ n) a + len (𝔭.asIdeal ^ n) b := by
  unfold len
  rw [← log_mul (mod_cast (count_pos _).ne') (mod_cast (count_pos _).ne'), Matrix.map_add _ (map_add _)]
  exact log_le_log (mod_cast count_pos _) (mod_cast count_add_le ..)

variable {a} in
theorem Factors.lift {b : Matrix Λ' κ' (𝓞 F)} : Factors (a.map (Ideal.Quotient.mk 𝔞)) (b.map (Ideal.Quotient.mk 𝔞)) →
    ∃ (p : Matrix Λ Λ' (𝓞 F)) (q : Matrix κ' κ (𝓞 F)), ∀ u v, (a - p * b * q) u v ∈ 𝔞 := by
  refine fun ⟨p, q, e⟩ => ⟨p.map Quotient.out, q.map Quotient.out, fun u v => Ideal.Quotient.eq.1 ?_⟩
  change a.map (Ideal.Quotient.mk 𝔞) u v = Matrix.map (_ * _ : Matrix Λ κ (𝓞 F)) (Ideal.Quotient.mk 𝔞) u v
  rw [← e, Matrix.map_mul, Matrix.map_mul]; simp [Function.comp_def]

end PCurvatureTheory.Hull.Lengths
