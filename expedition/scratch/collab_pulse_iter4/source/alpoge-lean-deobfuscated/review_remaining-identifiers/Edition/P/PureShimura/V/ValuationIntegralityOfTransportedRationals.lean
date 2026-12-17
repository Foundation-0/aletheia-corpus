/- Reading edition
Proves integrality of rational matrices with coprime denominators in a complex valuation
ring, develops complexification of matrices, and studies a transport map α ↦ F·α·S
preserving multiplication and representations.
-/

import P.PureShimura.I.IntegralMatrixSupportAndComparison
import P.PureShimura.Q.QuasiperiodicLiftTransportLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.On2
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open FiniteGrowthAlgebra.SecondAuxIndex (torusElement2 selectCoordinateBlock)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel queryKey)
variable {p : ℕ} (v : normProduct.Place2 p)
theorem exists_inv_of_coprime {z : ℤ} (c : IsCoprime z p) : ∃ w ∈ v.V, w * z = 1 := by
  obtain ⟨r, s, t⟩ := c.map (Int.castRingHom v.V)
  obtain ⟨w, q⟩ := (isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one t).resolve_right fun q =>
    v.lt.ne (by simpa using (v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_right q)))).exists_left_inv
  exact ⟨w, w.2, by simpa using congrArg v.V.subtype q⟩
theorem nu2 {w : ℂ} (h : w ∈ v.V) : w * p ≠ 1 := fun q => by
  have := congrArg v.V.valuation q
  rw [map_mul, map_one] at this
  exact ((mul_le_of_le_one_left' ((v.V.valuation_le_one_iff w).2 h)).trans_lt v.lt).ne this
theorem not_dvd_den {x : ℚ} (h : (x : ℂ) ∈ v.V) : ¬ p ∣ x.den := fun ⟨r, e⟩ => by
  obtain ⟨w, m, q⟩ := exists_inv_of_coprime v (z := x.num) (Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.coprime_dvd_right ⟨r, e⟩ x.reduced))
  have : (x.num : ℂ) = x * (p * r) := by
    have := x.mul_den_eq_num
    rw [e] at this
    exact_mod_cast this.symm
  exact nu2 v (mul_mem (mul_mem m h) (natCast_mem _ r)) (by rw [← q, this]; ring)
theorem isUnit_coprime_natCast {F : Type} [Field F] (f : F →+* ℂ) (d : ℕ) (c : d.Coprime p) : IsUnit (d : (v.V.comap f).toSubring) := by
  obtain ⟨w, m, q⟩ := exists_inv_of_coprime v (Nat.isCoprime_iff_coprime.2 c)
  rw [Int.cast_natCast, ← map_natCast f] at q
  exact IsUnit.of_mul_eq_one ⟨(d : F)⁻¹, show f _ ∈ v.V by rwa [map_inv₀, inv_eq_of_mul_eq_one_left q]⟩
    (Subtype.ext (by simpa using mul_inv_cancel₀ (a := (d : F)) fun z => by simp [z] at q))
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {α α' β : SquareMatrix D.n ℚ} {d j N : ℕ}
theorem supportedOn_scaled_rational (h : IsBoundedIsogeny D D d α) : Support2 v.V ((d : ℂ) • ratMatrixToComplex α) := fun a b => by
  obtain ⟨Z, z⟩ := (absoluteHeight_iff.1 h).2.2.2.2.1
  have z' : (Z a b : ℂ) = d * α a b := by exact_mod_cast (congrFun₂ z a b : (Z a b : ℚ) = d * α a b)
  exact (z' ▸ intCast_mem v.V (Z a b) : (d : ℂ) * α a b ∈ v.V)
theorem supportedOn_of_coprime_denominator : SubmoduleModel D p α → Support2 v.V (ratMatrixToComplex α) := fun ⟨d, c, h⟩ => by
  obtain ⟨w, m, q⟩ := exists_inv_of_coprime v (Nat.isCoprime_iff_coprime.2 c)
  have := (supportedOn_scaled_rational v h).smul m
  rwa [smul_smul, ← Int.cast_natCast, q, one_smul] at this
theorem inv11 : SubmoduleModel D p α → SubmoduleModel D p α⁻¹ := fun ⟨d, c, h⟩ => ⟨d, c, admissible_inv h⟩
theorem mul43 : SubmoduleModel D p α → SubmoduleModel D p β → SubmoduleModel D p (α * β) := fun ⟨_, c, h⟩ ⟨_, c', h'⟩ => ⟨_, c.mul_left c', isogeny_trans h h'⟩
theorem subsystem_of_congruence_element {γ} (h : γ ∈ D.level2 N) : SubmoduleModel D p (castMap2 γ) := ⟨1, Nat.coprime_one_left p, height_of_mem_congruence h⟩
variable [Fact p.Prime]
theorem projection_zero_of_neg_eigenvector (j : ℕ) : (p : ℂ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 fact_prime.ne_zero)
theorem height_pow_of_bounded (h : IsBoundedIsogeny D D d α) (k : auxWidth p α ∈ levelCongruenceSet D p 3) (u : Support2 v.V (((p ^ j : ℕ) : ℂ) • ratMatrixToComplex α)) (u' : Support2 v.V (((p ^ j : ℕ) : ℂ) • ratMatrixToComplex α⁻¹)) :
    IsBoundedIsogeny D D (p ^ j) α := by
  have t : ∀ α : SquareMatrix D.n ℚ, (∀ q, densityProperty q 1 (auxWidth p α)) → Support2 v.V (((p ^ j : ℕ) : ℂ) • ratMatrixToComplex α) → ∃ A, queryKey A = ((p ^ j : ℕ) : ℚ) • α := fun α i u =>
    mem_all_valuation_iff_integral.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
      by_cases z : l = p
      · exact not_dvd_den v (by simpa using u a b) (z ▸ ld)
      · refine not_dvd_den_of_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
        rw [Rat.cast_mul, Rat.cast_natCast, norm_mul]
        exact mul_le_one₀ (norm_natCast_le_one5 _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, a, b, c, -⟩ := absoluteHeight_iff.1 h
  exact absoluteHeight_iff.2 ⟨pow_pos fact_prime.pos _, a, b, c, t _ (fun _ => entry_bound_one_of_mem_levelSet k) u, t _ (fun q => padic_inv_eq_of_admissible (p := p) h ▸ congruent_one_zero_iff.1 k.2.2 q) u'⟩

variable (e : Environment D 𝒞 p)
abbrev complexEmbedding4 : e.W →+* ℂ := e.w.V.subtype.comp e.ι
def hFirstFamily : Subfield ℂ := e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)
variable {e} {g g' : SquareMatrix e.s.N ℂ} {F : Matrix (Fin e.s.N) (Fin D.n) e.W} {S : Matrix (Fin D.n) (Fin e.s.N) e.W}
theorem inv6 (h : IsBoundedIsogeny D D d α) (o : PreservesIntegralityOnKernel e.w D α) : PreservesIntegralityOnKernel e.w D α⁻¹ := fun x c => by
  have := o _ (kernel_preserved_by_rational_action (admissible_inv h) c)
  rwa [mulVec_mulVec, ratMatrix_mul_inv_of_isogeny h, one_mulVec, Iff.comm] at this
theorem supportedOn_complexify {a b : Type} (x : Matrix a b e.W) : Support2 e.w.V (netParams e x) := fun _ _ => (e.ι _).2
theorem eq_of_map_eq5 {a b : Type} {x y : Matrix a b e.W} (h : netParams e x = netParams e y) : x = y :=
  Matrix.ext fun i j => iota_injective2 _ (Subtype.ext (congrFun₂ h i j))
theorem map_one6 : netParams e (1 : MatrixGroup e) = 1 := map_one (complexEmbedding4 e).mapMatrix
theorem complexify_pow (x : MatrixGroup e) (j : ℕ) : netParams e (x ^ j) = netParams e x ^ j := map_pow (complexEmbedding4 e).mapMatrix x j
theorem complexify_diagonal (x : Fin e.s.N → e.W) : netParams e (diagonal x) = diagonal fun i => complexEmbedding4 e (x i) := diagonal_map (map_zero (complexEmbedding4 e))
theorem complexify_pow_smul {a b : Type} (x : Matrix a b e.W) (j : ℕ) : netParams e ((p : e.W) ^ j • x) = (p : ℂ) ^ j • netParams e x := Matrix.ext fun _ _ =>
  (map_mul (complexEmbedding4 e) _ _).trans (by rw [map_pow, map_natCast]; rfl)
theorem uniform_comparison_unit {b : Type} {E : Matrix _ b ℂ} {k : MatrixGroup e} (u : IsUnit k) : UniformPowerComparison e.w.V E (netParams e k * E) := uniform_comparison_unit_map (f := complexEmbedding4 e) (fun _ => (e.ι _).2) u
theorem toW (h : ∀ i j, g i j ∈ hFirstFamily e) (u : Support2 e.w.V g) : ∃ G : MatrixGroup e, netParams e G = g ∧ G.map e.frobeniusOnValuationRing = G :=
  ⟨of fun i j => ⟨⟨g i j, (h i j).1⟩, u i j⟩, rfl, Matrix.ext fun i j => Subtype.ext (Subtype.ext ((e.hK.1 _).trans (h i j).2))⟩
theorem bounded_of_scaled {Γ Γ' : MatrixGroup e} (h : L.harm e.H.L g) (i : g * g' = 1) (s : g ∈ FiniteGrowthAlgebra.TaggedSlotIndex e.H ℂ (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ)) (a : netParams e Γ = (p : ℂ) ^ N • g)
    (b : netParams e Γ' = (p : ℂ) ^ N • g') : Upper p e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) N Γ := by
  refine ⟨fun x => eq_of_map_eq5 ?_, ⟨Γ', eq_of_map_eq5 ?_⟩, fun i j z => by_contra fun c => z (iota_injective2 _ (Subtype.ext ?_))⟩
  · have k : ∀ x, netParams e (ad e.H.L _ x) = _ := fun x => (ad_map_ringHom (complexEmbedding4 e) x).symm
    rw [complexify_pow_smul, complexify_mul2, complexify_mul2, k, k, ← map_mulVec_comp3, show Γ.map (complexEmbedding4 e) = _ from a, a, smul_mulVec, L.ad_smul, smul_mul_assoc, h,
      smul_mul_assoc, mul_smul_comm]
  · rw [complexify_mul2, a, b, complexify_pow_smul, map_one6, smul_mul_smul_comm, i, ← pow_add, two_mul]
  · exact (congrFun₂ a i j).trans (by rw [Matrix.smul_apply, s i j c, smul_zero, map_zero]; rfl)
theorem exponent_le_succ {u u'} {a b : Fin e.s.N → ℕ} (h : Support2 e.w.V ((p : ℂ) • g))
    (k : g * netParams e (torusElement2 e.H u * diagonal fun i => (p : e.W) ^ a i) = netParams e (torusElement2 e.H u' * diagonal fun i => (p : e.W) ^ b i)) (i) :
    a i ≤ b i + 1 := not_lt.1 fun l => by
  obtain ⟨r, q⟩ := Nat.exists_eq_add_of_lt l
  have := congrFun₂ k i i
  simp only [torusElement2, diagonal_mul_diagonal, complexify_diagonal, mul_diagonal, diagonal_apply_eq, map_mul, map_pow, map_natCast, q] at this
  have z := congrArg (complexEmbedding4 e) (selectCoordinateBlock u' (e.H.wt i)).mul_inv
  rw [map_mul, map_one] at z
  refine nu2 e.w (mul_mem (mul_mem (h i i) (e.ι (selectCoordinateBlock u (e.H.wt i) * (selectCoordinateBlock u' (e.H.wt i))⁻¹.1)).2) (pow_mem (natCast_mem _ p) r))
    (mul_left_cancel₀ (projection_zero_of_neg_eigenvector (p := p) (b i)) ?_)
  change _ * (p * g i i * complexEmbedding4 e _ * _ * _) = _
  rw [map_mul]
  linear_combination complexEmbedding4 e (selectCoordinateBlock u' (e.H.wt i))⁻¹.1 * this + p ^ b i * z
theorem supportedOn_weight_projector (w : TorsionApproximation p e.W) (hjPos3 : 0 < j) (i : g' * g = 1) {ν} (b : ∀ i, |e.H.wt i ⬝ᵥ ν| ≤ 1) (u)
    (h : Support2 e.w.V (g * netParams e (torusElement2 e.H u * hCofWeight p e.H ν e.W) ^ j * g')) : Support2 e.w.V (g * HasIntegralGrading ℂ e.H ν 1 * g') := by
  rw [← complexify_pow, torusElement2, hCofWeight, diagonal_mul_diagonal, diagonal_pow, complexify_diagonal] at h
  refine proj (u := h) i (fun _ => (e.ι _).2) _ fun i k a a' => ?_
  have := abs_le.1 (b k)
  obtain ⟨c, q⟩ := (isUnit_of_p_dvd_sub_unit w.2 ((selectCoordinateBlock u (e.H.wt i)).isUnit.pow j).neg (b := (selectCoordinateBlock u (e.H.wt k) * p ^ (1 - e.H.wt k ⬝ᵥ ν).toNat) ^ j -
    selectCoordinateBlock u (e.H.wt i) ^ j) (by
      rw [sub_neg_eq_add, sub_add_cancel]
      exact dvd_pow ((dvd_pow_self _ (by omega)).mul_left _) hjPos3.ne')).exists_left_inv
  exact ⟨complexEmbedding4 e c, (e.ι c).2, by
    change _ * (complexEmbedding4 e _ - complexEmbedding4 e _) = 1
    rw [← map_sub, ← map_mul, ← map_one (complexEmbedding4 e), ← q]; simp [a]⟩

variable (F S) in
def conjugatedMatrix (α : SquareMatrix D.n ℚ) : SquareMatrix e.s.N ℂ := netParams e F * ratMatrixToComplex α * netParams e S
theorem supportedOn_scaled_transport (h : IsBoundedIsogeny D D d α) : Support2 e.w.V ((d : ℂ) • conjugatedMatrix F S α) := by
  rw [conjugatedMatrix, ← Matrix.smul_mul, ← Matrix.mul_smul]; exact ((supportedOn_complexify F).mul (supportedOn_scaled_rational _ h)).mul (supportedOn_complexify S)
variable (hS : F * S = 1 ∧ ∀ d α, IsBoundedIsogeny D D d α → Commute (ratMatrixToComplex α) (netParams e (S * F)))
include hS
theorem mul_eq_one2 : netParams e F * netParams e S = 1 := by rw [← complexify_mul2, hS.1, map_one6]
theorem cancel_right_transport (h : g * netParams e F = g' * netParams e F) : g = g' := by
  simpa only [Matrix.mul_assoc, mul_eq_one2 hS, mul_one] using congrArg (· * netParams e S) h
theorem mul_intertwine (h : IsBoundedIsogeny D D d α) : conjugatedMatrix F S α * netParams e F = netParams e F * ratMatrixToComplex α := by
  rw [conjugatedMatrix, Matrix.mul_assoc, Matrix.mul_assoc, ← complexify_mul2, hS.2 d α h, complexify_mul2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one2 hS, Matrix.one_mul]
theorem transport_mul2 (h : IsBoundedIsogeny D D d α) : conjugatedMatrix F S α * conjugatedMatrix F S β = conjugatedMatrix F S (α * β) := by
  rw [conjugatedMatrix.eq_1 F S β, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_intertwine hS h, conjugatedMatrix, rat_cast_int_matrix_mulVec, Matrix.mul_assoc _ (ratMatrixToComplex α)]
theorem transport_mul_inv (h : IsBoundedIsogeny D D d α) : conjugatedMatrix F S α * conjugatedMatrix F S α⁻¹ = 1 := by rw [transport_mul2 hS h, admissible_mul_inv h, conjugatedMatrix, rat_cast_single_one, Matrix.mul_one, mul_eq_one2 hS]
variable (f : EtaleIdentityChart e F)
include f
theorem transport_hom_rep (h : IsBoundedIsogeny D D d α) : L.harm e.H.L (conjugatedMatrix F S α) := fun x => cancel_right_transport hS (by
  have k : ∀ z, ratMatrixToComplex α * ad D.L ℂ z = ad D.L ℂ (ratMatrixToComplex α *ᵥ z) * ratMatrixToComplex α := B.isHom_intMatrixToReal (Rat.castHom ℂ) h.2.1.1
  have r := f.fr.1.2.1
  rw [← e.hH.2.1] at r
  rw [← one_mulVec x, ← mul_eq_one2 hS, ← mulVec_mulVec, mulVec_mulVec _ (conjugatedMatrix F S α), Matrix.mul_assoc, ← r, ← Matrix.mul_assoc, Matrix.mul_assoc _ (conjugatedMatrix F S α),
    mul_intertwine hS h, Matrix.mul_assoc, k, ← Matrix.mul_assoc, r, mulVec_mulVec _ (netParams e F), Matrix.mul_assoc])
theorem transport_mem_fixed_field (h : IsBoundedIsogeny D D d α) (i j) : conjugatedMatrix F S α i j ∈ hFirstFamily e := by
  have a : (netParams e F).map e.v.σ.toRingHom = netParams e F := by
    conv_rhs => rw [← f.fr.2.1]
    exact Matrix.ext fun i j => (e.hK.1 (F i j).1).symm
  have b : (ratMatrixToComplex α).map e.v.σ.toRingHom = ratMatrixToComplex α := Matrix.ext fun _ _ => map_ratCast e.v.σ.toRingHom _
  refine ⟨show _ ∈ e.K from ?_, congrFun₂ (cancel_right_transport (g := (conjugatedMatrix F S α).map e.v.σ.toRingHom) (g' := conjugatedMatrix F S α) hS ?_) i j⟩
  · simp only [conjugatedMatrix, Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (F i l).1.2 (SubfieldClass.ratCast_mem _ (α l k))) (S k j).1.2
  conv_lhs => rw [← a, ← Matrix.map_mul, mul_intertwine hS h, Matrix.map_mul, a, b, ← mul_intertwine hS h]
theorem exists_torus_frobenius_relation : ∃ u, (torusElement2 e.H u).map e.frobeniusOnValuationRing = torusElement2 e.H u ∧ (p : ℂ) • (netParams e F * ratMatrixToComplex e.δ) = netParams e (torusElement2 e.H u * hCofWeight p e.H e.μ e.W) * netParams e F := by
  obtain ⟨-, ν, t, ⟨ht, st⟩, l, v⟩ := f.ty1 1 1 ⟨0, ⟨⟨0, absoluteHeight_self⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩, fun x i l n u v => by
    rw [L.ad_zero, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
    rw [rat_cast_single_one, one_mulVec] at v
    rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, admissible_one2 (pow_pos fact_prime.pos _), zero_mem _,
    fun x _ => by rw [L.ad_zero, zero_mulVec]⟩
  obtain ⟨τ, t', ⟨ht', -⟩, ⟨-, -, k, -⟩, v'⟩ := f.ty2 1 (-ν) fun i => by rw [dotProduct_neg, abs_neg]; exact l i
  obtain ⟨u, -, rfl⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.1 ht
  obtain ⟨u', -, rfl⟩ := FiniteGrowthAlgebra.SecondAuxIndex.mem_torus_iff.1 ht'
  rw [pow_one] at k
  rw [one_mul, complexify_mul2] at v
  rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← mul_intertwine hS k, Matrix.mul_assoc, ← Matrix.mul_smul, v, ← Matrix.mul_assoc, complexify_mul2 _ F] at v'
  have e1 := cancel_right_transport hS v'
  have e2 := congrArg (conjugatedMatrix F S τ⁻¹ * ·) e1.symm
  simp only [← mul_assoc, mul_eq_one_comm.1 (transport_mul_inv hS k), one_mul] at e2
  have : diagScale p e.H e.μ 1 ν e.W = (p : e.W) ^ 1 • hCofWeight p e.H e.μ e.W := by
    rw [hCofWeight, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => (congrArg _ ?_).trans (pow_add _ _ _))
    have a := exponent_le_succ (supportedOn_scaled_transport k) e1 i
    have b := exponent_le_succ (supportedOn_scaled_transport (admissible_inv k)) e2 i
    have := abs_le.1 (l i)
    have := abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)
    simp only [dotProduct_add, dotProduct_neg, Nat.cast_one, one_smul] at a b ⊢
    omega
  rw [this, mul_smul_comm, complexify_pow_smul, Matrix.smul_mul, two_mul, pow_add, mul_smul, pow_one, pow_one] at v
  exact ⟨u, st, smul_right_injective _ (Nat.cast_ne_zero.2 fact_prime.ne_zero) v⟩
theorem supportedOn_ratio_of_comparison {d'} (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' α') (o : PreservesIntegralityOnKernel e.w D α) (o' : PreservesIntegralityOnKernel e.w D α')
    (r : UniformPowerComparison e.w.V (netParams e F * ratMatrixToComplex α) (netParams e F * ratMatrixToComplex α')) : Support2 e.w.V (ratMatrixToComplex (α' * α⁻¹)) := by
  obtain ⟨k, -, u, -, -, r⟩ := r.mul (ratMatrixToComplex α⁻¹)
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← rat_cast_int_matrix_mulVec, ratMatrix_mul_inv_of_isogeny h, Matrix.mul_one] at r
  rw [← mul_one (ratMatrixToComplex _), ← add_sub_cancel (netParams e (S * F)) 1, mul_add, hS.2 _ _ (isogeny_trans h' (admissible_inv h))]
  refine .add ?_ fun a b => (renamingAway_mul (admissible_inv h) o' (inv6 h o) (fun i => (1 - netParams e (S * F)) i b) ((f.fr.1.2.2.1 _).1
    (funext fun i => ?_))).1 (fun i => supportedOn_one2.sub2 (supportedOn_complexify _) i b) a
  · rw [complexify_mul2, Matrix.mul_assoc, r]; exact (supportedOn_complexify S).mul (u.mul (supportedOn_complexify F))
  · change (netParams e F * (1 - netParams e (S * F) : SquareMatrix D.n ℂ) : EnvironmentMatrix e) i b = 0
    rw [Matrix.mul_sub, complexify_mul2, ← Matrix.mul_assoc, mul_eq_one2 hS, Matrix.one_mul, Matrix.mul_one, sub_self]; rfl
theorem inj {d'} (h3 : 3 < p) (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' α') (o : PreservesIntegralityOnKernel e.w D α) (o' : PreservesIntegralityOnKernel e.w D α') (k : auxWidth p α ∈ levelCongruenceSet D p 3)
    (k' : auxWidth p α' ∈ levelCongruenceSet D p 3) (r : UniformPowerComparison e.w.V (netParams e F * ratMatrixToComplex α) (netParams e F * ratMatrixToComplex α')) : ∃ γ ∈ D.level2 3, α' = castMap2 γ * α := by
  have q : auxWidth p (α' * α⁻¹) ∈ levelCongruenceSet D p 3 := by rw [adelic_map_mul, ← padic_inv_eq_of_admissible h]; exact levelSet_mul_mem k' (levelSet_inv_mem h3 k)
  obtain ⟨γ, m, z⟩ := exists_congruence_of_height (height_pow_of_bounded e.w (j := 0) (isogeny_trans h' (admissible_inv h)) q (by simpa using supportedOn_ratio_of_comparison hS f h h' o o' r) (by
    rw [inv_eq_right_inv (FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair (admissible_mul_inv h') (admissible_inv_mul h))]
    simpa using supportedOn_ratio_of_comparison hS f h' h o' o r.symm)) (by simp) three_pos (finiteness_branch_of_auxiliary_results h3) q
  exact ⟨γ, m, by rw [← z, mul_assoc, admissible_inv_mul h, mul_one]⟩
theorem exists_frobenius_fixed_upper_comparison (w : TorsionApproximation p e.W) (K : ∀ A A' : SquareMatrix e.s.N (hFirstFamily e), L.harm e.H.L A → A * A' = 1 →
      Support2 (e.w.V.comap (hFirstFamily e).subtype) (A * HasIntegralGrading _ e.H e.μ 1 * A') → Support2 (e.w.V.comap (hFirstFamily e).subtype) (A * HasIntegralGrading _ e.H (-e.μ) 1 * A') →
      ∃ m m', L.harm e.H.L m' ∧ m' * m = 1 ∧ m' ∈ FiniteGrowthAlgebra.TaggedSlotIndex e.H _ (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) ∧ Support2 (e.w.V.comap (hFirstFamily e).subtype) (A * m) ∧
        Support2 (e.w.V.comap (hFirstFamily e).subtype) (m' * A')) (h : IsBoundedIsogeny D D d α) (h1 : IsBoundedIsogeny D D (p ^ N) (α * (e.δ ^ N)⁻¹)) (hjPos3 : 0 < j)
    (h2 : IsBoundedIsogeny D D (p ^ j) (α * e.δ ^ j * α⁻¹)) : ∃ Γ, Upper p e.H (FiniteGrowthAlgebra.hPrimeCase ⊤ e.μ) N Γ ∧ Γ.map e.frobeniusOnValuationRing = Γ ∧
      UniformPowerComparison e.w.V (netParams e (Γ * hCofWeight p e.H e.μ e.W ^ N) * netParams e F) ((p : ℂ) ^ (2 * N) • (netParams e F * ratMatrixToComplex α)) := by
  obtain ⟨u, hUCondition, dl⟩ := exists_torus_frobenius_relation hS f
  have hScaledDeltaPow : ∀ j, (p : ℂ) ^ j • (netParams e F * ratMatrixToComplex (e.δ ^ j)) = netParams e (torusElement2 e.H u * hCofWeight p e.H e.μ e.W) ^ j * netParams e F := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_smul, pow_succ e.δ, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← Matrix.smul_mul, ih, Matrix.mul_assoc,
        ← Matrix.mul_smul, dl, pow_succ, Matrix.mul_assoc]
  have hDeltaPowCondition := (pow_height_and_renaming f.del.1 f.del.2 N).1
  have hOppositePowProduct : netParams e (torusElement2 e.H u⁻¹ * hCofWeight p e.H (-e.μ) e.W) ^ j * netParams e (torusElement2 e.H u * hCofWeight p e.H e.μ e.W) ^ j = (p : ℂ) ^ (j + j) • 1 := by
    rw [← complexify_pow, ← complexify_pow, ← complexify_mul2, ← map_one6, ← complexify_pow_smul, smul_one_eq_diagonal]
    simp only [torusElement2, hCofWeight, diagonal_mul_diagonal, diagonal_pow]
    refine congrArg (netParams e ∘ diagonal) (funext fun i => ?_)
    have := abs_le.1 (abs_weight_dot_le_one2 e.toTaggedSlotIndex i)
    rw [Pi.pow_apply, Pi.pow_apply, ← mul_pow, mul_mul_mul_comm, ← Units.val_mul, ← FiniteGrowthAlgebra.SecondAuxIndex.selectCoordinateBlock_mul, inv_mul_cancel, ← pow_add, dotProduct_neg,
      show (1 - -(e.H.wt i ⬝ᵥ e.μ)).toNat + (1 - e.H.wt i ⬝ᵥ e.μ).toNat = 2 by omega, ← two_mul, pow_mul]
    simp [selectCoordinateBlock]
  obtain ⟨β, rfl⟩ : ∃ β, α = β * e.δ ^ N := ⟨_, by rw [mul_assoc α, admissible_inv_mul hDeltaPowCondition, mul_one]⟩
  rw [mul_assoc, admissible_mul_inv hDeltaPowCondition, mul_one] at h1
  have r := transport_mul_inv hS h1
  have l := mul_eq_one_comm.1 r
  have hConjugatedPow : conjugatedMatrix F S β * netParams e (torusElement2 e.H u * hCofWeight p e.H e.μ e.W) ^ j * conjugatedMatrix F S β⁻¹ = (p : ℂ) ^ j • conjugatedMatrix F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹) := by
    rw [conjugatedMatrix.eq_1 F S β⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (netParams e F), ← hScaledDeltaPow, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_intertwine hS h1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_inv_rev, mul_assoc β, pow_mul_comm, ← mul_assoc, mul_assoc β, mul_assoc (e.δ ^ j),
      admissible_mul_inv hDeltaPowCondition, mul_one, conjugatedMatrix, rat_cast_int_matrix_mulVec, rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have y2 : conjugatedMatrix F S β * netParams e (torusElement2 e.H u⁻¹ * hCofWeight p e.H (-e.μ) e.W) ^ j * conjugatedMatrix F S β⁻¹ = (p : ℂ) ^ j • conjugatedMatrix F S (β * e.δ ^ N * e.δ ^ j * (β * e.δ ^ N)⁻¹)⁻¹ :=
    smul_right_injective _ (projection_zero_of_neg_eigenvector (p := p) j) (by
      dsimp only
      rw [← mul_one (_ * _ * _), ← transport_mul_inv hS h2, ← mul_smul_comm, ← smul_mul_assoc, ← hConjugatedPow, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (conjugatedMatrix F S β),
        l, mul_one, mul_assoc (conjugatedMatrix F S β), hOppositePowProduct, mul_smul_comm, mul_one, smul_mul_assoc, r, smul_mul_assoc, one_mul, pow_add, mul_smul])
  have hForwardBound := supportedOn_weight_projector w hjPos3 l (abs_weight_dot_le_one2 e.toTaggedSlotIndex) u (hConjugatedPow ▸ Nat.cast_pow (α := ℂ) p j ▸ supportedOn_scaled_transport h2)
  have hInverseBound := supportedOn_weight_projector w hjPos3 l (fun i => by rw [dotProduct_neg, abs_neg]; exact abs_weight_dot_le_one2 e.toTaggedSlotIndex i) u⁻¹ (y2 ▸ Nat.cast_pow (α := ℂ) p j ▸ supportedOn_scaled_transport (admissible_inv h2))
  have a1 := Nat.cast_pow (α := ℂ) p N ▸ supportedOn_scaled_transport (F := F) (S := S) h1
  have a2 := Nat.cast_pow (α := ℂ) p N ▸ supportedOn_scaled_transport (F := F) (S := S) (admissible_inv h1)
  have hm := transport_hom_rep hS f h1
  rw [rat_cast_int_matrix_mulVec, ← Matrix.mul_assoc, ← mul_intertwine hS h1, Matrix.mul_assoc, two_mul, pow_add, mul_smul, ← Matrix.mul_smul, hScaledDeltaPow]
  let s := (hFirstFamily e).subtype.mapMatrix (m := Fin e.s.N)
  obtain ⟨A, a⟩ : ∃ A, s A = conjugatedMatrix F S β := ⟨of fun i j => ⟨_, transport_mem_fixed_field hS f h1 i j⟩, rfl⟩
  obtain ⟨A', a'⟩ : ∃ A, s A = conjugatedMatrix F S β⁻¹ := ⟨of fun i j => ⟨_, transport_mem_fixed_field hS f (admissible_inv h1) i j⟩, rfl⟩
  have pm : ∀ ν, HasIntegralGrading ℂ e.H ν 1 = s (HasIntegralGrading _ e.H ν 1) := fun ν => ((diagonal_map (map_zero _)).trans (by simp [HasIntegralGrading, apply_ite])).symm
  rw [← a] at r l hForwardBound hInverseBound a1 hm ⊢
  rw [← a'] at r l hForwardBound hInverseBound a2
  rw [pm, ← map_mul, ← map_mul] at hForwardBound hInverseBound
  obtain ⟨m, m', hMCondition, hMPrimeCondition, hPairRelation, hMBound, hMPrimeBound⟩ := K A A' (has_hom_rep_of_injective_map (hFirstFamily e).subtype.injective hm)
    (Matrix.map_injective (hFirstFamily e).subtype.injective (show s _ = s _ by rw [map_mul, r, map_one])) hForwardBound hInverseBound
  replace hMPrimeCondition : s m' * s m = 1 := by rw [← map_mul, hMPrimeCondition, map_one]
  replace hMBound : Support2 e.w.V (s A * s m) := map_mul s A m ▸ hMBound
  replace hMPrimeBound : Support2 e.w.V (s m' * s A') := map_mul s m' A' ▸ hMPrimeBound
  have fx : ∀ m i j, ((p : ℂ) ^ N • s m) i j ∈ hFirstFamily e := fun m i j => mul_mem (pow_mem (natCast_mem _ p) N) (m i j).2
  obtain ⟨Γ, c1, c2⟩ := toW (fx m') (by have := hMPrimeBound.mul a1; rwa [mul_smul_comm, mul_assoc, l, mul_one] at this)
  obtain ⟨Γ', finiteness_branch_of_auxiliary_results, -⟩ := toW (fx m) (by have := a2.mul hMBound; rwa [smul_mul_assoc, ← mul_assoc, l, one_mul] at this)
  have hMapUPow : torusElement2 e.H u ^ N = torusElement2 e.H (u ^ N) := N.rec (by simp [FiniteGrowthAlgebra.SecondAuxIndex.torusElement_one]) fun N ih => by rw [pow_succ, pow_succ, ih, FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul]
  refine ⟨Γ * torusElement2 e.H (u ^ N), bounded_of_scaled (Γ' := torusElement2 e.H (u ^ N)⁻¹ * Γ') ((FiniteGrowthAlgebra.homRep_map _ hMCondition).mul (FiniteGrowthAlgebra.homRep_map (complexEmbedding4 e) (FiniteGrowthAlgebra.SecondAuxIndex.torusElement_isHomogeneous (u ^ N))))
    (FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair hMPrimeCondition ((complexify_mul2 _ _).symm.trans (by rw [FiniteGrowthAlgebra.SecondAuxIndex.torusElement_mul_inv, map_one6]))) (FiniteGrowthAlgebra.mul_mem_graded_of_add_mem (fun i j c => ?_) (fun i j c => ?_) (FiniteGrowthAlgebra.SecondAuxIndex.lattice_add_mem2 _))
    (by rw [complexify_mul2, c1, smul_mul_assoc]; rfl) (by rw [complexify_mul2, finiteness_branch_of_auxiliary_results, mul_smul_comm]), ?_, _, _, hMBound, hMPrimeBound, ?_, ?_⟩
  · exact (congrArg (hFirstFamily e).subtype (hPairRelation i j c)).trans (map_zero _)
  · exact (congrArg (complexEmbedding4 e) (FiniteGrowthAlgebra.diagonal_mem_graded (zero_mem _) _ i j c)).trans (map_zero _)
  · rw [Matrix.map_mul, c2, ← hMapUPow, Matrix.map_pow, hUCondition]
  · exact FiniteGrowthAlgebra.SecondAuxIndex.mul_inv_pair hMPrimeCondition l
  · rw [← hMapUPow, mul_assoc Γ, ← Commute.mul_pow (commute_diagonal _ _), complexify_mul2 Γ, c1, complexify_pow, smul_mul_assoc, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc (s m'), ← Matrix.mul_assoc (_ * s m), mul_assoc, mul_eq_one_comm.1 hMPrimeCondition, mul_one]

end PureShimura2.FrobeniusChartsAndTransfer.On2
