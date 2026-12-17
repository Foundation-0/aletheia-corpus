/- Reading edition
Shows coordinate covers evaluate to one and cross ratios agree, recovers hyperelliptic
congruence data from split gadgets, and uses étale partitions of unity to prove a
dichotomy between unit sums and mod-p congruence.
-/

import P.PureShimura.P.PadicChartAndGaugeBasicLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A Datum2
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex ThetaRatioCoordinates)
open MvPolynomial (X)
open Ideal (mem_span_singleton)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {M L L' : ℕ} {α : SquareMatrix D.n ℚ} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
  {y : Vec2 D.n ℝ} {γ : IntGL D.n}

theorem coord_cover_eval_one {a : LevelStructure2 e L} {ξ E i f} (c : ThetaRatioCoordinates a i f) (u : a.On2 ξ y E) : ξ (f i) = 1 :=
  Subtype.ext (((c _ _ _ u).2 i).trans (div_self (c _ _ _ u).1.2.1))
theorem cross_ratio_eq {a : LevelStructure2 e L} {b : LevelStructure2 e L'} {ξ baseHom2 E E' i f i' f'} (g : γ ∈ D.level2 3) (c : ThetaRatioCoordinates a i f) (c' : ThetaRatioCoordinates b i' f')
    (u : a.On2 ξ y E) (u' : b.On2 baseHom2 (act2 γ y) E') (l l') : ξ (f l) * baseHom2 (f' l') = ξ (f l') * baseHom2 (f' l) := by
  obtain ⟨s, -, h⟩ := ((𝒞.base 3 three_pos dvd_rfl).1.sep y (mem_domain_of_inChart (inChart_of_onChart u)) _ (mem_domain_of_inChart (inChart_of_onChart u'))).2 ⟨γ, g, rfl⟩
  refine Subtype.ext (show (ξ (f l) : ℂ) * baseHom2 (f' l') = ξ (f l') * baseHom2 (f' l) from ?_)
  rw [(c _ _ _ u).2, (c _ _ _ u).2, (c' _ _ _ u').2, (c' _ _ _ u').2]
  ring_nf
  rw [congrFun h l, congrFun h l', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring
theorem norm_le_max (h3 : 3 < p) (l : 3 ∣ L) {a b : LevelStructure2 e L} {ξ baseHom2 Γ} (k : κ ∈ levelCongruenceSet D p 3) (t : IsSplitGadget e 0 a b κ α y ξ baseHom2 Γ) :
    ∃ γ ∈ D.level2 3, α = castMap2 γ :=
  exists_congruence_of_height t.1 (Nat.coprime_one_left p) three_pos (finiteness_branch_of_auxiliary_results h3) (padic_mem_levelSet_of_pPower t.1 (eqv_of_congr three_pos (sameValueAt_trans (congr_of_dvd4 l t.2.1) (by
    rw [adelic_map_one]; exact k.2.1))))
theorem mem_level_and_eq_of_residuallyEqual (h3 : 3 < p) (c : M.Coprime p) {a : LevelStructure2 e (3 * M)} {ξ baseHom2 E E'} (g : γ ∈ D.level2 3) (u : a.On2 ξ y E)
    (u' : a.On2 baseHom2 (act2 γ y) E') (n : ResiduallyEqual ξ baseHom2) : γ ∈ D.level2 (3 * M) ∧ ξ = baseHom2 ∧ E' * ratMatrixToComplex (castMap2 γ) = E := by
  have g' := (((e.exists_iterated_contraction.expTower M 0 c).1 y y (chartClose_refl (inChart_of_onChart u))).2 γ g (chartClose_symm (subFamily_of_residue_eq u u' n))).1
  have v := chart_of_action g' u'
  obtain rfl := ((a.additional_joint_input_proof ξ y E u y).1 (chartClose_refl (inChart_of_onChart u))).unique ⟨⟨E, u⟩, ResiduallyEqual.refl2⟩ ⟨⟨_, v⟩, n⟩
  exact ⟨g', rfl, onChart_matrix_unique h3 (dvd_mul_right _ _) v u⟩
theorem congruent_mod_p_reduction {R : Type} [CommRing R] {ξ baseHom2 : R →+* e.w.V} (h : ∀ s, (p : e.w.V) ∣ ξ s - baseHom2 s) : ResiduallyEqual ξ baseHom2 := fun s => by
  obtain ⟨w, h⟩ := h s
  rw [show (ξ s - baseHom2 s : ℂ) = p * w from congrArg Subtype.val h, map_mul]
  exact (mul_le_of_le_one_right' (e.w.V.valuation_le_one w)).trans_lt e.w.lt
theorem exists_partition_of_unity_etale (hEtaleIdempotent : EtaleDiagonalIdempotent) {a : LevelStructure2 e L} (m : a ∈ e.𝒜 L) {i f} (c : ThetaRatioCoordinates a i f) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ (T : Type) [CommRing T] (x x' : a.R →+* T), (∀ j, (p : T) ∣ x (f j) - x' (f j)) →
      ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s) := by
  obtain ⟨h, hm, hEtaSpec⟩ := e.approxData.eta L a m i f c
  obtain ⟨n, b, b', s1, k⟩ := hEtaleIdempotent _ _ _ hEtaSpec
  choose u hu using fun l => Ideal.Quotient.mk_surjective (b l)
  choose u' hu' using fun l => Ideal.Quotient.mk_surjective (b' l)
  refine ⟨n, u, u', mem_span_singleton.1 (Ideal.Quotient.eq.1 (by simp only [map_sum, map_mul, hu, hu', s1, map_one])),
    fun T _ x x' o s => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)⟩
  let q := fun x : a.R →+* T => Ideal.quotientMap (pIdeal p T) x (PureShimura2.IsPrimrecBoundedIndex.span_le_comap x)
  have r : (Set.range fun j => Ideal.Quotient.mk (pIdeal p a.R) (f j)) ⊆ ↑((q x).eqLocus (q x')) := by
    rintro _ ⟨j, rfl⟩
    exact Ideal.Quotient.eq.2 (mem_span_singleton.2 (o j))
  have r' : q x h⁻¹.1 = q x' h⁻¹.1 := left_inv_eq_right_inv (a := q x h.1) (by rw [← map_mul, h.inv_mul, map_one]) (by
    rw [show q x h.1 = q x' h.1 from Subring.closure_le.2 r hm, ← map_mul, h.mul_inv, map_one])
  have := k _ (q x) (q x') (RingHom.ext fun z => Subring.closure_le.2 (Set.insert_subset r' r) z.2) (Ideal.Quotient.mk _ s)
  simp only [← hu, ← hu', q, Ideal.quotientMap_mk] at this
  simp only [map_mul, map_sum, map_sub, this]
theorem dvd_sum_or_congruent {R T : Type} [CommRing R] [CommRing T] [IsLocalRing T] {n : ℕ} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1)
    {x x' : R →+* T} (k : ∀ s, (p : T) ∣ (∑ l, x (u l) * x' (u' l)) * (x s - x' s)) :
    (p : T) ∣ ∑ l, x (u l) * x' (u' l) ∨ ∀ s, (p : T) ∣ x s - x' s := by
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (∑ l, x (u l) * x' (u' l))).symm.imp (fun v => v.dvd_mul_right.1 ?_)
    fun v s => v.dvd_mul_left.1 (k s)
  convert dvd_sub (Finset.dvd_sum (s := Finset.univ) fun l _ => (k (u' l)).mul_left (x (u l)))
    ((p_dvd_map_of_p_dvd x h).mul_left (∑ l, x (u l) * x' (u' l))) using 1
  generalize hε : ∑ l, x (u l) * x' (u' l) = ε
  simp only [mul_left_comm _ ε, ← Finset.mul_sum, mul_sub (x _), Finset.sum_sub_distrib, hε, map_sub, map_sum, map_mul, map_one]
  ring
theorem exists_partition_dichotomy (hEtaleIdempotent : EtaleDiagonalIdempotent) (h3 : 3 < p) (c : M.Coprime p) {a : LevelStructure2 e (3 * M)} (m : a ∈ e.𝒜 _) : ∃ (n : ℕ) (u u' : Fin n → a.R),
    (p : a.R) ∣ ∑ l, u l * u' l - 1 ∧ ∀ γ ∈ D.level2 3, ∀ ξ baseHom2 y E E', a.On2 ξ y E → a.On2 baseHom2 (act2 γ y) E' →
      (p : e.w.V) ∣ ∑ l, ξ (u l) * baseHom2 (u' l) ∨ γ ∈ D.level2 (3 * M) ∧ ξ = baseHom2 ∧ E' * ratMatrixToComplex (castMap2 γ) = E := by
  obtain ⟨i, f, o, -⟩ := e.approxData.fn _ a m
  obtain ⟨n, u, u', h, k⟩ := exists_partition_of_unity_etale hEtaleIdempotent m o
  refine ⟨n, u, u', h, fun γ g ξ baseHom2 y E E' v v' => (dvd_sum_or_congruent h (k _ ξ baseHom2 fun j => ?_)).imp_right fun w => mem_level_and_eq_of_residuallyEqual h3 c g v v' (congruent_mod_p_reduction w)⟩
  have := cross_ratio_eq g o o v v' j i
  rw [coord_cover_eval_one o v, coord_cover_eval_one o v', mul_one, one_mul] at this
  rw [this, sub_self]
  exact dvd_zero _

theorem sector_and_auxiliary_inputs (hEtaleIdempotent : EtaleDiagonalIdempotent) : TorsionReductionRigidity := of_forall_large_prime fun D 𝒞 p _ e _ h3 M c a m A _ j pa κ k => by
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨fun b _ x x' g i f i' f' P o o' r r' => sub_eq_zero.1 (eq_zero_of_dvd_all_pow pa fun n => ?_), ?_⟩
  · have := P n (X (.inl (f r)) * X (.inr (.inl (f' r'))) - X (.inl (f r')) * X (.inr (.inl (f' r)))) fun α y ξ baseHom2 Γ _ t => by
      obtain ⟨γ, g, rfl⟩ := norm_le_max h3 l k t
      obtain ⟨-, -, E, E', u, u', -⟩ := t
      simp [val, cross_ratio_eq g o o' u (mulVec_castInt_eq γ y ▸ u') r r']
    simpa [val] using this
  obtain ⟨n, u, u', h, s⟩ := exists_partition_dichotomy hEtaleIdempotent h3 c m
  refine ⟨n, u, u', h, fun x x' g P v _ => ?_⟩
  have key : ∀ G, (∀ ξ, congruentModAwayFromP (3 * M) κ 1 → val e a a e.ι ξ ξ 1 G = 0) → val e a a j x x' g G = 0 := fun G w => eq_zero_of_dvd_all_pow pa fun i => by
    have q : ∀ (B : Type) [CommRing B] (j : e.W →+* B) x x' g, val e a a j x x' g
        ((∑ l, X (.inl (u l)) * X (.inr (.inl (u' l)))) ^ i * G) = (∑ l, x (u l) * x' (u' l)) ^ i * val e a a j x x' g G :=
      fun B _ j x x' g => by simp [val, MvPolynomial.eval₂_sum]
    refine (v.pow i).dvd_mul_left.1 (q A j x x' g ▸ P i _ fun α y ξ baseHom2 Γ _ t => ?_)
    obtain ⟨γ, g, rfl⟩ := norm_le_max h3 l k t
    obtain ⟨-, t, E, E', o, o', z⟩ := t
    rw [q]
    obtain d | ⟨g', rfl, d⟩ := s γ g ξ baseHom2 y E E' o (mulVec_castInt_eq γ y ▸ o')
    · exact (pow_dvd_pow_of_dvd d i).mul_right _
    obtain rfl : Γ = 1 := Matrix.map_injective e.w.V.subtype_injective (left_cancel_of_onChart o (by
      beta_reduce
      rw [← z, d, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, mul_zero, pow_zero, one_smul]))
    rw [w ξ (sameValueAt_trans (sameValueAt_symm t) (congruent_one_of_mem_congruence g' fact_prime)), mul_zero]
    exact dvd_zero _
  refine ⟨RingHom.ext fun r => sub_eq_zero.1 ?_, Matrix.ext fun i i' => sub_eq_zero.1 ?_, by_contra fun z => ?_⟩
  · have := key (X (.inl r) - X (.inr (.inl r))) fun _ _ => by simp [val]
    rwa [val, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X] at this
  · have := key (X (.inr (.inr (i, i'))) - if i = i' then 1 else 0) fun _ _ => by by_cases z : i = i' <;> simp [val, one_apply, z]
    by_cases z : i = i' <;> simpa [val, one_apply, z] using this
  · simpa [val] using key 1 fun _ w => (z w).elim

end PureShimura2.FrobeniusChartsAndTransfer
