/- Reading edition
Studies the preimage of the integral lattice under a compatible linear map. The relative
index of this preimage inside subgroups cut out by vanishing theta functions is bounded
via a nonzero homogeneous polynomial relation.
-/

import P.Periods.D.DegreeBoundsForLinearFibers
import P.Periods.C.CompactIntersectionsAndLatticeIndex
import P.Periods.D.DualLatticeIndicesAndThetaDimension
import P.Periods.E.EvenThetaLevelProjectiveImmersion
import P.Periods.S.SymplecticProjectionsAndLatticeDenominators
import P.Periods.S.SymplecticEmbeddingOfProjectionRanges

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix MvPolynomial

variable {g c N δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)}

noncomputable def latticePreimage (T : V (Fin c) →ₗ[ℝ] V (Fin g)) : AddSubgroup (V (Fin c)) :=
  (integerPointSubgroup g).comap T.toAddMonoidHom

theorem mem_latticePreimage {a : V (Fin c)} : a ∈ latticePreimage T ↔ ∃ l, T a = localShiftPoint l :=
  exists_congr fun _ => eq_comm

namespace IsIntegralSymplecticEmbedding

theorem latticePreimage_le_integral (h : IsIntegralSymplecticEmbedding Ω Ω' T) : latticePreimage T ≤ integerPointSubgroup c := fun a ⟨l, hl⟩ =>
  (h.integral a l hl.symm).imp fun _ => Eq.symm

theorem scaled_lattice_mem_and_dual_preimage (h : IsIntegralSymplecticEmbedding Ω Ω' T) (he : IsSymplecticProjection Ω e) (δ₀ : δ ≠ 0)
    (hLattice10 : ∀ l, ∃ l', δ • e (localShiftPoint l) = localShiftPoint l') (range : LinearMap.range T = LinearMap.range e) :
    (∀ l, δ • localShiftPoint l ∈ latticePreimage T) ∧ ∀ b ∈ dualLattice2 (latticePreimage T), ∃ l, T b = e (localShiftPoint l) := by
  let D := ((integerPointSubgroup g).map (δ • e).toAddMonoidHom).comap T.toAddMonoidHom
  have le (y) (hy : y ∈ D) : ∃ l, y = localShiftPoint l := by
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := hy
    exact (hLattice10 l).elim fun l' hl' => h.integral y l' (hl.symm.trans hl')
  have key {x} (hx : IsDualLatticeVector D x) : δ • x ∈ latticePreimage T := by
    refine mem_latticePreimage.2 (exists_int_pair_of_integral_symp fun l => ?_)
    obtain ⟨a, ha⟩ := range.ge ⟨δ • localShiftPoint l, rfl⟩
    obtain ⟨y, hy⟩ := range.le ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := hx a ⟨_, ⟨l, rfl⟩, (map_nsmul e δ _).symm.trans ha.symm⟩
    refine ⟨-n, ?_⟩
    rw [← h.form, ha, ← he.adjoint, ← hy, he.idempotent, hy, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right] at hn
    rw [sym_antisymm, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, hn, Int.cast_neg]
  refine ⟨fun l => key fun y hy => (le y hy).elim fun l' k => ⟨_, k ▸ sym_latticePoint l l'⟩, fun b hb => ?_⟩
  obtain ⟨_, ⟨l, rfl⟩, hl⟩ := mem_lattice_of_mem_symp_bidual le (x := δ • b) fun x hx => (hb _ (key hx)).elim fun n hn => ⟨-n, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, sym_smul_right] at hn ⊢
    rw [sym_antisymm, mul_neg, hn, Int.cast_neg]⟩
  exact ⟨l, nsmul_right_injective δ₀ (hl.trans (map_nsmul T δ b)).symm⟩

theorem exists_homogeneous_chart_numerator (hPos22 : CellAssignment Ω) (h : IsIntegralSymplecticEmbedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • localShiftPoint l ∈ latticePreimage T) (L : (LayeredIndex (Fin g) N → ℂ) →ₗ[ℂ] (Option (Option (Fin c)) → ℂ)) :
    ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (relationDegree2 c N * (integerPointSubgroup c).relIndex (dualLattice2 (latticePreimage T))) ∧
      ∀ a, eval (L (trivialAbelianVariety N Ω (T a))) Q = 0 := by
  have J₀ := (dual_relIndex_ne_zero_and_sq_le δ₀ h.latticePreimage_le_integral exponent).1
  obtain ⟨R, hR, hi⟩ := PolyIntegerPoints.exists_independent_homogeneous_family (κ := Option (Fin c))
    (((c + 1) * N ^ 2) ^ c * (integerPointSubgroup c).relIndex (dualLattice2 (latticePreimage T)))
  rw [Fintype.card_option, Fintype.card_fin] at hR
  rw [relationDegree2, mul_assoc]
  refine PolyIntegerPoints.exists_relation_of_dependent_evals (fun a => L (trivialAbelianVariety N Ω (T a))) hR hi fun hi => ?_
  have form (u) := IsWeightedAutomorphic.eval (N := N) (Ω := Ω) (x := fun a => L (trivialAbelianVariety N Ω a)) (w := 1) (fun v => by
    have e : (fun a => L (trivialAbelianVariety N Ω a) v) =
        ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => trivialAbelianVariety N Ω a b := by
      funext x
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [mul_comm]
    rw [e]
    exact Finset.sum_induction _ _ (fun _ _ => IsWeightedAutomorphic.add) IsWeightedAutomorphic.topPath fun b _ =>
      (IsWeightedAutomorphic.const _).mul (isSection_theta_const hPos22 hN b)) (hR u)
  obtain ⟨A, hA⟩ := h.linear
  have e := card_le_of_independent_periodic_family h.siegelProof hN N₀ (mul_ne_zero c.succ_ne_zero (mul_ne_zero
    (by positivity : ((c + 1) * N ^ 2) ^ c ≠ 0) J₀)) δ₀ h.latticePreimage_le_integral exponent
    (fun u => by
      simpa only [Fintype.prod_unique] using IsHolomorphicAtIdentity.abelianProd h.siegelProof (α := Unit) (fun _ => hPos22) (fun _ => (form u).holomorphic)
        (fun _ => T) (fun _ => A) (fun _ => hA) fun a b => by rw [Fintype.sum_unique, h.form])
    (fun u l hl => funext fun a => by
      obtain ⟨m, hm⟩ := mem_latticePreimage.1 hl
      rw [← congrFun ((form u).period m) (T a)]
      simp only [translateWitt, map_add, map_smul, hm, ← h.form]) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm c.succ,
    mul_pow _ (_ * _), mul_right_comm, ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) c.succ_ne_zero)

theorem relIndex_le_of_theta_vanishing (hPos22 : CellAssignment Ω) (h : IsIntegralSymplecticEmbedding Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, δ • localShiftPoint l ∈ latticePreimage T) {S : Set (V (Fin g) → ℂ)} (hS : ∀ F ∈ S, IsWeightedAutomorphic N Ω 1 F)
    {H : AddSubgroup (V (Fin c))} (hH : ∀ a, a ∈ H ↔ ∀ F ∈ S, F (T ((N : ℝ) • a)) = 0) (le : latticePreimage T ≤ H)
    (finite : (latticePreimage T).relIndex H ≠ 0) : (latticePreimage T).relIndex H ≤
      relationDegree2 c N * (integerPointSubgroup c).relIndex (dualLattice2 (latticePreimage T)) := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  obtain ⟨f, L, embeds, hL, hf⟩ := h.exists_transported_theta_immersion hPos22 hN N₀ δ₀ fun l => mem_latticePreimage.1 (exponent l)
  obtain ⟨P, hP⟩ := h.siegelProof.exists_differential_equiv_rat
  let φ : V (Fin c) →+ (Fin c → ℂ) ⧸ L := (QuotientAddGroup.mk' L).comp
    (P.toLinearEquiv.toAddMonoidHom.comp (DistribSMul.toAddMonoidHom _ (N : ℝ)))
  have hφ (a) : φ a = (remaining_condition Ω' ((N : ℝ) • a) : (Fin c → ℂ) ⧸ L) := hP ▸ rfl
  have ker : φ.ker = latticePreimage T := AddSubgroup.ext fun a => by
    simp only [AddMonoidHom.mem_ker, hφ, QuotientAddGroup.eq_zero_iff, hL, map_smul, mem_latticePreimage,
      smul_right_inj N₁]
  have hSurjScaled (z) : ∃ a, z = remaining_condition Ω' ((N : ℝ) • a) := ⟨(N : ℝ)⁻¹ • P.symm z, by simp [N₁, ← hP]⟩
  have card : (latticePreimage T).relIndex H = Nat.card (H.map φ) := ker ▸ AddSubgroup.relIndex_ker ..
  have fin : (H.map φ : Set ((Fin c → ℂ) ⧸ L)).Finite := Nat.finite_of_card_ne_zero (card ▸ finite)
  refine (card.trans (Set.ncard_eq_toFinset_card _ fin)).trans_le (embeds.card_le_of_linearIndependent2 (fun M => ?_)
    (S := {s | (fun a => s ⬝ᵥ trivialAbelianVariety N Ω a) ∈ S}) fun z => ?_)
  · refine (h.exists_homogeneous_chart_numerator hPos22 hN N₀ δ₀ exponent M).imp fun Q hQ => ⟨hQ.1, hQ.2.1, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := hSurjScaled z
    obtain ⟨κ, -, hκ⟩ := hf ((N : ℝ) • a)
    rw [hκ, map_smul, eval_smul_of_isHomogeneous hQ.2.1, hQ.2.2, mul_zero]
  · obtain ⟨a, rfl⟩ := hSurjScaled z
    obtain ⟨κ, hKappaMem, hκ⟩ := hf ((N : ℝ) • a)
    rw [Set.Finite.mem_toFinset, ← hφ, SetLike.mem_coe, ← AddSubgroup.mem_comap, AddSubgroup.comap_map_eq, ker,
      sup_eq_left.2 le, hH, hκ]
    simp only [dotProduct_smul, smul_eq_zero_iff_right hKappaMem]
    refine ⟨fun k s hs => k _ hs, fun k F hF => ?_⟩
    obtain ⟨s, hs⟩ := hPos22.span_bounded_elements_eq_top hN N₀ (F := F) (by simpa using (hS F hF).holomorphic) (by simpa using (hS F hF).period)
    obtain rfl : F = fun a => s ⬝ᵥ trivialAbelianVariety N Ω a := hs.trans (funext fun a => by simp [dotProduct, theta_const_eq_translate hPos22])
    exact k s hF

end IsIntegralSymplecticEmbedding

theorem theta_vanishing_subgroup_near_rational : ThetaZeroSubgroupProjectionBound := by
  intro g N Ω H S hPos22 hN N₀ hS hH
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have closed : IsClosed (H : Set (V (Fin g))) := by
    rw [show (H : Set _) = ⋂ F ∈ S, {x | F x = 0} from Set.ext fun x => by simp [hH]]
    exact isClosed_biInter fun F hF => isClosed_eq (hS F hF).holomorphic.continuous2 continuous_const
  have period (l) : (N : ℝ) • localShiftPoint l ∈ H := (hH _).2 fun F hF => by
    simpa [translateWitt, ex_ne_zero, (hH _).1 H.zero_mem F hF] using congrFun ((hS F hF).period l) 0
  let W : Submodule ℝ (V (Fin g)) :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ H}
      add_mem' := fun {a b} ha hb t => smul_add t a b ▸ add_mem (ha t) (hb t)
      zero_mem' := fun t => by simp
      smul_mem' := fun s v hWitness t => (smul_smul t s v).symm ▸ hWitness _ }
  obtain ⟨e, he, hW⟩ := exists_symplectic_projection_onto hPos22 W fun v hWitness w hw t => (hH _).2 fun F hF =>
    IsHolomorphicAtIdentity.eq_zero_on_complex_direction (hS F hF).holomorphic hw (fun s => (hH _).1 (hWitness s) F hF) t
  have mem (x) : e x ∈ H := one_smul ℝ (e x) ▸ (hW _).1 (he.idempotent x) 1
  have low (l) : (N : ℝ) • (localShiftPoint l - e (localShiftPoint l)) ∈ H := by
    rw [smul_sub, ← map_smul]
    exact sub_mem (period l) (mem _)
  obtain ⟨δ, δ₀, hδ⟩ := he.exists_denominator_of_discrete fun K hK => by
    refine ((finite_inter_compact_of_no_lines (H := H ⊓ e.ker.toAddSubgroup)
      (closed.inter e.ker.closed_of_finiteDimensional) (fun v hWitness => ((hW v).2 fun t => (hWitness t).1).symm.trans ?_)
      (hK.image (continuous_const_smul (N : ℝ)))).preimage (smul_right_injective _ N₁).injOn).subset ?_
    · simpa using (hWitness 1).2
    · rintro _ ⟨k, l, rfl⟩
      exact ⟨⟨low l, by simp [he.idempotent]⟩, _, k, rfl⟩
  have hLattice10 (l) : ∃ l', δ • (LinearMap.id - e : _ →ₗ[ℝ] _) (localShiftPoint l) = localShiftPoint l' := (hδ l).elim fun l' hl =>
    ⟨(δ : ℤ) • l + (-1 : ℤ) • l', by
      rw [latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, ← hl]
      simp [sub_eq_add_neg, Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨c, hc, Ω', T, hT, range⟩ := he.id_sub.exists_subvariety_of_projection hPos22 δ₀ hLattice10
  obtain ⟨exponent, dual⟩ := hT.scaled_lattice_mem_and_dual_preimage he.id_sub δ₀ hLattice10 range
  let H' := H.comap ((N : ℝ) • T).toAddMonoidHom
  have le : latticePreimage T ≤ H' := fun a ⟨l, hl⟩ => (congrArg ((N : ℝ) • · ∈ H) hl).mp (period l)
  have finite := relIndex_ne_zero4 δ₀ (H := H')
    (closed.preimage ((N : ℝ) • T).continuous_of_finiteDimensional) (fun v hWitness => by
      obtain ⟨y, hy⟩ := range.le ⟨v, rfl⟩
      have zero : T v = 0 := ((hW _).2 fun t => by simpa [H', smul_smul, N₁] using hWitness (t * (N : ℝ)⁻¹)).symm.trans
        (by simp [← hy, he.idempotent])
      have form (b) : sym v b = 0 := by rw [← hT.form, zero, sym_antisymm, sym_zero_right, neg_zero]
      ext i
      · simpa [sym] using form (0, Pi.single i 1)
      · simpa [sym] using form (Pi.single i 1, 0)) le exponent
  have upper := hT.relIndex_le_of_theta_vanishing hPos22 hN N₀ δ₀ exponent hS (H := H') (fun a => by rw [map_smul]; exact hH _) le finite
  obtain ⟨J₀, lower⟩ := dual_relIndex_ne_zero_and_sq_le δ₀ hT.latticePreimage_le_integral exponent
  replace lower := lower.trans (AddSubgroup.relIndex_le_of_le_right (L := H')
    (fun b hb => (dual b hb).elim fun l hl => (congrArg ((N : ℝ) • · ∈ H) hl).mpr (low l)) finite)
  have bound : (latticePreimage T).relIndex H' ≤ relationDegree2 g N ^ 2 := by
    refine upper.trans ((Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right ((sq _).symm.trans_le (lower.trans upper))
      (Nat.pos_of_ne_zero J₀))).trans ((sq _).symm.trans_le ?_))
    unfold relationDegree2
    gcongr
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨e, he, mem, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := range.ge ⟨(N : ℝ)⁻¹ • x, rfl⟩
  replace ha : (N : ℝ) • T a = x - e x := by simp [ha, smul_sub, N₁]
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero finite) bound
  obtain ⟨l, hl⟩ := mem_latticePreimage.1 (nsmul_mem ((latticePreimage T).nsmul_relIndex_mem (K := H')
    ((congrArg (· ∈ H) ha).mpr (sub_mem hx (mem x)))) d)
  exact ⟨l, by rw [← ha, ← hl, hd, mul_nsmul, map_nsmul, map_nsmul, smul_comm (N : ℝ), smul_comm (N : ℝ)]⟩

end PeriodLatticeRealization
