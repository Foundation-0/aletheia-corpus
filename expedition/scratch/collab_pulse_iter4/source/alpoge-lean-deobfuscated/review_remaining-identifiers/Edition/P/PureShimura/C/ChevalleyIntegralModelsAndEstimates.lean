/- Reading edition
Lifts matched monomial pairs from residue fields to integral rings for standard weight
systems, and combines bounded fiber witnesses with these lifts to prove the estimates
proposition.
-/

import P.PureShimura.F.FrobeniusFixedSubringGeneration
import P.PureShimura.C.CoreDiagonalScalingSetup
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {Λ : AuxVar2 l} {ν μ : Fin l → ℤ}

variable (H R) in
def MatchedBasicDescends : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : SquareMatrix n k), MatchedBasic H w s s' → ∃ a a' : SquareMatrix n R, MatchedBasic H w a a'
theorem Std.dominanceTransferBound (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → IsGoodRing H R ∧ AdmissibleRing H R ∧ ControlAssignment H R ∧ MatchedBasicDescends H R := by
  obtain ⟨c1, c0, h1⟩ := σ.std_properties
  obtain ⟨c2, h2⟩ := exists_controlAssignment_of_factorial_unit (H := H)
  have := (Set.Finite.of_injOn (s := {w : IntLatticeAut l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.weight_equiv_ext (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose finiteness_branch_of_auxiliary_results h3 using fun w : {w : IntLatticeAut l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.fix_advice w.2
  obtain ⟨bound, h4⟩ := Finite.exists_le finiteness_branch_of_auxiliary_results
  refine ⟨c1 + c2 + bound, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, exists_weight_preimage h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : bound ≤ c1 + c2 + bound))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem IsGoodRing.level2 (γ : IsGoodRing H R) (δ : AdmissibleRing H R) (μ : ControlAssignment H R) {k : Type} [Field k] (φ : R →+* k)
    (dominanceTransferBound : ∀ w (s s' : SquareMatrix n k), MatchedBasic H w s s' → ∃ a a' : SquareMatrix n R, MatchedBasic H w a a') {g g' : SquareMatrix n k} (hm : harm H.L g)
    (e : g * g' = 1) (p : g' ∈ PrimeFieldClosure2 H k Λ) (p' : g' ∈ PrimeFieldClosure2 H k (Λ : Set _)ᶜ) : ∃ w a a', MatchedBasic H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.exists_upper_conj_weight_monomial (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (SecondAuxIndex.ones_coweight_regular γ.standard_statement) hm e p p'
  obtain ⟨u', hLeMul3, huSpec, -⟩ := γ'.G_le_units (upper_le_G u1)
  obtain ⟨r, -, r2, -⟩ := γ'.G_le_units (upper_le_G v1)
  choose b hb using γ.standard_statement.base.1
  choose a ha using fun j => SecondAuxIndex.exists_ne_zero_of_mul_eq_one (SecondAuxIndex.mul_inv_pair (SecondAuxIndex.mul_inv_pair huSpec e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (upper_le_G v1) (T_le_G (SecondAuxIndex.torusElement_mem_torus z))
  obtain ⟨t, t2, htSpec, -⟩ := γ'.G_le_units t1
  have h2 : WittMultiIndex H w _ := h1.mul (SecondAuxIndex.torus_weight_preserving (SecondAuxIndex.torusElement_mem_torus z))
  have e2 := SecondAuxIndex.mul_inv_pair (SecondAuxIndex.mul_inv_pair huSpec e) htSpec
  have hMulMem := ((γ'.G_le_heightSubmodule (upper_le_G u1)).1.mul hm).mul (γ'.G_le_heightSubmodule t1).1
  rw [← mul_assoc (u * g)] at e2 hMulMem
  have hInvComm := mul_eq_one_comm.1 e2
  have s : MatchedBasic H w _ _ := ⟨e2, hMulMem, h2, fun i j c p q => by
    have hWtNe : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) hWtNe
    obtain rfl : a c = i := by_contra fun f => ha c (h1.mapVector hWtNe q _ f)
    rw [SecondAuxIndex.torusElement2, mul_diagonal, p, SecondAuxIndex.unitPow_single, hz]⟩
  obtain ⟨d, d', s'⟩ := dominanceTransferBound w _ _ s
  refine ⟨w, d, d', s', (MatchedBasic.model_hom_ext_of_projection (δ.map φ) (exists_weight_preimage h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have hMemG : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ PrimeFieldClosure2 H k Λ := fun a _ b => mulVec_mem_supportedOn_of_graded (γ'.G_le_heightSubmodule a).2 b (SecondAuxIndex.lattice_add_mem2 Λ)
  have := mul_mem (conj_mem_group_of_weight_permutation (δ.map φ) (hMulMem.inv2 e2) hInvComm (h2.inv2 e2) (exists_weight_preimage (h2.inv2 e2) hInvComm) (fun b f => by
    obtain ⟨a, ha⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one hInvComm b
    exact not_not.1 (mt (h2.inv2 e2 a b) ha) ▸ by_contra fun z => ha (mem_stabilizer_iff_entries_zero.1 (mul_mem (hMemG t2) (mul_mem p (hMemG hLeMul3))) a b z f)) hLeMul3) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), htSpec, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 huSpec, one_mul] at this
theorem exists_finite_coset_reps {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : FrobeniusLiftDatum p φ)
include w
theorem FrobeniusLiftDatum.scaleParameter {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.upper_companion.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem FrobeniusLiftDatum.exists_lt_pow_dvd_sub (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.upper_companion.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.upper_companion.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.upper_companion.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, hOneLeZ2, y, dvd_of_hat_eq_zero⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * dvd_of_hat_eq_zero⟩
end
theorem estimates_of_bounded_fibers (fiberWitnesses : LatticeModel.boundedFiberWitnesses) : FrobeniusChartsAndTransfer.UnitOrbitFiniteness := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.dominanceTransferBound
  refine (FrobeniusLiftNormalForm.exists_bound_large_primes_good_reduction fiberWitnesses s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := frobeniusLiftDatum_of_loc fiberWitnesses e
  have γ := (hc e.W (w.scaleParameter (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 hLeMul3 => ?_, exists_finite_coset_reps ⟨fun x x' => ∃ g : SquareMatrix e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z hOneLeZ2 y dvd_of_hat_eq_zero using fun a b => w.exists_lt_pow_dvd_sub (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.frobeniusOnValuationRing a b - g a b)
    obtain ⟨g', -, -, hgSpec⟩ := γ.G_le_units g1
    have hNuBound : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.standard_statement.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [FrobeniusChartsAndTransfer.diagScale, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, hInvSpec⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (FrobeniusChartsAndTransfer.diagScale p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.upper_companion.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (hNuBound k)).1, fun k => (abs_le.1 (hNuBound k)).2⟩, fun a b => ⟨z a b, hOneLeZ2 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [hInvSpec, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', hgSpec, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (dvd_of_hat_eq_zero a b)))
  exact co e.W (.id _) e.frobeniusOnValuationRing N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (hLeMul3 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end PureShimura2.FiniteGrowthAlgebra
