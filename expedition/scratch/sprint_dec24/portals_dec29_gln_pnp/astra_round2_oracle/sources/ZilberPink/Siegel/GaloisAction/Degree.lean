import ZilberPink.Siegel.GaloisAction.Action
import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.Part01

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.SiegelHeightBound
open SiegelZilberPink.ScaleAuxiliaryFunction (K0)

theorem rank_le {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem ext_aut (aut : F.ComplexAutomorphismExtension₂) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem un_eq_of_dvd_sub (t0 : ThetaCharacteristicShift) {M l : ℕ} (l0 : 0 < l) (c₀ : LevelCharacteristic g M) (τ : Pt g) {a b : SymplecticIntVec g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : un l c₀ τ a = un l c₀ τ b := by
  rw [un, un, uC_two_mul_eq_th, uC_two_mul_eq_th, th_same t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem zC_two_mul_eq_ex_zpow {l : ℕ} (n : ℤ) : zC (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [zC, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev LevelTwistData (g M l : ℕ) := Fin (8 * M ^ 2) × (SymplecticIndex g × SymplecticIndex g → Fin (32 * l ^ 2))
def tw {M l : ℕ} (c₀ : LevelCharacteristic g M) (τ : Pt g) (d : LevelTwistData g M l) (a : SymplecticIntVec g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * un l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem exists_datum_map_un_eq_tw (smk : MarkingOfThetaConjugate) (t0 : ThetaCharacteristicShift) {M l : ℕ} (lv : IsGoodLevelWithMarking g M) (l0 : 0 < l) {c₀ : LevelCharacteristic g M} {τ : Pt g}
    (h : τ ∈ siegel g) (n0 : thetaNull₂ M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (ratio M c₀ τ c) = ratio M c₀ τ c) : ∃ d : LevelTwistData g M l, ∀ a, σ (un l c₀ τ a) = tw c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have p8 : 0 < 8 * M ^ 2 := by positivity
  have pL : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := smk g M lv σ c₀ τ h τ h n0 z r
  have z1 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (ex_prim p8).pow_eq_one
  replace hk := hk l _ pL dvd_rfl
  generalize u _ = A at hk
  have b0 : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k p8⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (b0 _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, tw, ← pow_eq_pow_mod k z1]
  refine congrArg _ (un_eq_of_dvd_sub t0 l0 _ _ (cong_vec (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (b0 _)]
  exact Int.dvd_self_sub_emod

theorem deg_of (smk : MarkingOfThetaConjugate) (aut : F.ComplexAutomorphismExtension₂) (t0 : ThetaCharacteristicShift) : EmbeddingCountDegreeBound := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G mo X2 l0 ⟨⟨s1, s2, n1, n2, ez, eu⟩, rt, sy⟩
  have pL : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨pL.ne'⟩
  have pr := ex_prim pL
  have al : Algebra.IsAlgebraic (K0 T) L := mo.basis.isAlgebraic_field
  have cK : Countable (K0 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have cL : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (K0 T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [rt, rt, zC_two_mul_eq_ex_zpow, zC_two_mul_eq_ex_zpow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : SymplecticIntVec g → L) τ, (∀ a, G.j (U a) = un l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ThetaNullArithmetic.fin_range U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact un_eq_of_dvd_sub t0 l0 _ _ fun i => ⟨b i, by simp⟩)
  have f3 := ((f1.union (f2 _ _ fun a => (sy a).1)).union (f2 _ _ fun a => (sy a).2)).to_subtype
  let E := IntermediateField.adjoin (K0 T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (K0 T) := by
    rw [IntermediateField.adjoin_adjoin_left, Gen.K, ← Set.union_assoc, ← Set.union_assoc]
  have dE : FiniteDimensional (K0 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have dK : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := rank_le (D := Fin (32 * l ^ 2) × LevelTwistData g M l × LevelTwistData g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = tw c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = tw c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := ext_aut aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := exists_datum_map_un_eq_tw smk t0 lv l0 s1 n1 (σ := s) (ez ▸ fx _) fun c => (eu c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := exists_datum_map_un_eq_tw smk t0 lv l0 s2 n2 (σ := s) (ez ▸ fx _) fun c => (eu c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, rt, zC_two_mul_eq_ex_zpow, map_zpow₀, e],
        fun a h => by rw [hs, (sy a).1, hd], fun a h => by rw [hs, (sy a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (K0 T) E K, (Module.finrank_mul_finrank (K0 T) E K).ge.trans ?_⟩
  have b1 : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have b2 : Fintype.card (LevelTwistData g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left b1 _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (mo.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2)))

end SiegelZilberPink.MarkingGaloisAction
