/- Reading edition
Proves group-membership facts for inverses and ring maps, integrality and small-valuation
closure for local matrices, and that left and right matrix actions on Witt-type data
compose correctly.
-/

import P.PureShimura.A.AdelicCoercionsAndGrowthArithmetic
import P.PureShimura.C.ChevalleySubgroupsAndBasicRelations

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
section
variable {n l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l}
theorem exists_constant_bound (σ : FiniteGrowthAlgebra.Std H) (F : Type) [Field F] [CharZero F] : FiniteGrowthAlgebra.TaggedIndex H F :=
  σ.hRelation3 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
theorem inv_mem_and_mul_inv (σ : FiniteGrowthAlgebra.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : SquareMatrix n F} (h : g ∈ FiniteGrowthAlgebra.G H Λ A) :
    g⁻¹ ∈ FiniteGrowthAlgebra.G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 := by
  obtain ⟨g', a, b, c⟩ := (exists_constant_bound σ F).G_le_units h
  rw [inv_eq_right_inv b]
  exact ⟨a, b, c⟩
theorem map_mem_group2 {R R' : Type} [CommRing R] [CommRing R'] (h2 : IsUnit (2 : R)) (φ : R →+* R') {A : Subring R} {A' : Subring R'}
    (hA : ∀ a ∈ A, φ a ∈ A') {g : SquareMatrix n R} (h : g ∈ FiniteGrowthAlgebra.G H Λ A) : g.map φ ∈ FiniteGrowthAlgebra.G H Λ A' :=
  (sup_le (FiniteGrowthAlgebra.add_bound_le_pow fun ν u a b => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_tensorPow φ ν u).symm ▸ FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T ν (hA _ a) (hA _ b))))
    (FiniteGrowthAlgebra.unipotentSubmonoid_le fun i a b x c => Submonoid.mem_comap.2 ((FiniteGrowthAlgebra.mapMatrix_root φ h2 i x).symm ▸ FiniteGrowthAlgebra.rootElt_mem_G a b (hA _ c))) :
      FiniteGrowthAlgebra.G H Λ A ≤ (FiniteGrowthAlgebra.G H Λ A').comap φ.mapMatrix) h
end
section
variable {p n : ℕ} (e : Loc p)
def Loc.I (g : SquareMatrix n e.K) : Prop := ∀ i j, g i j ∈ e.W
def Loc.S (g : SquareMatrix n e.K) : Prop := ∀ i j, e.v.ν (g i j).1 < 1
variable {e} {g g' : SquareMatrix n e.K}
theorem Loc.I.mul (h : e.I g) (h' : e.I g') : e.I (g * g') := fun i j => sum_mem fun k _ => mul_mem (h i k) (h' k j)
theorem Loc.I.pow (h : e.I g) (k : ℕ) : e.I (g ^ k) := by
  induction k with
  | zero => exact fun i j => by rw [pow_zero, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  | succ k ih => exact pow_succ g k ▸ ih.mul h
theorem Loc.S.i (h : e.S g) : e.I g := fun i j => (e.hMemIff14 _).2 (h i j).le
theorem Loc.S.mul (h : e.I g) (h' : e.S g') : e.S (g * g') := fun i j => e.lowerTail.1 (by
  rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => e.lowerTail.2 ?_
  rw [Subfield.coe_mul, map_mul]
  exact (mul_le_of_le_one_left (e.v.ν.nonneg _) ((e.hMemIff14 _).1 (h i k))).trans_lt (h' k j))
theorem Loc.nu2 (e : Loc p) {m : ℕ} (h : m.Coprime p) : e.v.ν m = 1 := by
  obtain ⟨_, j, hj⟩ := e.cp
  rw [hj, map_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 h.symm]
theorem Loc.eq_zero_of_zsmul_eq_zero (e : Loc p) (h : 2 < p) : IsUnit (2 : e.W.toSubring) := by
  have : e.v.ν 2 = 1 := by exact_mod_cast e.nu2 ((Nat.coprime_primes Nat.prime_two e.v.hp.1).2 h.ne)
  exact IsUnit.of_mul_eq_one ⟨2⁻¹, (e.hMemIff14 _).2 (show e.v.ν 2⁻¹ ≤ 1 by rw [map_inv₀, this, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ two_ne_zero))
theorem Loc.weightLevelSet (e : Loc p) (n : ℕ) : ∃ f : SquareMatrix n e.K → Fin n × Fin n → Fin p, ∀ g g', e.I g → e.I g' → g.map e.σ = g →
    g'.map e.σ = g' → f g = f g' → e.S (g - g') := by
  haveI := Fact.mk e.v.hp.1
  have : ∀ a : e.K, ∃ r : Fin p, a ∈ e.W → e.σ a = a → e.w.V.valuation (a - (r : ℕ)) < 1 := fun a => by
    by_cases h : a ∈ e.W ∧ e.σ a = a
    · let π := IsLocalRing.residue e.w.V
      have z : ∀ x, π x = 0 ↔ e.w.V.valuation x < 1 := fun x =>
        (IsLocalRing.residue_eq_zero_iff x).trans (e.w.V.valuation_lt_one_iff x)
      haveI : CharP (IsLocalRing.ResidueField e.w.V) p := (CharP.charP_iff_prime_eq_zero e.v.hp.1).2
        ((map_natCast π p).symm.trans ((z p).2 e.w.lt))
      have h1 : π ⟨a, h.1⟩ ^ p = π ⟨a, h.1⟩ := by
        rw [← map_pow, eq_comm, ← sub_eq_zero, ← map_sub, z]
        have := (e.v.fr a).2 ((e.hMemIff14 _).1 h.1)
        rw [← e.hK.1, h.2] at this
        exact e.lowerTail.2 this
      obtain ⟨r, hr⟩ : π ⟨a, h.1⟩ ∈ (ZMod.castHom dvd_rfl (IsLocalRing.ResidueField e.w.V)).fieldRange :=
        (bot_le : (⊥ : Subfield _) ≤ _) ((Subfield.mem_bot_iff_pow_eq_self _ p).2 h1)
      refine ⟨⟨r.val, r.val_lt⟩, fun _ _ => (z (⟨a, h.1⟩ - r.val)).1 ?_⟩
      rw [map_sub, map_natCast, ← hr, ZMod.castHom_apply, ZMod.natCast_val, sub_self]
    · exact ⟨⟨0, e.v.hp.1.pos⟩, fun a b => (h ⟨a, b⟩).elim⟩
  choose r hr using this
  refine ⟨fun g i => r (g i.1 i.2), fun g g' a a' b b' c i j => e.lowerTail.1 ?_⟩
  have h1 := hr _ (a i j) (congrFun (congrFun b i) j)
  rw [show r (g i j) = r (g' i j) from congrFun c (i, j)] at h1
  simpa using Valuation.map_sub_lt _ h1 (hr _ (a' i j) (congrFun (congrFun b' i) j))
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P : CoordinateFamily e}
theorem mulRight_mulRight (η η') : (P.rightMulA η).rightMulA η' = P.rightMulA (η * η') := congrArg (CoordinateFamily.mk P.y · P.E) (Matrix.mul_assoc _ _ _)
theorem mulRight_one : P.rightMulA 1 = P := congrArg (CoordinateFamily.mk P.y · P.E) (Matrix.mul_one _)
theorem mulLeft_mulLeft (g g') : (P.survives g').survives g = P.survives (g * g') := congrArg (CoordinateFamily.mk P.y P.a) (by
  rw [Matrix.map_mul, Matrix.mul_assoc]; rfl)
theorem mulLeft_one2 : P.survives 1 = P := congrArg (CoordinateFamily.mk P.y P.a) (by rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])
theorem FieldInequalityAt.nsmul_eq_zero_of_mem_kernel (hModelBound7 : E.SourceSlot D) {c x h} (a : FieldInequalityAt P c x h) (u : IsUnit h) {α : SquareMatrix D.n ℚ} (k : P.E * normProduct.ratMatrixToComplex α = P.E) : α = 1 := by
  obtain ⟨-, -, Q, ⟨d, -, β, ⟨-, -, β', -, e1, -⟩, -, -, hInner⟩, -, E₀, on, hAlgProj⟩ := a
  have h1 : E₀ * normProduct.ratMatrixToComplex (β * α - β) = 0 := by
    rw [← Matrix.one_mul E₀, ← nonsing_inv_mul h ((isUnit_iff_isUnit_det _).1 u), Matrix.mul_assoc _ h, ← hAlgProj, Matrix.mul_assoc,
      show normProduct.ratMatrixToComplex (β * α - β) = normProduct.ratMatrixToComplex (β * α) - normProduct.ratMatrixToComplex β from map_sub (Rat.castHom ℂ).mapMatrix _ _, rat_cast_int_matrix_mulVec, Matrix.mul_sub,
      ← Matrix.mul_assoc Q.E, hInner, k, sub_self, Matrix.mul_zero]
  have h2 : β * α - β = 0 := Matrix.ext fun i j => congrFun (hModelBound7 (fun i => (β * α - β) i j) fun y hy => funext fun k => by
    have := congrFun (((c.fr _ _ _ on).2.1.2.2.1 fun i => normProduct.ratMatrixToComplex (β * α - β) i j).1 (funext fun i => congrFun (congrFun h1 i) j) y hy) k
    refine Complex.ofReal_injective (Eq.trans ?_ this)
    simp [complexAdjoint, ad, permutationTags, countable_algebraicClosure_rat, mulVec, dotProduct, Matrix.sum_apply]) i
  rw [← Matrix.one_mul α, ← e1, Matrix.mul_assoc, sub_eq_zero.1 h2]

omit [Fact p.Prime] in
theorem embed2 (grp : compatibleLevelsExist) (red : AdaptedPolynomialBasis) (formRelation_main_properties : tubeRelationProperties) (galoisConjugation_of_inputs : galoisConjugationProperties) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : RationalImageAndCanonicalHeightBound := fun D C g hg => by
  obtain ⟨c1, -, grp⟩ := grp D C g hg
  obtain ⟨c2, -, red⟩ := red D C g hg
  obtain ⟨cFst, -, formRelation_main_properties⟩ := formRelation_main_properties D C g hg
  obtain ⟨cSnd, -, galoisConjugation_of_inputs⟩ := galoisConjugation_of_inputs D C g hg
  refine ⟨c1 + c2 + cFst + cSnd + g.s.N * g.s.N + 2, by omega, fun p _ e eg hc P b γ ⟨_, ⟨h, hW, hu, _, m0⟩, _, hPCond, hPSpec, _⟩ => ?_⟩
  have gi := ((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2
  obtain ⟨r1, r2, hRed⟩ := red p e eg (by omega)
  obtain ⟨n1, hnProp⟩ := formRelation_main_properties p e eg (by omega)
  replace galoisConjugation_of_inputs := galoisConjugation_of_inputs p e eg (by omega) 1
  subst eg
  rw [pow_one, pow_one] at galoisConjugation_of_inputs
  have σ := e.hH.1
  have hMulInv : ∀ a ∈ e.hImageMem4, a * a⁻¹ = 1 := fun a h => mul_nonsing_inv a ((isUnit_iff_isUnit_det _).1 (gi a h).1)
  have ex : ∀ η ∈ e.hImageMem4, IntegralChangeOfBasis (P.rightMulA η) P → ∃! j, j ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FormAlgebra (P.rightMulA η) (P.survives j) := fun η a r =>
    let ⟨_, m, _⟩ := (hnProp _ _ _ m0).2.2.1 η a
    ((hnProp _ _ _ m).2.2.2.2.1 _ _ _ m0).2 r
  have mu : ∀ {η j η' j'}, HasLocalProductExpansion P η j → HasLocalProductExpansion P η' j' → HasLocalProductExpansion P (η * η') (j * j') := fun a a' => ⟨(gi _ a.1).2.2 _ a'.1,
    mul_mem a.2.1 a'.2.1, mulRight_mulRight (P := P) _ _ ▸ mulLeft_mulLeft (P := P) _ _ ▸
      (n1 _ _ ((n1 _ _ a.2.2).2.2.1 _ a'.1)).2.1 _ (.inl ((n1 _ _ a'.2.2).2.2.2.1 _))⟩
  have un : ∀ {η j j'}, HasLocalProductExpansion P η j → HasLocalProductExpansion P η j' → j = j' := fun a a' => (ex _ a.1 (a.2.2.1.eventual_base_mem P.E)).unique a.2 a'.2
  refine ⟨?_, fun η j s => ⟨fun η' j' s' => ⟨mu s s', fun k => un s (k ▸ s'), fun k => ?_⟩, fun k => ?_⟩,
    fun η a r => (ex η a ((r2 _ _).2 r).1).exists.imp fun _ h => ⟨a, h⟩⟩
  · obtain ⟨_, _, _, _, -, a, -, y', u, u', E, m, l, q⟩ := hPSpec
    exact ⟨hPCond.1, y', u, u', E, m, l, ((r2 _ _).2 (((r2 _ _).2 (r1 _ a.2.1).1).2.1 _ (.inr ((r2 _ _).1 q)))).1⟩
  · subst k
    have h1 := (n1 _ _ ((n1 _ _ s.2.2).2.1 _ (.inl (n1 _ _ s'.2.2).1))).2.2.1 _ (gi _ s'.1).2.1
    rw [mulRight_mulRight, mulRight_mulRight, hMulInv _ s'.1, mulRight_one] at h1
    obtain ⟨-, c, x, a, -⟩ := m0
    have u : IsUnit (h.map e.K.subtype) := hu.map e.K.subtype.mapMatrix
    have m := (gi _ s.1).2.2 _ (gi _ s'.1).2.1
    obtain ⟨c', x', h', a'⟩ := (hRed _ _ _ _ a).1 _ m
    obtain ⟨k, -, hkFst, hkSnd⟩ := (hRed _ _ _ _ a).2.2.2.2 _ m _ _ _ a'
    have u' : IsUnit h' := isUnit_of_mul_isUnit_left (hkSnd ▸ u)
    obtain ⟨_, -, α, -, -, e1, e2⟩ := (n1 _ _ h1).2.2.2.2 _ _ _ _ _ _ a' a u' (by
      rwa [hkSnd, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u'), Matrix.one_mul])
    rw [a.nsmul_eq_zero_of_mem_kernel (model_bound_of_growth_and_coordinates D _ hg e.hundred_le_lam).1 u e2, adelic_map_one, Matrix.one_mul, show (P.rightMulA _).a = P.a * _ from rfl, ‹P.a = 1›,
      Matrix.one_mul] at e1
    rw [← Matrix.one_mul η', e1, Matrix.mul_assoc, mul_eq_one_comm.1 (hMulInv _ s'.1), Matrix.mul_one]
  · have hγ := mem_good_of_mem_levelSet (e := e) hPCond
    obtain ⟨h', m, k₁, b₁, rfl⟩ := (hnProp _ _ _ m0).2.2.1 η s.1
    obtain ⟨e1, k₂, b₂, e2⟩ := ((hnProp _ _ _ m).2.2.2.2.1 _ _ _ ((hnProp _ _ _ m0).2.2.2.1 j s.2.1)).1 s.2.2
    have hjMemG : j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring := by
      rw [← Matrix.mul_one j, ← (inv_mem_and_mul_inv σ hW).2.1, ← Matrix.mul_assoc, e2]
      exact mul_mem (mul_mem (mul_mem hW b₁) b₂) (inv_mem_and_mul_inv σ hW).1
    have hMapJEq : j.map e.σ = j := by
      have h1 := ((((galoisConjugation_of_inputs _).2 _ (((galoisConjugation_of_inputs P).2 _ hPSpec).2.1 η s.1)).1 _ _ (((galoisConjugation_of_inputs P).2 _ hPSpec).2.2.1 j)).2.2 s.2.2)
      have h2 := (n1 _ _ h1).2.2.1 _ (gi _ hγ).2.1
      rw [mulRight_mulRight, mulRight_mulRight, ← Matrix.mul_assoc, ← k, Matrix.mul_assoc, hMulInv _ hγ, Matrix.mul_one,
        show ((P.rightMulA γ).survives _).rightMulA γ⁻¹ = ((P.rightMulA γ).rightMulA γ⁻¹).survives _ from rfl, mulRight_mulRight, hMulInv _ hγ, mulRight_one] at h2
      exact un ⟨s.1, map_mem_group2 two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) s.2.1, h2⟩ s
    have hPowProp : ∀ m : ℕ, HasLocalProductExpansion P (η ^ (m + 1)) (j ^ (m + 1)) := fun m => by
      induction m with
      | zero => rwa [zero_add, pow_one, pow_one]
      | succ m ih => rw [pow_succ, pow_succ j]; exact mu ih s
    have I : ∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, e.I g := fun g h => FiniteGrowthAlgebra.G_entries_mem (e.eq_zero_of_zsmul_eq_zero (by omega)) h
    obtain ⟨f, hf⟩ := e.weightLevelSet e.s.N
    obtain ⟨i, i', ne, hi⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (p ^ (e.s.N * e.s.N) + 1) => f (j ^ i.1)) (by simp)
    wlog lt : i'.1 < i.1 generalizing i i'
    · exact this i' i ne.symm hi.symm (by have := Fin.val_ne_of_ne ne; omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt lt
    have hMapJPowEq : ∀ m : ℕ, (j ^ m).map e.σ = j ^ m := fun m => (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) hMapJEq)
    have h3 := Loc.S.mul (I _ (inv_mem_and_mul_inv σ (pow_mem hjMemG i'.1)).1) (hf _ _ ((I j hjMemG).pow _) ((I j hjMemG).pow _) (hMapJPowEq _) (hMapJPowEq _) hi)
    rw [hm, add_assoc, pow_add, Matrix.mul_sub, ← Matrix.mul_assoc, (inv_mem_and_mul_inv σ (pow_mem hjMemG i'.1)).2.2, Matrix.one_mul] at h3
    refine ⟨hjMemG, hMapJEq, ?_, m + 1, m.succ_pos, le_trans (show m + 1 ≤ p ^ (e.s.N * e.s.N) by have := i.2; omega) (Nat.pow_le_pow_right (by omega)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 2))), hPowProp m, Commute.pow_left k _, fun a a' => ?_⟩
    · rw [hMapJEq] at e1
      exact ((congrArg (· * j) e1).trans (by rw [Matrix.mul_assoc, (inv_mem_and_mul_inv σ hjMemG).2.2, Matrix.mul_one])).symm
    · rw [← pow_sub_one_mul a.pos.ne']
      exact Loc.S.mul (h3.i.pow _) h3 a a'

end PureShimura2.LatticeModel
