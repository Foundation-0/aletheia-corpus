/- Reading edition
Proves closure properties of scaled group membership under products, ring maps and
iterated Frobenius twists, plus cancellation and conjugation lemmas used to transport
pairs of frames.
-/

import P.PureShimura.D.DeformationPairForwardSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
open Transfer4 (queryKey)
open FiniteGrowthAlgebra.ChevalleyLocal (G_map)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p} {L M N N' d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N}
  {P P' Q Q' : CoordinateFamily e} {A B : Type} [CommRing A] [CommRing B] {Γ Γ' : SquareMatrix e.s.N A}
theorem mem_level_three_of_coprime_approx (h3 : 3 < p) {j : ℕ} {κ} (h : ∀ M : ℕ, M.Coprime p → ∃ α, IsBoundedIsogeny D D (p ^ j) α ∧ congruentModAwayFromP M (auxWidth p α) κ ∧ auxWidth p α ∈ levelCongruenceSet D p 3) :
    κ ∈ levelCongruenceSet D p 3 := by
  choose! α u v w using h
  choose! A hA using fun M c => (absoluteHeight_iff.1 (u M c)).2.2.2.2.1
  have p0 : p ^ j ≠ 0 := pow_ne_zero _ fact_prime.ne_zero
  haveI : NeZero (p ^ j * p ^ j) := ⟨mul_ne_zero p0 p0⟩
  let cl : ℕ → SquareMatrix D.n (ZMod (p ^ j * p ^ j)) := fun M => (A M).map Int.cast
  obtain ⟨c, hc⟩ : ∃ c, ∀ M : ℕ, M.Coprime p → ∃ M' : ℕ, M'.Coprime p ∧ M ∣ M' ∧ cl M' = c := by
    by_contra! z
    choose m s t using z
    exact t _ _ (Nat.Coprime.prod_left fun c _ => s c) (Finset.dvd_prod_of_mem m (Finset.mem_univ _)) rfl
  have key : ∀ M M' : ℕ, M.Coprime p → M'.Coprime p → cl M = cl M' → ∃ Z, queryKey Z = ((1 : ℕ) : ℚ) • ((α M)⁻¹ * α M') := fun M M' s s' t => by
    obtain ⟨B, hB⟩ := (absoluteHeight_iff.1 (u M s)).2.2.2.2.2
    choose Z hDataZ using fun a b => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun₂ t a b)
    have q : ((p ^ j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 p0
    have : α M' = α M + ((p ^ j : ℕ) : ℚ) • queryKey (of Z) := Matrix.ext fun a b => mul_left_cancel₀ q (by
      have h1 : ((A M a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M s) a b
      have h2 : ((A M' a b : ℤ) : ℚ) = _ * _ := congrFun₂ (hA M' s') a b
      have h3 := congrArg (Int.cast : ℤ → ℚ) (hDataZ a b)
      rw [Int.cast_sub, h1, h2, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h3
      show _ = _ * (α M a b + _ * (Z a b : ℚ))
      linear_combination h3)
    exact ⟨1 + B * of Z, ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans (show queryKey 1 + queryKey _ = _ by
      rw [castIntMatrix_one, castIntMatrix_mul, hB, this, mul_add, admissible_inv_mul (u M s), Nat.cast_one, one_smul, smul_mul_assoc, mul_smul_comm])⟩
  obtain ⟨M₀, c₀, -, t₀⟩ := hc 1 (Nat.coprime_one_left p)
  have i := padic_inv_eq_of_admissible (p := p) (u M₀ c₀) ▸ levelSet_inv_mem h3 (w M₀ c₀)
  rw [← one_mul κ, ← padic_mul_inv_of_admissible (u M₀ c₀), mul_assoc]
  refine levelSet_mul_mem (w M₀ c₀) (levelSet_three_of_mem_closure h3 fun M _ s => ?_)
  obtain ⟨M', s', l, t⟩ := hc M s
  obtain ⟨-, g1, g2, hComp10, -⟩ := absoluteHeight_iff.1 (isogeny_trans (admissible_inv (u M₀ c₀)) (u M' s'))
  obtain ⟨γ, m, q⟩ := exists_congruence_of_height (absoluteHeight_iff.2 ⟨one_pos, g1, g2, hComp10, key _ _ c₀ s' (t₀.trans t.symm), by
    rw [Matrix.mul_inv_rev, inv_eq_left_inv (admissible_mul_inv (u M₀ c₀))]; exact key _ _ s' c₀ (t.trans t₀.symm)⟩) (Nat.coprime_one_left p)
    three_pos (finiteness_branch_of_auxiliary_results h3) (adelic_map_mul (p := p) _ _ ▸ levelSet_mul_mem i (w M' s'))
  exact ⟨γ, m, congruentMod_iff_entry_bounds.2 fun z => by
    rw [← q, adelic_map_mul]
    exact (entry_bound_sub_self (norm_nonneg _)).computable_nat_mul ((congruentMod_iff_entry_bounds.1 (v M' s') z).mono (norm_natCast_le_of_dvd z l)) (norm_nonneg _) (entry_bound_one_of_mem_levelSet i)
      ((congruentMod_iff_entry_bounds.1 (v M' s') z).symm.entry_bound_one_of_close (norm_natCast_le_one5 z _) (entry_bound_one_of_mem_levelSet (w M' s')))⟩
theorem mul40 (h : neatCompatibleMonoid e N Γ) (h' : neatCompatibleMonoid e N' Γ') : neatCompatibleMonoid e (N + N') (Γ * Γ') := fun F _ _ f =>
  let ⟨g, u, t⟩ := h F f; let ⟨g', u', t'⟩ := h' F f
  ⟨g * g', mul_mem u u', by rw [Matrix.map_mul, t, t', smul_mul_smul_comm, pow_add]⟩
theorem scaledMem_map (h : neatCompatibleMonoid e N Γ) (τ : A →+* B) : neatCompatibleMonoid e N (Γ.map τ) := fun F _ _ f => h F (f.comp τ)
theorem scaledMem_zero_of_mem_group (t : IsUnit (2 : A)) (h : Γ ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : neatCompatibleMonoid e 0 Γ := fun _ _ _ f =>
  ⟨_, G_map f t (fun _ _ => trivial) h, by rw [pow_zero, one_smul]⟩
theorem scaledMem_one_pairElement : neatCompatibleMonoid e 1 (hCofWeight p e.H e.μ A) := fun F _ _ f =>
  have z : (p : F) ≠ 0 := Nat.cast_ne_zero.2 fact_prime.ne_zero
  ⟨_, FiniteGrowthAlgebra.T_le_G (FiniteGrowthAlgebra.torusElt_mem_T (-e.μ) (u := Units.mk0 _ z) trivial trivial), by
    rw [pScaling_map, hCofWeight, Transfer4.WeightedLieData.scale2, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (abs_weight_dot_le_one e.toTaggedSlotIndex i)
    rw [Pi.smul_apply, Units.val_zpow_eq_zpow_val, Units.val_mk0, smul_eq_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ z,
      dotProduct_neg, Int.toNat_of_nonneg (by omega)]
    rfl⟩
theorem scaledMem_iterate2 {φ : A →+* A} (h : neatCompatibleMonoid e 1 Γ) (N : ℕ) : neatCompatibleMonoid e N (iterate_shifted_ack_le φ Γ N) := by
  induction N with
  | zero => exact fun _ _ _ f => ⟨1, one_mem _, by rw [pow_zero, one_smul]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩
  | succ N i => exact mul40 (scaledMem_map i φ) h
def IntegralDescent (e : Environment D 𝒞 p) : Prop := ∀ k : SquareMatrix e.s.N e.W, Lie.isAutomorphismMatrix e.H.L k → e.C (k.map e.W.subtype) ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ → k ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤
theorem evalRight (k : consistentBlockSum KeyAssumptions) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) : consistentBlockSum IntegralDescent := (k.conj2 ((uniform_of_everyAtom aut).conj2 (uniform_of_everyAtom FiniteGrowthAlgebra.kernel_generators))).mono
  fun e ⟨κ, ⟨c, l, 𝒟, _, u⟩, _, l', v⟩ k a m => by
  let j := e.K.subtype.comp e.W.subtype
  have o := withinBounds_of_map (e := e) κ.output l (A := ⊤) (.id _) fun _ => trivial
  have t : IsUnit (2 : e.W) := .of_mul_eq_one_right _ (κ.hRelation3 κ.hasFrobenius).eq_zero_of_zsmul_eq_zero
  have w := u _ o
  have w' := u ℂ (withinBounds_of_map κ.output l j fun _ => trivial)
  rw [(v _ ⊤ (withinBounds_of_map κ.output l' (.id e.W) fun _ => trivial)).1] at w
  rw [(v _ ⊤ (withinBounds_of_map κ.output l' j fun _ => trivial)).1] at w'
  clear u v
  obtain ⟨δ, ⟨h, k₀, m₀, s⟩, -⟩ := (w k).1 a
  obtain ⟨δ', ⟨h', k₁, m₁, s'⟩, -⟩ := (w 1).1 (isLatticeAutomorphism_one (Λ := ⊤)).1
  have q : ∀ {δ : SquareMatrix e.s.N ℤ} {k k₀ : SquareMatrix e.s.N e.W}, (c.factorial : e.W) • k = δ.map Int.cast * k₀ →
      (c.factorial : ℂ) • k.map j = δ.map Int.cast * k₀.map j := fun {δ k k₀} s => by
    have := (congrArg (·.map j) s).trans Matrix.map_mul
    convert this using 2 <;> ext <;> simp
  obtain rfl := ((w' (k.map j)).1 (map_ringHom2 (Λ := ⊤) ⟨a, fun _ _ _ => trivial⟩ j).1).unique ⟨h, _, G_map j t (fun _ _ => trivial) m₀, q s⟩
    ⟨h', _, mul_mem (G_map j t (fun _ _ => trivial) m₁) m, by
      rw [← mul_assoc, ← q s', Matrix.map_one _ (map_zero j) (map_one j), smul_mul_assoc, one_mul]; rfl⟩
  obtain ⟨-, -, k₂, m₂, i⟩ := κ.rel _ ⊤ (.id _) (fun _ => trivial) k₁ m₁
  obtain ⟨b, -, o⟩ := o
  rw [← mul_one (δ.map _), ← i, ← mul_assoc, ← s', smul_mul_assoc, smul_mul_assoc, one_mul] at s
  exact smul_left_cancel_of_isRegular (IsUnit.of_mul_eq_one_right _ o).isRegular s ▸ mul_mem m₂ m₀
def conjugationProp (e : Environment D 𝒞 p) : Prop := ∀ d (α : SquareMatrix D.n ℚ) y (E : EnvironmentMatrix e), IsBoundedIsogeny D D d α → auxWidth p α ∈ levelCongruenceSet D p 3 → normProduct.Frame e.s y E →
  ∃ g : SquareMatrix e.s.N ℂ, g ∈ FiniteGrowthAlgebra.G e.H ⊤ (⊤ : Subring ℂ) ∧ E * ratMatrixToComplex α = g * E
theorem constantCoeff_map_frobenius_pow (r : IsRegularCoweight e.toLoc) (G : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)) (N : ℕ) :
    (G.map (r.φ₁ ^ N : _ →+* _)).map constantCoeff = (G.map constantCoeff).map (e.frobeniusOnValuationRing ^ N : _ →+* _) := by
  induction N with
  | zero => rfl
  | succ N i => rw [← map_pow_map_eq_map_pow_succ, ← map_pow_map_eq_map_pow_succ, ← i]; exact Matrix.ext fun _ _ => (DFunLike.congr_fun (frobenius_comp_constantCoeff r) _).symm
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
theorem mem_group_of_mul_left {F : Type} [CommRing F] (j : e.W →+* F) {g h : SquareMatrix e.s.N F} (u : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (v : g * h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [← mul_assoc, mul_eq_one_comm.1 i, one_mul] using mul_mem m v
theorem mem_group_of_mul_right {F : Type} [CommRing F] (j : e.W →+* F) {g h : SquareMatrix e.s.N F} (u : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (v : h * g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  obtain ⟨-, -, g', m, i⟩ := κ.rel _ ⊤ j (fun _ => trivial) g u
  simpa only [mul_assoc, i, mul_one] using mul_mem v m
theorem slotDegree (j : e.W →+* A) : IsUnit (2 : A) := .of_mul_eq_one_right _ ((κ.hRelation3 κ.hasFrobenius).map j).eq_zero_of_zsmul_eq_zero
theorem scaledMem_of_relation {γ : SquareMatrix e.s.N e.W} {h h'} (u : h ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (u' : h' ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤)
    (t : h' * γ.map e.W.subtype = (p : e.K) ^ N • h) : neatCompatibleMonoid e N γ := fun F _ _ f => by
  have i : Function.Injective f := (injective_iff_map_eq_zero _).2 fun w z => eq_zero_of_forall_pow_dvd2 κ.hasFrobenius fun n =>
    (ValuationRing.dvd_total _ w).resolve_right fun s => by simpa [z, fact_prime.ne_zero] using map_dvd f s
  have s := congrArg (fun M => (h'⁻¹ * M).map (IsFractionRing.lift i : e.K →+* F)) t
  simp only [← mul_assoc, (κ.inv_mem4 u').2.1, one_mul, mul_smul_comm] at s
  refine ⟨_, G_map (IsFractionRing.lift i) eq_zero_of_zsmul_eq_zero (fun _ _ => trivial) (mul_mem (κ.inv_mem4 u').2.2 u), Matrix.ext fun a b => ?_⟩
  exact (IsFractionRing.lift_algebraMap i _).symm.trans ((congrFun₂ s a b).trans
    (by rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]; rfl))
variable (congruent_to_one_in_group : CongruentToOneInGroup e)
include congruent_to_one_in_group
theorem scaledMem_of_pair (u : 𝔞.b ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : neatCompatibleMonoid e N 𝔞.Γ ∧ neatCompatibleMonoid e 1 𝔞.G := by
  obtain ⟨_, _, γ, w, w', t, -, ⟨g₀, α, α', β, β', rfl, h, -, -, s, -, s'⟩, -⟩ := 𝔞.ok
  have n : ∀ k : SquareMatrix e.s.N (FormalCoordinateData 1 e.W), isLatticeAutomorphism e.H ⊤ k ∧ k.map constantCoeff = 1 → neatCompatibleMonoid e 0 k := fun k h => scaledMem_zero_of_mem_group (κ.slotDegree C) (congruent_to_one_in_group _ C k h.1
    fun i j z => not_isUnit_zero (congrFun₂ (show (k - 1).map constantCoeff = 0 from (constantCoeff.mapMatrix.map_sub k 1).trans
      (sub_eq_zero.2 (h.2.trans (map_one _).symm))) i j ▸ z.map constantCoeff : IsUnit ((0 : SquareMatrix e.s.N e.W) i j)))
  have b := h β (by simp)
  have g : neatCompatibleMonoid e 0 g₀ := fun F _ _ f => by
    obtain ⟨g, m, q⟩ := κ.scaledMem_of_relation (N := 1) w.1 (mul_mem u (frobenius_map_mem_group w.1)) (w.2.2.trans (by rw [pow_one])) F f
    obtain ⟨g', m', q'⟩ := scaledMem_one_pairElement (e := e) F f
    rw [Matrix.map_mul, q', smul_mul_assoc] at q
    exact ⟨_, κ.mem_group_of_mul_left f m' (smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 fact_prime.ne_zero)) q ▸ m), by rw [pow_zero, one_smul]⟩
  rw [s, s', ← inv_map (bounded_det2 b.1)]
  exact ⟨zero_add N ▸ mul40 (n β' (h β' (by simp))) (scaledMem_map (κ.scaledMem_of_relation w.1 w'.1 t) C), mul40 scaledMem_one_pairElement (mul40 (mul40
    (scaledMem_map (n _ ⟨nonsing_inv b.1, by rw [inv_map (bounded_det2 b.1), b.2, inv_one]⟩) _) (scaledMem_map g C)) (n α (h α (by simp))))⟩
theorem mem_group_of_congruent {u v : SquareMatrix e.s.N e.w.V} (a : isLatticeAutomorphism e.H ⊤ u) (b : isLatticeAutomorphism e.H ⊤ v) (c : FiniteGrowthAlgebra.EntrywiseCongrMod (maximalIdeal _) u v)
    (h : v.map e.w.V.subtype ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) : u.map e.w.V.subtype ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
  rw [← nonsing_inv_mul_cancel_right v u (bounded_det2 b), Matrix.map_mul]
  refine mul_mem (G_map _ (κ.slotDegree e.ι) (fun _ _ => trivial) (congruent_to_one_in_group _ e.ι _ (bounded_mul4 a (nonsing_inv b)) fun i j => ?_)) h
  rw [← mul_nonsing_inv v (bounded_det2 b), ← sub_mul, mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (c i l)
end KeyAssumptions
theorem twistedPower_conj (κ : KeyAssumptions e) {g b h : SquareMatrix e.s.N e.K} (u : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) (N : ℕ) :
    e.iteratedTwist (g * b * (g.map e.σ)⁻¹) N (g * h) = g * e.iteratedTwist b N h := by
  induction N with
  | zero => rfl
  | succ N i => rw [Loc.iteratedTwist, i, Matrix.map_mul, ← mul_assoc, mul_assoc _ _ (g.map _), (κ.inv_mem4 (frobenius_map_mem_group u)).2.1, mul_one, mul_assoc, Loc.iteratedTwist]
theorem thetaData_act {a : GaussianRayAgreement e.w 𝒞 e.s L} {x h k} (w : IsFrameFactorization a P x h k) (g) : IsFrameFactorization a (P.survives g) x (g * h) k :=
  let ⟨E, o, t⟩ := w; ⟨E, o, show e.C g * P.E = _ by rw [t, mul_assoc, C_mul6 _ g, Matrix.mul_assoc]⟩
theorem exists_conjugated_pair (κ : KeyAssumptions e) (formRelation_main_properties : specializeUniform (rfl : tubeRelationProperties = consistentBlockSum _) e) (s : 𝔞.HasLocalProductExpansion P Q) {g} (u : g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤) :
    ∃ 𝔟 : firstCoordsSubmodule r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.HasLocalProductExpansion (P.survives g) (Q.survives g) := by
  have w : ∀ h G, e.LocalCompatibility2 ⊤ 𝔞.b h G → e.LocalCompatibility2 ⊤ (g * 𝔞.b * (g.map e.σ)⁻¹) (g * h) G := fun h G w => ⟨mul_mem u w.1, w.2.1,
    (congrArg (· * _) (twistedPower_conj κ u 1)).trans ((mul_assoc _ _ _).trans ((congrArg (g * ·) w.2.2).trans (mul_smul_comm _ _ _)))⟩
  have f : ∀ P h, Frame2 P h 𝔞.b → Frame2 (P.survives g) (g * h) (g * 𝔞.b * (g.map e.σ)⁻¹) := fun P h ⟨k, m, t, v⟩ =>
    ⟨k, m, t, (mul_assoc g h k).symm ▸ (formRelation_main_properties.2 P _ _ v).2.2.2.1 g u⟩
  obtain ⟨G₀, G₀', γ, h1, h2, h3, h4⟩ := 𝔞.ok
  refine ⟨⟨_, g * 𝔞.h, _, 𝔞.G, 𝔞.G', 𝔞.Γ, G₀, G₀', γ, w _ _ h1, w _ _ h2, by rw [mul_assoc, h3, mul_smul_comm], h4⟩, rfl, rfl,
    f _ _ s.1, (twistedPower_conj κ u N).symm ▸ f _ _ s.2.1, fun M c => ?_⟩
  obtain ⟨P', Q', a, a', x, x', t, t', g1, g2, hComp10, hQComp, z, k, z', k', hZSpec, hOtherZSpec, T, T', l⟩ := s.2.2 M c
  exact ⟨_, _, a, a', x, x', survives3 t g, survives3 t' g, g1, g2, hComp10, hQComp, z, k, z', k', hZSpec, hOtherZSpec, ⟨T.1, thetaData_act T.2 g⟩,
    ⟨T'.1, (twistedPower_conj κ u N).symm ▸ thetaData_act T'.2 g⟩, l⟩

end PureShimura2.LatticeModel.X
