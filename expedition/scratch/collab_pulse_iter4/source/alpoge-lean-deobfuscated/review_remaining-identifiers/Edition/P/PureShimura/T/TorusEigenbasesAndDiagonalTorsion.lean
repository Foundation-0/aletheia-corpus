/- Reading edition
Uses simultaneous eigenbases for a torus acting through the adjoint representation to
derive weight separation, then combines these with level equivalences to establish the
diagonal torsion property.
-/

import P.PureShimura.G.GaloisSpansAndRationalParts
import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.G.GaloisActionOnRationalTori
import P.PureShimura.E.EigenvalueIntegralityAndDenominators

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.TorusWeightDecomposition
open Matrix PureShimura2.LT PureShimura2.LT.A PureShimura2.L Complex Submodule PureShimura2.normProduct.RealRootApproximation
open normProduct (Place2 IsBoundedIsogeny Eqv DiagonalTorsion isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace)

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℂ V] (β : Module.Basis I ℂ V) {f : V →ₗ[ℂ] V} {χ : I → ℂ} {y : V} {j : I}
theorem co (h : ∀ k, f (β k) = χ k • β k) (y : V) (k : I) : β.repr (f y) k = χ k * β.repr y k := by
  classical
  exact LinearMap.congr_fun (β.ext (f₁ := β.coord k ∘ₗ f) (f₂ := χ k • β.coord k) fun i => by
    by_cases d : i = k <;> simp [h, d]) y
theorem eigenvalue_eq_of_repr_ne_zero (h : ∀ k, f (β k) = χ k • β k) {l : ℂ} (e : f y = l • y) (d : β.repr y j ≠ 0) : χ j = l :=
  mul_right_cancel₀ d (by rw [← co β h, e]; simp)
theorem representativeOrZero {N : Submodule ℂ V} (h : ∀ k, k ≠ j → ∃ (f : V →ₗ[ℂ] V) (χ : I → ℂ), (∀ k, f (β k) = χ k • β k) ∧ χ j ≠ χ k ∧ ∀ y ∈ N, f y ∈ N)
    (m : y ∈ N) (d : β.repr y j ≠ 0) : β j ∈ N := by
  classical
  obtain ⟨y, m, d, e⟩ : ∃ y ∈ N, β.repr y j ≠ 0 ∧ ∀ k ∈ Finset.univ.erase j, k ≠ j → β.repr y k = 0 := by
    induction Finset.univ.erase j using Finset.induction with
    | empty => exact ⟨y, m, d, nofun⟩
    | insert i s _ ih =>
      obtain ⟨y, m, d, e⟩ := ih
      obtain rfl | z := eq_or_ne i j
      · exact ⟨y, m, d, (Finset.forall_mem_insert _ _ _).2 ⟨fun a => (a rfl).elim, e⟩⟩
      obtain ⟨f, χ, a, b, c⟩ := h i z
      have t : ∀ k, β.repr (f y - χ i • y) k = (χ k - χ i) * β.repr y k := fun k => by simp [co β a, sub_mul]
      exact ⟨_, sub_mem (c y m) (smul_mem _ (χ i) m), t j ▸ mul_ne_zero (sub_ne_zero.2 b) d, (Finset.forall_mem_insert _ _ _).2
        ⟨fun _ => by rw [t, sub_self, zero_mul], fun k u w => by rw [t, e k u w, mul_zero]⟩⟩
  rw [← β.sum_repr y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ z => by
    rw [e k (by simp [z]) z, zero_smul]] at m
  exact (smul_mem_iff _ d).1 m
end
variable {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℂ}
section
variable (h : D.IsAdmissibleExtension 𝔱 c) (a : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0)
include a
theorem bilinear_eq_zero_of_mem {y} (u : x ∈ degreeBlock 𝔱) (w : y ∈ degreeBlock 𝔱) : B D.L x y = 0 := bracket_mem_of_complexSpan (V := ⊥) (fun u d w e => by
  rw [← rat_cast_ad_mulVec, (a u).1 d w e]; exact funext fun _ => Rat.cast_zero) u w
theorem mem_of_bilinear_eq_zero (k : ∀ t ∈ 𝔱, B D.L (A.ratVecToComplex t) x = 0) : x ∈ degreeBlock 𝔱 := mem_rationalSpan_iff_forall_functional.2 fun φ => (a _).2 fun t u => by
  rw [ad_mul_vec_antisymm, ← linearMap_comp_mulVec_map, ← ad_ratToComplex, show ad D.L ℂ (hLowBound3 _ t) *ᵥ x = 0 from k t u, neg_eq_zero]; exact funext fun _ => φ.map_zero
include h
open LieAlgebra in
theorem exists_simultaneous_eigenbasis : ∃ (I : Type) (_ : Fintype I) (β : Module.Basis I ℂ (Vec2 D.n ℂ)) (χ : degreeBlock 𝔱 → I → ℂ), (∀ t k, B D.L t.1 (β k) = χ t k • β k) ∧
    ∀ j, β j ∈ degreeBlock 𝔱 ∨ ∀ k, k ≠ j → ∃ t, χ t j ≠ χ t k := by
  classical
  letI := hModLoc D.L ℂ
  letI := la D.L ℂ
  have := isKilling_of_period D.L ℂ D.mem
  let H : LieSubalgebra ℂ (Vec2 D.n ℂ) := { degreeBlock 𝔱 with lie_mem' := fun u w => (congrArg (· ∈ degreeBlock 𝔱) (bilinear_eq_zero_of_mem a u w)).mpr (zero_mem _) }
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (bilinear_eq_zero_of_mem a x.2 y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => mem_of_bilinear_eq_zero a fun t u =>
    (fiberPerm (l := 0) (t := countable_algebraicClosure_rat t) (connectedComponentIn_subset _ _ h.1) (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans ((bilinear_eq_zero_of_mem a (ofReal_mem_rationalSpan_iff.2 h.2.2)
      (cast_mem_complexSpan_iff.2 u)).trans (funext fun _ => rfl))))).2 (bilinear_eq_zero_of_mem a (cast_mem_complexSpan_iff.2 u) ((H.mem_normalizer_iff' y).1 m _ (cast_mem_complexSpan_iff.2 u))))
    H.le_normalizer⟩
  have : IsAddTorsionFree (Vec2 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (Basis ι H) :=
    ⟨_, inferInstance, (exists_basis_of_base (IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, β, w, hw⟩ := exists_weightBasis b
  refine ⟨I, inferInstance, β, fun t k => ∑ i, w k i * b.baseSupp i t, hw.norm_charpoly_root_le, fun j => (em (w j = 0)).imp (hw.tor j) fun z k d => ?_⟩
  obtain ⟨i, e⟩ := Function.ne_iff.1 fun e => d (hw.inj j k e z).symm
  obtain ⟨t, u⟩ := exists_cartan_with_root_values b (Pi.single i 1)
  exact ⟨t, by simpa [u, Pi.single_apply] using e⟩
end
theorem progression2 : BoundedWeightEigenbasis := fun D c 𝔱 ⟨h, a, _⟩ => by
  obtain ⟨I, _, β, χ, e, s⟩ := exists_simultaneous_eigenbasis h a
  have m : D.partner c ≤ 𝔱 := sInf_le h.2
  have y := ofReal_mem_rationalSpan_iff.2 h.2.2
  refine ⟨⟨h.1, span_eq_bot.2 (by rintro _ ⟨u, d, w, f, rfl⟩; exact (a u).1 (m d) w (m f))⟩, ?_, ?_⟩
  · suffices k : ∀ U U', isAdaptedTripleBlock c 𝔱 U → isAdaptedTripleBlock c 𝔱 U' → {j | β j ∈ degreeBlock U} = {j | β j ∈ degreeBlock U'} → U ≤ U' from
      Set.Finite.of_finite_image (f := fun U => {j | β j ∈ degreeBlock U}) (Set.toFinite _) fun U u U' u' q =>
        (k U U' u u' q).antisymm (k U' U u' u q.symm)
    refine fun U U' u u' q => u.1.2 U' u'.1.1.2.1 fun w b => ?_
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 b.2, ← ofReal_mem_rationalSpan_iff, ofReal_ad_mulVec]
    refine mem_comap.1 (mem_of_basis_support_mem β fun j d => mem_comap.2 ((s j).elim (fun z => bilinear_eq_zero_of_mem a y z ▸ zero_mem _) fun z => ?_))
    exact e ⟨_, y⟩ j ▸ smul_mem _ _ (q.le (representativeOrZero β (fun k f => (z k f).elim fun t g => ⟨_, _, e t, g, fun _ => bracket_mem_of_complexSpan
      (fun r r' w w' => rat_cast_ad_mulVec (L := D.L) r w ▸ cast_mem_complexSpan_iff.2 (u.2.1 r r' w w')) t.2⟩) (ofReal_mem_rationalSpan_iff.2 (ad_mulVec_mem_of_generators u.1.1.2.2 w b.1)) d))
  obtain ⟨f, f1, f2, hfSpan⟩ := exists_fun_fin_finrank_span_eq ℂ {z : Vec2 D.n ℂ | (∀ j, IsAlgebraic ℚ (z j)) ∧
    (∀ h ∈ degreeBlock 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ z = l • z) ∧ ∀ g : SquareMatrix D.n ℂ, harm D.L g → (∀ h ∈ degreeBlock 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ z = l • z}
  generalize hG : {z : Vec2 D.n ℂ | _} = G at f f1 f2 hfSpan
  have t : ⊤ ≤ span ℂ G := fun y _ => mem_of_basis_support_mem β fun j _ => (s j).elim (fun z => degreeBlock_le_iff2.2 (fun u d => subset_span (hG.le
    ⟨fun _ => isAlgebraic_rat ℚ _, fun t b => ⟨0, (bilinear_eq_zero_of_mem a b (cast_mem_complexSpan_iff.2 d)).trans (zero_smul _ _).symm⟩,
      fun g _ b => ⟨1, (b _ (cast_mem_complexSpan_iff.2 d)).trans (one_smul _ _).symm⟩⟩)) z) fun z => by
    have l : ∀ y, (∀ t : degreeBlock 𝔱, B D.L t.1 y = χ t j • y) → ∃ r : ℂ, r • β j = y := fun y b => mem_span_singleton.1
      (mem_of_basis_support_mem β fun k d => by_contra fun q => (z k fun o => q (o ▸ mem_span_singleton_self _)).elim fun t g =>
        g (eigenvalue_eq_of_repr_ne_zero β (e t) (b t) d).symm)
    obtain ⟨y, hyPos, hyGen, y2⟩ := presentedSubmodule (E := algebraicClosure ℚ ℂ) (β.ne_zero j)
    obtain ⟨r, rfl⟩ := l y fun t => by
      have := degreeBlock_le_iff2 (V := LinearMap.eqLocus ((B D.L).flip y) ((β.coord j ∘ₗ (B D.L).flip (β j)).smulRight y)).2 (fun u d => by
        have o := e ⟨_, cast_mem_complexSpan_iff.2 d⟩ j
        have := y2 (ad D.L ℂ (A.ratVecToComplex u) - χ ⟨_, cast_mem_complexSpan_iff.2 d⟩ j • 1) (fun i k => sub_mem (ad_entry_mem_field (fun _ => SubfieldClass.ratCast_mem _ _) i k)
          (mul_mem (mem_algebraicClosure_iff.2 ⟨_, (charpoly_monic _).ne_zero, (ev u).2 ⟨_, β.ne_zero j, o⟩⟩) (by
            by_cases q : i = k <;> simp [one_apply, q]))) (by rw [sub_mulVec, smul_mulVec, one_mulVec]; exact sub_eq_zero.2 o)
        rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ← bracket_apply] at this
        simpa [show B D.L (A.ratVecToComplex u) (β j) = _ from o] using this) t.2
      simpa [e] using this
    refine (smul_mem_iff _ (left_ne_zero_of_smul hyPos)).1 (subset_span (hG.le ⟨fun k => mem_algebraicClosure_iff.1 (hyGen k), fun t b =>
      ⟨_, by rw [mulVec_smul, ← bracket_apply, e ⟨t, b⟩, smul_comm]⟩, fun g g1 g2 => (l (g *ᵥ β j) fun t => ?_).imp fun q o => by
        rw [mulVec_smul, ← o, smul_comm]⟩))
    rw [← mulVec_smul, ← e, bracket_apply, bracket_apply, g1.monoElt, g2 _ t.2]
  subst hG
  refine ⟨(Module.Basis.mk hfSpan (t.trans f2.ge)).reindex (finCongr (by rw [eq_top_iff.2 t, finrank_top, Module.finrank_fin_fun])),
    fun i => ?_, fun i => ?_⟩ <;> rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  exacts [(f1 _).1, (f1 _).2]

variable {α β : SquareMatrix D.n ℚ} {d d' p m : ℕ}
theorem den_eq_one_iff_exists_int2 {n : ℕ} {A : SquareMatrix n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B : SquareMatrix n ℤ, B.map (Int.castRingHom ℚ) = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast _)⟩
theorem den_mul_eq_one (h : ∀ i j, (d * α i j).den = 1) (h' : ∀ i j, (d' * β i j).den = 1) : ∀ i j, ((d * d' : ℕ) * (α * β) i j).den = 1 :=
  let ⟨a, e⟩ := den_eq_one_iff_exists_int2.1 h; let ⟨b, e'⟩ := den_eq_one_iff_exists_int2.1 h'
  den_eq_one_iff_exists_int2.2 ⟨a * b, by rw [Matrix.map_mul, e, e', smul_mul_smul_comm, Nat.cast_mul]⟩
theorem hom_mul (h : D.Hom D α) (h' : D.Hom D β) : D.Hom D (α * β) := ⟨harm.mul h.1 h'.1, fun y a => by
  change realMatrix (α * β) *ᵥ y ∈ _
  rw [ratMatrixToReal_mul, ← mulVec_mulVec]
  exact h.2 _ (h'.2 y a)⟩
theorem isogeny_trans (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) :=
  let ⟨a, b, γ, e, f, g, i⟩ := h; let ⟨a', b', γ', e', f', g', i'⟩ := h'
  ⟨mul_pos a a', hom_mul b b', γ' * γ, hom_mul e' e, by rw [mul_assoc, ← mul_assoc γ, f, one_mul, f'],
    by rw [mul_assoc, ← mul_assoc β, g', one_mul, g], fun k l => ⟨den_mul_eq_one (fun k l => (i k l).1) (fun k l => (i' k l).1) k l,
      mul_comm d' d ▸ den_mul_eq_one (fun k l => (i' l k).2) (fun k l => (i l k).2) l k⟩⟩
theorem eqv_one_mul (h : Eqv p m α 1) (h' : Eqv p m β 1) : Eqv p m (α * β) 1 := by
  obtain ⟨⟨k, A, e⟩, k', A', e'⟩ := And.intro h h'
  refine ⟨k + k', (p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A'), ?_⟩
  have : normProduct.queryKey ((p : ℤ) ^ k' • A + (p : ℤ) ^ k • A' + (m : ℤ) • (A * A')) =
      (p : ℚ) ^ k' • normProduct.queryKey A + (p : ℚ) ^ k • normProduct.queryKey A' + (m : ℚ) • (normProduct.queryKey A * normProduct.queryKey A') := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_apply]; push_cast; rfl
  rw [this, smul_add, smul_add, smul_smul (m : ℚ) m, ← smul_mul_smul_comm, smul_comm (m : ℚ), smul_comm (m : ℚ), ← e, ← e',
    smul_mul_smul_comm, smul_smul, smul_smul, mul_comm (_ ^ k'), ← pow_add, ← smul_add, ← smul_add]
  congr 1; noncomm_ring
theorem small (a2 : Siegel2.F.GaloisTransitivity) (v : Place2 p) (pp : p.Prime) {k : ℕ} {A : SquareMatrix D.n ℤ} (e : normProduct.queryKey A = (p : ℚ) ^ k • α)
    (h : ∀ b, ZilberPinkStatement2.consistentBlockSum (normProduct.ratMatrixToComplex α) b → b ∈ v.V ∧ ‖b‖ < 1) {b} (o : ZilberPinkStatement2.consistentBlockSum (normProduct.ratMatrixToComplex α) b) : b = 0 := by_contra fun z => by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ, ∀ a, a ∈ T ↔ a ≠ 0 ∧ ZilberPinkStatement2.consistentBlockSum (normProduct.ratMatrixToComplex α) a :=
    ⟨((minpoly ℚ α).rootSet_finite ℂ).toFinset.erase 0, fun _ => by simp [ZilberPinkStatement2.mem_minpoly_rootSet_iff_eigenvalue]⟩
  have w : ∀ σ : LT.A.IsIntegralAutomorph, ∀ a ∈ T, σ a ∈ T := fun σ a m => let ⟨a0, y, hyPos, u⟩ := (hT a).1 m
    (hT _).2 ⟨(map_ne_zero σ).2 a0, S σ y, galoisMap_ne_zero hyPos, (Top.U.signMatrix σ y).symm.trans ((congrArg (S σ) u).trans (galoisMap_smul _ _ _))⟩
  obtain ⟨q, hq⟩ := rational_of_galois_fixed a2 (c := ∏ a ∈ T, a) fun σ => (map_prod σ _ _).trans (Finset.prod_equiv σ.toEquiv
    (fun a => ⟨w σ a, fun m => σ.symm_apply_apply a ▸ w σ.symm _ m⟩) fun _ _ => rfl)
  have d := ZilberPinkStatement2.den_eq_one_of_coprime (q := p) (hq ▸ prod_mem fun a m => let ⟨_, y, hyPos, u⟩ := (hT a).1 m
    ⟨k, ZilberPinkStatement2.isIntegral_of_eigenvalue_int_matrix (A := A) ⟨y, hyPos, by
      rw [mul_smul, ← u, ← smul_mulVec]
      exact congrArg (· *ᵥ y) (Matrix.ext fun i j => by simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j))⟩⟩)
    (pp.coprime_iff_not_dvd.2 fun ⟨s, u⟩ => pp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced (Int.natCast_dvd.1
      (ZilberPinkStatement2.val_one2 v.V pp v.lt (by
        rw [show (q.num : ℂ) = p * (s * q) by rw [← mul_assoc, ← Nat.cast_mul, ← u]; exact_mod_cast q.den_mul_eq_num.symm, map_mul]
        exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 (mul_mem (natCast_mem _ s)
          (hq ▸ prod_mem fun a m => (h a ((hT a).1 m).2).1)))).trans_lt v.lt))) ⟨s, u⟩)).symm
  rw [← Rat.coe_int_num_of_den_eq_one d, Rat.cast_intCast] at hq
  have := Finset.prod_induction_nonempty (fun a => a) (‖·‖ < 1) (fun a a' u u' => (norm_mul a a').trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg a) u u'.le)) ⟨b, (hT b).2 ⟨z, o⟩⟩ fun a m => (h a ((hT a).1 m).2).2
  rw [← hq, norm_intCast] at this
  exact Finset.prod_ne_zero_iff.2 (fun a m => ((hT a).1 m).1)
    (hq.symm.trans (Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))))
theorem eq_one_of_unit (h : c ∈ D.X) (g : harm D.L α) (i : α * β = 1) {l s : ℂ} (x0 : x ≠ 0) (e : normProduct.ratMatrixToComplex α *ᵥ x = l • x)
    (f : B D.L (permutationTags c) x = s • x) : ‖l‖ = 1 := by_contra fun z => by
  have k : ∀ (y : Vec2 D.n ℂ) (l' : ℂ), normProduct.ratMatrixToComplex α *ᵥ y = l' • y → ‖l'‖ = ‖l‖ → x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ y = 0 := fun y l' e' q => by_contra fun d => by
    have := congrArg (fun M => x ⬝ᵥ M *ᵥ y) (harm.killingMatrix2 (g := normProduct.ratMatrixToComplex α) (g' := normProduct.ratMatrixToComplex β) (Top.U.IsAdjointIntertwiner.splitting_map ℂ g)
      ((Top.U.castMatrix_mul6 _ _).symm.trans (i ▸ Top.U.castMatrix_one4)))
    simp only [← mulVec_mulVec] at this
    rw [dotProduct_mulVec x, vecMul_transpose, e, e', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
      mul_eq_right₀ d] at this
    have := congrArg norm this
    rw [norm_mul, q, norm_one] at this
    exact z (by nlinarith [norm_nonneg l])
  have a : x ∈ span ℂ {x, S A.powAct x} ∧ S A.powAct x ∈ span ℂ {x, S A.powAct x} := ⟨subset_span (.inl rfl), subset_span (.inr rfl)⟩
  refine x0 (auxNode (L := D.L) (J := c) (W := span ℂ {x, S A.powAct x}) (connectedComponentIn_subset _ _ h) (fun w b => ?_) (fun w b => ?_)
    x a.1 fun w b => ?_) <;> obtain ⟨r, r', rfl⟩ := mem_span_pair.1 b
  · rw [map_add, galoisMap_smul, galoisMap_smul, conjMap_conjMap]
    exact add_mem (smul_mem _ _ a.2) (smul_mem _ _ a.1)
  · rw [map_add, map_smul, map_smul, f, ← conjMap_ofReal, ← galoisMap_bracket, f, galoisMap_smul]
    exact add_mem (smul_mem _ _ (smul_mem _ _ a.1)) (smul_mem _ _ (smul_mem _ _ a.2))
  · rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, k x l e rfl, k (S A.powAct x) _
      ((Top.U.signMatrix A.powAct x).symm.trans ((congrArg (S A.powAct) e).trans (galoisMap_smul _ _ _))) (norm_star l), smul_zero, smul_zero, add_zero]
theorem diagonal_torsion_from_weights (a2 : Siegel2.F.GaloisTransitivity) : DiagonalTorsionMultiplicative := fun D c 𝔱 b => by
  obtain ⟨-, -, e, -, he⟩ := progression2 D c 𝔱 b
  have le : span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))) ≤ degreeBlock 𝔱 := span_le.2 (Set.image_subset_iff.2 fun _ => ofReal_mem_rationalSpan_iff.2)
  refine ⟨⟨smul_mem _ _ (subset_span ⟨c, b.1.2.2, rfl⟩), fun x l x0 q => ?_⟩, fun p v m h h' δ δ' pp hRel c1 c2 t t' => ?_⟩
  · rw [ad_smul, smul_mulVec, ← eq_inv_smul_iff₀ I_ne_zero, smul_smul] at q
    obtain ⟨k, -, u⟩ := norm_charpoly_root_le (connectedComponentIn_subset _ _ b.1.1) x0 q
    exact ⟨-k, by rw [inv_mul_eq_iff_eq_mul₀ I_ne_zero, ← mul_assoc, I_mul_I] at u; simp [u]⟩
  have k : ∀ {h δ}, GateVarIndex 𝔱 h → DiagonalTorsion v 𝔱 m h δ → ∃ (κ : _ → ℤ) (l : _ → ℂ), (∀ i, ad D.L ℂ h *ᵥ e i = (κ i : ℂ) • e i) ∧
      (∀ i, normProduct.ratMatrixToComplex δ *ᵥ e i = l i • e i) ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ κ i := fun {h δ} c1 t => by
    choose s hs using fun i => (he i).1 h (le c1.1)
    choose κ hκ using fun i => c1.2 _ _ (e.ne_zero i) (hs i)
    choose l hl using fun i => (he i).2 (normProduct.ratMatrixToComplex δ) (Top.U.IsAdjointIntertwiner.splitting_map ℂ t.1.choose_spec.2.1.1) fun w u =>
      degreeBlock_le_iff2 (V := LinearMap.eqLocus (normProduct.ratMatrixToComplex δ).mulVecLin .id).2 (fun a o => (Top.U.ratCastMatrix_mulVec δ a).trans (congrArg _ (t.2.1 a o))) u
    exact ⟨κ, l, fun i => hκ i ▸ hs i, hl, fun i => t.2.2.2 _ _ _ (e.ne_zero i) (hκ i ▸ hs i) (hl i)⟩
  obtain ⟨⟨κ, l, hAdjointPairs, hkAddTwo, hLower⟩, κ', l', k1', hSizeLower, hRemainder⟩ := And.intro (k c1 t) (k c2 t')
  have p0 : v.V.valuation p ≠ 0 := (map_ne_zero _).2 (Nat.cast_ne_zero.2 pp.ne_zero)
  have ex : ∀ x : Vec2 D.n ℂ, x ≠ 0 → ∃ i, e.repr x i ≠ 0 := fun x x0 => Finsupp.ne_iff.1 (e.repr.map_ne_zero_iff.2 x0)
  obtain ⟨⟨⟨j, t1⟩, t2, hEstimate13, -⟩, ⟨j', hRightFactor⟩, hRelation, hComp27, -⟩ := And.intro t t'
  refine ⟨⟨⟨j + j', pow_add p j j' ▸ isogeny_trans t1 hRightFactor⟩, fun a o => by rw [← mulVec_mulVec, hRelation a o, t2 a o], eqv_one_mul hEstimate13 hComp27,
    fun x r s x0 q q' => ?_⟩, ?_⟩
  · obtain ⟨i, d⟩ := ex x x0
    have a1 := eigenvalue_eq_of_repr_ne_zero e (f := (ad D.L ℂ (h + h')).mulVecLin) (χ := fun i => (κ i + κ' i : ℤ)) (fun i => by
      rw [mulVecLin_apply, ad_add, add_mulVec, hAdjointPairs, k1', Int.cast_add, add_smul]) q d
    have a2 := eigenvalue_eq_of_repr_ne_zero e (f := (normProduct.ratMatrixToComplex (δ * δ')).mulVecLin) (χ := fun i => l' i * l i) (fun i => by
      rw [mulVecLin_apply, show normProduct.ratMatrixToComplex (δ * δ') = normProduct.ratMatrixToComplex δ * normProduct.ratMatrixToComplex δ' from Top.U.castMatrix_mul6 _ _, ← mulVec_mulVec, hSizeLower, mulVec_smul, hkAddTwo,
        smul_smul]) q' d
    rw [← a2, ← Int.cast_injective a1, map_mul, hLower, hRemainder, zpow_add₀ p0, mul_comm]
  rintro ⟨m, rfl⟩ rfl
  obtain rfl : κ = κ' := funext fun i => Int.cast_injective (smul_left_injective ℂ (e.ne_zero i) ((hAdjointPairs i).symm.trans (k1' i)))
  choose s hs using fun i => (he i).1 _ (ofReal_mem_rationalSpan_iff.2 b.1.2.2)
  obtain ⟨⟨-, g, β, -, hOneLeI, hAlphaLe, hOneLeSecond⟩, -, g', β', -, -, hIntegrable, -⟩ := And.intro t1 hRightFactor
  have u := fun i => eq_one_of_unit b.1.1 g.1 hAlphaLe (e.ne_zero i) (hkAddTwo i) (hs i)
  have u' := fun i => eq_one_of_unit b.1.1 g'.1 hIntegrable (e.ne_zero i) (hSizeLower i) (hs i)
  have hlNe : ∀ i, l i ≠ 0 := fun i => norm_ne_zero_iff.1 ((u i).trans_ne one_ne_zero)
  have q : ∀ i, normProduct.ratMatrixToComplex ((3 : ℚ)⁻¹ • (β * (δ' - δ))) *ᵥ e i = ((3 : ℂ)⁻¹ * (l' i / l i - 1)) • e i := fun i => by
    have := congrArg (Top.U.hqMem3 ℂ β *ᵥ ·) (show Top.U.hqMem3 ℂ δ *ᵥ _ = _ from hkAddTwo i)
    simp only [mulVec_mulVec, ← Top.U.castMatrix_mul6, hOneLeI, Top.U.castMatrix_one4, one_mulVec, mulVec_smul] at this
    rw [show normProduct.ratMatrixToComplex ((3 : ℚ)⁻¹ • (β * (δ' - δ))) = (3 : ℂ)⁻¹ • (Top.U.hqMem3 ℂ β * (normProduct.ratMatrixToComplex δ' - normProduct.ratMatrixToComplex δ)) from Matrix.ext fun i j => by
      simp [mul_apply, Top.U.hqMem3], smul_mulVec, ← mulVec_mulVec, sub_mulVec, hkAddTwo, hSizeLower, ← sub_smul, mulVec_smul,
      (eq_inv_smul_iff₀ (hlNe i)).2 this.symm, smul_smul, smul_smul, mul_assoc, ← div_eq_mul_inv, sub_div, div_self (hlNe i)]
  obtain ⟨⟨r, A, eA⟩, ⟨r', A', hAEq⟩, C, hCSpec⟩ := And.intro hEstimate13 (And.intro hComp27 (den_eq_one_iff_exists_int2.1 fun i j => (hOneLeSecond j i).2))
  have z := fun i => small a2 v pp (k := j + (r + r')) (A := C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) (by
    have : normProduct.queryKey (C * ((m : ℤ) • ((p : ℤ) ^ r • A' - (p : ℤ) ^ r' • A))) = C.map (Int.castRingHom ℚ) *
        ((3 : ℚ)⁻¹ • ((p : ℚ) ^ r • ((3 * m : ℕ) : ℚ) • normProduct.queryKey A' - (p : ℚ) ^ r' • ((3 * m : ℕ) : ℚ) • normProduct.queryKey A)) := by
      refine (Matrix.map_mul (f := Int.castRingHom ℚ)).trans (congrArg _ (Matrix.ext fun i j => ?_))
      simp only [map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, eq_intCast]; push_cast; ring
    rw [this, hCSpec, ← eA, ← hAEq, smul_smul, smul_smul, mul_comm (_ ^ r'), ← smul_sub, sub_sub_sub_cancel_right, smul_smul,
      smul_mul_smul_comm, smul_smul]
    congr 1; push_cast; ring) (fun a ⟨x, x0, o⟩ => by
      obtain ⟨i, d⟩ := ex x x0
      rw [← eigenvalue_eq_of_repr_ne_zero e (f := mulVecLin _) q o d]
      refine ⟨mul_mem ((v.V.valuation_le_one_iff _).1 ?_) (sub_mem ((v.V.valuation_le_one_iff _).1 ?_) (one_mem _)), ?_⟩
      · rw [map_inv₀]
        exact inv_le_one_of_one_le₀ (not_lt.1 fun w => hRel ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1
          (Int.natCast_dvd_natCast.1 (ZilberPinkStatement2.val_one2 v.V pp v.lt (by exact_mod_cast w)))))
      · rw [map_div₀, hLower, hRemainder, div_self (zpow_ne_zero _ p0)]
      · have := norm_sub_le (l' i / l i) 1
        rw [norm_div, u, u', norm_one] at this
        rw [norm_mul, norm_inv, Complex.norm_ofNat]; linarith) ⟨_, e.ne_zero i, q i⟩
  have : (normProduct.ratMatrixToComplex δ).mulVecLin = (normProduct.ratMatrixToComplex δ').mulVecLin := e.ext fun i => by
    rw [mulVecLin_apply, mulVecLin_apply, hkAddTwo, hSizeLower, (div_eq_one_iff_eq (a := l' i) (hlNe i)).1 (by simpa [sub_eq_zero] using z i)]
  exact map_injective Rat.cast_injective (ext_iff_mulVec.2 (LinearMap.congr_fun this))
end PureShimura2.Lattice3.TorusWeightDecomposition
