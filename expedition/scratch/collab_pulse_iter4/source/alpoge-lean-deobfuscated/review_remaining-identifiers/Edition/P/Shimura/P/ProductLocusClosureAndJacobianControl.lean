/- Reading edition
Shows the family of rational Lie subalgebras is countable, tangent spans are monotone in
the set, and group actions preserve the locus, then assembles inputs into closure,
finiteness and Jacobian control statements.
-/

import P.Shimura.P.ProductPairClosednessComparison
import P.MixedShimura.P.ProjectiveClosedSetTransfer
import P.MixedShimura.C.ClosedSetLatticeEmbeddings

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.T
open PureShimura2 PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace MixedDatum Module
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F
open MixedShimura2 (modular_uniform_below_budget)
open MixedShimura2.ProjectiveTransfer (up closed_subset_ambient closed_up_of_closed_image up_preimage_eq_of_subset dropUnit mem_up_iff)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

theorem countable_submodule (V : Type) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (show Function.Surjective fun s : Finset V => Submodule.span ℚ (s : Set V) from fun U => IsNoetherian.noetherian U)
theorem countable_lie_subalgebras : Countable (B.L r) :=
  have : Countable (Siegel2.MatrixFamily (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := countable_submodule (Siegel2.MatrixFamily (g + r) ℚ)
  have : Countable (Siegel2.Lie (g + r)) := LieSubalgebra.toSubmodule_injective.countable
  have := countable_submodule (Vec2 B.E.n ℚ)
  inferInstance
theorem finrank_add_finrank_inf_le_of_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {A A' : Submodule ℂ V} (h : A ≤ A') (t : Submodule ℂ V) :
    finrank ℂ A + finrank ℂ ↥(A' ⊓ t) ≤ finrank ℂ A' + finrank ℂ ↥(A ⊓ t) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, ← inf_assoc, inf_eq_left.2 h]
  exact Nat.add_le_add_right (Submodule.finrank_mono (sup_le h inf_le_left)) _
theorem locus_mono2 {l l' : B.L r} (h : l ≤ l') (z : B.P r) : pairedLocus l z ⊆ pairedLocus l' z := fun _ t => ⟨MixedShimura2.locus_mono h.1 _ t.1, t.2.1, PrimeFiltrationFamily.lie_image_span_mono h.2 t.2.2⟩
theorem tangent_span_mono2 {V W : Set (B.P r)} (h : V ⊆ W) (z : B.P r) : MixedDatum.tangent4 V z ≤ MixedDatum.tangent4 W z :=
  Submodule.span_mono fun _ ⟨β, a, b, c⟩ => ⟨β, a, b.mono fun _ t => h t, c⟩
variable (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (trace_mul_neg : frameTransportUnderBasisChange) (base_ad_cube_mul_vec : 3 ∣ M)
include a x trace_mul_neg base_ad_cube_mul_vec
theorem action_preserves_locus_and_orthogonal {κ : Type} {θ : B.P r → κ → ℂ} (normExponent : ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (θ x) (θ z) ↔ z ∈ levelOrbit M (pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) x))
    {z} (m : z ∈ B.X r) {γ} (u : γ ∈ MixedShimura2.degree_closure_realization g r M) {δ} (v : δ ∈ B.D.level2 M) : modularAction γ δ z ∈ B.X r ∧ NonzeroScalarProportional (θ z) (θ (modularAction γ δ z)) :=
  let ⟨_, _, _, t, _⟩ := (trace_mul_neg g r B).1 γ (MixedShimura2.fixes_low_of_mem_level_group a.l u) δ (roundedWeight_le_scaled x.lv _ base_ad_cube_mul_vec v)
  ⟨(t z m).1, (normExponent z m _ (t z m).1).2 ⟨γ, u, δ, v, z, ⟨MixedShimura2.mem_own_lie_domain _ m.1, PrimeFiltrationFamily.mem_own_lie_domain ((paired_point_mem_domain B m.1).2 m.2)⟩, rfl⟩⟩

theorem closure_and_finite_of_product_inputs (y : AuxiliaryConstructionInputs) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (slotDegree : ProductCompatibility4) {B₂ : MixedDatum (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (hCompatEquiv : IsProductDatum e)
    (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) {κ κ₂ : Type} [Fintype κ] [Fintype κ₂] {θ : B.P r → κ → ℂ} {Θ : B₂.P (r + r) → κ₂ → ℂ} {𝒯 pairedTheta ζ}
    (normExponent : ImportedModel (B.X r) θ 𝒯) (hParam16 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (θ x) (θ z) ↔ z ∈ levelOrbit M (pairedLocus (modular_uniform_below_budget g 𝔲, ⊥) x))
    (hSecondBound7 : ImportedModel (B₂.X (r + r)) Θ pairedTheta)
    (hETwo : ∀ x ∈ B₂.X (r + r), ∀ z ∈ B₂.X (r + r), NonzeroScalarProportional (Θ x) (Θ z) ↔ z ∈ levelOrbit M (pairedLocus (modular_uniform_below_budget (g + g) (hLeMul3 𝔲), ⊥) x))
    (al : ∀ l x, TorsionMatrixCompatibility l x → modular_uniform_below_budget g 𝔲 ≤ l.1 → Subvariety2 (B.X r) (coordForm θ) (levelOrbit M (pairedLocus l x)) ∧
      dim (B.X r) (coordForm θ) (levelOrbit M (pairedLocus l x)) + finrank ℚ 𝔲 = hFinMod l x)
    (al₂ : ∀ l x, TorsionMatrixCompatibility l x → modular_uniform_below_budget (g + g) (hLeMul3 𝔲) ≤ l.1 → Subvariety2 (B₂.X (r + r)) (coordForm Θ) (levelOrbit M (pairedLocus l x)) ∧
      dim (B₂.X (r + r)) (coordForm Θ) (levelOrbit M (pairedLocus l x)) + finrank ℚ (hLeMul3 𝔲) = hFinMod l x)
    (w0 : ∀ W (𝒞 : Set (Set (B.P r))), Subvariety2 (B.X r) (coordForm θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Closed2 (B.X r) (coordForm θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z) (auxInput4 : Spec (B₂.X (r + r)) Θ (SpecialSet2 M (hLeMul3 𝔲)) (toFamily2 M (hLeMul3 𝔲)) (KernelTestBounds M) ζ)
    (zp : OptFinite2 (B₂.X (r + r)) (coordForm Θ) (SpecialSet2 M (hLeMul3 𝔲)))
    (c2 : ∀ W, Closed2 (B.X r ×ˢ B.X r) (coordForm fun p => htPos2 (θ p.1) (θ p.2)) W ↔ Closed2 (B.X r ×ˢ B.X r) (coordForm fun p => Θ (pairPoint e p.1 p.2)) W)
    {p} (hp : p ∈ B.X r) : hasSpecialClosure (B.X r) (coordForm θ) (IsOptimalOrbit M 𝔲 p) ∧ OptFinite2 (B.X r) (coordForm θ) (IsOptimalOrbit M 𝔲 p) := by
  have no := (a.G.f.hFieldInput _ _ _ _ _ normExponent).1
  have hFieldSpec6 := (a.G.f.hFieldInput _ _ _ _ _ hSecondBound7).1
  have m : ∀ z ∈ B.X r, pairPoint e p z ∈ B₂.X (r + r) := fun z t => (mem_pair_iff2 hCompatEquiv).2 ⟨hp, t⟩
  have m₂ : ∀ q ∈ B.X r ×ˢ B.X r, pairPoint e q.1 q.2 ∈ B₂.X (r + r) := fun q t => (mem_pair_iff2 hCompatEquiv).2 t
  have ad := fun l Z => ((l1 _ (r + r) B₂).2 l Z).1
  have hLevel := fun l Z => ((l1 _ (r + r) B₂).2 l Z).2
  have hPerm := @sliceSet_iff_admissible_pair g r M 𝔲 B B₂ e a y hCompatEquiv p hyPolar slotDegree
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  have slotDegree := (slotDegree g r B B B₂ e E₂ e₂ hCompatEquiv p₂).1 p hp
  have cl : ∀ W, Closed2 (B.X r) (coordForm θ) W ↔ Closed2 (B.X r) (coordForm fun z => Θ (pairPoint e p z)) W := fun W => ⟨fun c =>
    closed_of_coordinate_pullback ((c2 (B.X r ×ˢ W)).1 (hgPrime (closed_tensor_of_ne_zero (φ := fun q : B.P r × B.P r => θ q.2) (ψ := fun q : B.P r × B.P r => θ q.1)
      (closed_of_coordinate_pullback c Prod.snd id (Set.prod_mono_right (closed_subset_ambient c))
      fun q t => ⟨t.2, fun _ => rfl, and_iff_right t.1⟩) fun q t => normExponent.ne _ t.1) Prod.swap fun _ _ => mul_comm _ _)) (Prod.mk p) id (closed_subset_ambient c)
      fun z t => ⟨⟨hp, t⟩, fun _ => rfl, (and_iff_right hp).symm⟩, fun c => closed_iff2.2 ⟨closed_subset_ambient c, fun z t n => by
    obtain ⟨k, P, u, v, w⟩ := (closed_iff2.1 c).2 z t n
    obtain ⟨k', P', u', v', w'⟩ := (closed_iff2.1 (closed_of_const_left_factor (v := θ p) (ψ := θ) (closed_of_coordinate_pullback (X := B.X r) (W := {z ∈ B.X r | MvPolynomial.eval (Θ (pairPoint e p z)) P = 0}) ((c2 _).2
      ⟨{fun q : B.P r × B.P r => MvPolynomial.eval (Θ (pairPoint e q.1 q.2)) P}, Set.singleton_subset_iff.2 ⟨k, P, u, fun _ => trivial, rfl⟩, rfl⟩) (Prod.mk p) id
      (fun _ h => h.1) fun z t => ⟨⟨hp, t⟩, fun _ => rfl, and_congr (iff_of_true t ⟨hp, t⟩) (by simp)⟩))).2 z t fun h => w h.2
    exact ⟨k', P', u', fun q h => v' q ⟨closed_subset_ambient c h, v q h⟩, w'⟩⟩⟩
  have hSubvar : Closed2 (B₂.X (r + r)) (coordForm Θ) (up (B₂.X (r + r)) Θ (pairPoint e p) (B.X r)) := by
    obtain ⟨𝔥, h⟩ := (a.l.orbitEquiv g r g r).2.2.2 𝔭 𝔭 𝔭 (fun A => (p1 A).1) le_rfl 𝔭.le_normalizer le_rfl
    have h1 : ∀ q ∈ B.X r ×ˢ B.X r, IsAdmissibleExtension (𝔥, ⊤) (pairPoint e q.1 q.2) := fun q t => ⟨(h _).2 ⟨_, _, rfl, (p2 _ t.1.1).1, (p2 _ t.2.1).1,
      (p2 _ t.1.1).2.1.ge t.2.1⟩, (paired_point_mem_domain B₂ (m₂ q t).1).2 (m₂ q t).2, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩
    obtain ⟨o, w⟩ := ad _ _ (h1 (p, p) ⟨hp, hp⟩)
    have c := (al₂ _ _ o (le_of_slice_subset a.l (doubled_sub_symm hyPolar) o.1.1 fun Y t => by
      obtain ⟨Z, u, Z', u', rfl⟩ := (mem_slice_doubled_iff a.l hyPolar hp.1 hp.1).1 t
      exact ((w _).2 (h1 ((Z, p.2), (Z', p.2)) ⟨⟨u.1, hp.2⟩, u'.1, hp.2⟩)).1)).1.1
    have c' : Closed2 (B₂.X (r + r)) (coordForm Θ) (up (B₂.X (r + r)) Θ (fun q : B.P r × B.P r => pairPoint e q.1 q.2) (B.X r ×ˢ B.X r)) := by
      convert c using 1
      refine Set.Subset.antisymm (fun Z ⟨t, q, u, v⟩ => mem_of_proportional c (mem_orbit_hull ((w _).2 (h1 q u))) t v) ?_
      rintro _ ⟨γ, u, δ, v, ⟨Z, t⟩, z, rfl⟩
      obtain ⟨T, T', rfl, -⟩ := (h Z).1 ((w _).1 z).1
      obtain ⟨t, t', rfl⟩ := exists_concat_eq e t
      have s := mem_of_admissible_pairIndex hCompatEquiv (p := (T, t)) (z := (T', t')) ((w _).1 z)
      obtain ⟨i, j⟩ := action_preserves_locus_and_orthogonal a x trace_mul_neg base_ad_cube_mul_vec hETwo ((mem_pair_iff2 hCompatEquiv).2 s) u v
      exact ⟨i, ((T, t), (T', t')), s, j⟩
    convert closed_up_of_closed_image c' ((c2 _).1 (closed_tensor_of_ne_zero (weightLevelSet (φ := fun q : B.P r × B.P r => θ q.1) (normExponent.ne p hp) fun q t => normExponent.ne _ t.1) fun q t => normExponent.ne _ t.2))
      using 1
    refine Set.Subset.antisymm (fun Z ⟨t, z, u, v⟩ => ⟨t, (p, z), ⟨⟨hp, u⟩, proportional_refl4 _⟩, v⟩) fun Z ⟨t, q, ⟨u, v⟩, s⟩ =>
      ⟨t, q.2, u.2, MixedShimura2.C.projectively_equivalent_trans (mem_of_proportional ((c2 _).2 (weightLevelSet (hSecondBound7.ne _ (m _ u.2)) fun q t => hSecondBound7.ne _ (m₂ q t))) (p := (p, q.2))
        ⟨⟨hp, u.2⟩, proportional_refl4 _⟩ u (tensor_proportional2 v (proportional_refl4 _))).2 s⟩
  have hPreimage : ∀ W, Closed2 (B.X r) (coordForm θ) W → {z ∈ B.X r | pairPoint e p z ∈ up (B₂.X (r + r)) Θ (pairPoint e p) W} = W :=
    fun W c => Set.ext fun z => ⟨fun h => (mem_up_iff m ((cl W).1 c) h.1).1 h.2, fun h => ⟨closed_subset_ambient c h, (mem_up_iff m ((cl W).1 c) (closed_subset_ambient c h)).2 h⟩⟩
  have hy : MixedShimura2.K.ClosedLatticeEmbedding.ClosedSetUnionIsomorphism (B.X r) (coordForm θ) (B₂.X (r + r)) (coordForm Θ) (up (B₂.X (r + r)) Θ (pairPoint e p)) :=
    ⟨fun W W₁ => by ext T; simp only [MixedShimura2.ProjectiveTransfer.up, Set.mem_union, Set.mem_ofPred_eq, or_and_right, exists_or, and_or_left],
      by simp [MixedShimura2.ProjectiveTransfer.up], ⟨fun W c => ⟨closed_up_of_closed_image hSubvar ((cl W).1 c), fun T ⟨x, p, hp, e⟩ => ⟨x, p, closed_subset_ambient c hp, e⟩⟩,
        fun W c W₁ c₁ e => by rw [← hPreimage W c, e, hPreimage W₁ c₁], fun W' c => ⟨_, (cl _).2 (dropUnit m c.1), up_preimage_eq_of_subset m c.1 c.2⟩⟩,
      no.union, no.empty, ⟨∅, by simp, by simp⟩⟩
  have hLevelSub : ∀ l z, IsAdmissibleExtension l (pairPoint e p z) → modular_uniform_below_budget (g + g) (hLeMul3 𝔲) ≤ l.1 → Subvariety2 (B.X r) (coordForm θ) (levelOrbit M {w | IsAdmissibleExtension l (pairPoint e p w)}) ∧
      dim (B.X r) (coordForm θ) (levelOrbit M {w | IsAdmissibleExtension l (pairPoint e p w)}) + finrank ℚ 𝔲 =
        finrank ℂ ↥(MixedDatum.tangent4 (pairedLocus l (pairPoint e p z)) (pairPoint e p z) ⊓ MixedDatum.tangent4 (pairPoint e p '' B.X r) (pairPoint e p z)) := fun l z h u => by
    have t := (mem_of_admissible_pairIndex hCompatEquiv h).2
    obtain ⟨k, o, u', q⟩ := eval2 a y hCompatEquiv hyPolar h u
    obtain ⟨k₁, o₁, q₁, d⟩ := slotDegree k z o
    obtain ⟨k₂, o₂, q₂, -⟩ := slotDegree (𝔭, ⊤) z ⟨(p2 _ t.1).1.left_combined_of_linear_input a.l, (paired_point_mem_domain B t.1).2 t.2, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩
    rw [show pairedLocus (𝔭, ⊤) z = B.X r from Set.ext fun w => ⟨fun s => ⟨s.1.1, (paired_point_mem_domain B s.1.1).1 s.2.1⟩,
      fun s => ⟨(p2 _ t.1).2.1.ge s.1, (paired_point_mem_domain B s.1).2 s.2, L.mem_realSpan_top⟩⟩] at q₂
    have q₃ : pairedLocus l (pairPoint e p z) ∩ pairedLocus k₂ (pairPoint e p z) = pairedLocus k₁ (pairPoint e p z) := by
      rw [show pairedLocus k₂ (pairPoint e p z) = _ from q₂, show pairedLocus k₁ (pairPoint e p z) = _ from q₁, q]
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨s, w, -, rfl⟩
        exact ⟨w, ((ad _ _ h).2 _).1 s, rfl⟩
      · rintro _ ⟨w, s, rfl⟩
        exact ⟨((ad _ _ h).2 _).2 s, w, (mem_of_admissible_pairIndex hCompatEquiv s).2, rfl⟩
    rw [← q, ← show pairedLocus k₂ (pairPoint e p z) = pairPoint e p '' B.X r from q₂, ← (routing_lower_bound _ _ B₂ l _ (ad _ _ h).1).2.2.1 k₂ o₂,
      ((hLevel _ _ (ad _ _ h).1).2.2.2 k₂ o₂).2.1, q₃, (routing_lower_bound _ _ B₂ k₁ (pairPoint e p z) o₁).2.1, show hFinMod k₁ (pairPoint e p z) = _ from d]
    exact al k z o u'
  have hSubvariety : ∀ S, IsOptimalOrbit M 𝔲 p S → Subvariety2 (B.X r) (coordForm θ) S := fun S h => by
    obtain ⟨l, z, k, u, rfl⟩ := hPerm.1 h
    exact (hLevelSub l z k u).1
  have am : ∀ z ∈ B.X r, IsAdmissibleExtension (specialHull (hLeMul3 𝔲) (pairPoint e p z)) (pairPoint e p z) := fun z t => ((l1 _ _ B₂).1 _ (doubled_sub_symm hyPolar) _ (m z t)).1
  let F := fun z => levelOrbit M {w | IsAdmissibleExtension (specialHull (hLeMul3 𝔲) (pairPoint e p z)) (pairPoint e p w)}
  have hFSub : ∀ z ∈ B.X r, IsOptimalOrbit M 𝔲 p (F z) := fun z t => hPerm.2 ⟨_, z, am z t, le_sup_right, rfl⟩
  have hFSubset : ∀ S, IsOptimalOrbit M 𝔲 p S → ∀ z ∈ S, F z ⊆ S := fun S h => by
    obtain ⟨l, -, -, u, rfl⟩ := hPerm.1 h
    rintro _ ⟨γ, i, δ, j, w, s, rfl⟩
    refine (orbit_hull_mono fun t k => ?_).trans (orbit_is_invariant_family a fun _ s => (mem_of_admissible_pairIndex hCompatEquiv s).2)
    have hNormalized6 := (mem_of_admissible_pairIndex hCompatEquiv s).2
    have i' := MixedShimura2.fixes_low_of_mem_level_group a.l i
    have mt := (action_preserves_locus_and_orthogonal a x trace_mul_neg base_ad_cube_mul_vec hParam16 (mem_of_admissible_pairIndex hCompatEquiv k).2 (inv_mem i) (inv_mem j)).1
    have hInvCancel : modularAction γ δ (modularAction γ⁻¹ δ⁻¹ t) = t := by simpa using action_inv_cancel4 a (MixedShimura2.fixes_low_inv a.l i') δ⁻¹ (mem_of_admissible_pairIndex hCompatEquiv k).2
    obtain ⟨γ', c, δ', d, f⟩ := pairIndex_equivariant a hCompatEquiv x.lv hp i' (roundedWeight_le_scaled x.lv _ base_ad_cube_mul_vec j)
    have k' := ((ad _ _ (am _ (action_preserves_locus_and_orthogonal a x trace_mul_neg base_ad_cube_mul_vec hParam16 hNormalized6 i j).1)).2 _).2 k
    rw [f w hNormalized6, ← (modular_action_preserves_canonical trace_mul_neg l1 (doubled_sub_symm hyPolar) c d (m w hNormalized6)).2.1, ← hInvCancel, f _ mt] at k'
    obtain ⟨Z, z, q⟩ := k'
    have z := ((ad _ _ s).2 _).1 (locus_mono2 (canonical_le_of_admissible a s u) _ z)
    refine ⟨γ, i, δ, j, _, ?_, hInvCancel.symm⟩
    rwa [Set.mem_setOf_eq, ← action_inv_cancel4 a c δ' (m _ mt), ← q, action_inv_cancel4 a c δ' ⟨z.1.1, (paired_point_mem_domain B₂ z.1.1).1 z.2.1⟩]
  have ex : ∀ W, Subvariety2 (B.X r) (coordForm θ) W → ∃ z ∈ W, W ⊆ F z := fun W h => by
    have := @countable_lie_subalgebras _ (r + r) B₂
    obtain ⟨_, ⟨z, u, rfl⟩, v⟩ := w0 W (F '' W) h ((Set.countable_range fun l => levelOrbit M {w | IsAdmissibleExtension l (pairPoint e p w)}).mono
      (by rintro _ ⟨z, -, rfl⟩; exact ⟨_, rfl⟩)) (by rintro _ ⟨z, u, rfl⟩; exact (hSubvariety _ (hFSub z (closed_subset_ambient h.1 u))).1)
      fun z u => ⟨_, ⟨z, u, rfl⟩, mem_orbit_hull (am z (closed_subset_ambient h.1 u))⟩
    exact ⟨z, u, v⟩
  have le : ∀ W, Subvariety2 (B.X r) (coordForm θ) W → ∀ z ∈ W, W ⊆ F z → IsLeast {S | IsOptimalOrbit M 𝔲 p S ∧ W ⊆ S} (F z) :=
    fun W h z u v => ⟨⟨hFSub z (closed_subset_ambient h.1 u), v⟩, fun S s => hFSubset S s.1 z (s.2 u)⟩
  have hMaximal : ∀ W, Subvariety2 (B.X r) (coordForm θ) W → ∀ z ∈ W, W ⊆ F z →
      sectionMassDefect (B₂.X (r + r)) (coordForm Θ) (SpecialSet2 M (hLeMul3 𝔲)) (up (B₂.X (r + r)) Θ (pairPoint e p) W) + finrank ℚ (hLeMul3 𝔲) + dim (B.X r) (coordForm θ) (F z) =
        sectionMassDefect (B.X r) (coordForm θ) (IsOptimalOrbit M 𝔲 p) W + hFinMod (specialHull (hLeMul3 𝔲) (pairPoint e p z)) (pairPoint e p z) := fun W h z u v => by
    have t := closed_subset_ambient h.1 u
    obtain ⟨s1, s2⟩ := auxInput4.least _ (m z t)
    have c := (auxInput4.sub _ s1.1).1.1
    have c' := (cl _).2 (dropUnit m c)
    have hImageMem : ∀ w ∈ F z, pairPoint e p w ∈ toFamily2 M (hLeMul3 𝔲) (pairPoint e p z) := by
      rintro _ ⟨γ, b, δ, d, w, f, rfl⟩
      obtain ⟨n1, hN1⟩ := action_preserves_locus_and_orthogonal a x trace_mul_neg base_ad_cube_mul_vec hParam16 (mem_of_admissible_pairIndex hCompatEquiv f).2 b d
      exact (mem_of_proportional c' ⟨(mem_of_admissible_pairIndex hCompatEquiv f).2, mem_orbit_hull (((ad _ _ (am z t)).2 _).2 f)⟩ n1 hN1).2
    rw [defect_eq_dim_sub_of_least a.G.f.hNSucc no (le W h z u v), defect_eq_dim_sub_of_least a.G.f.hNSucc hFieldSpec6 (SpecialSet2 := SpecialSet2 M (hLeMul3 𝔲)) (Z := toFamily2 M (hLeMul3 𝔲) (pairPoint e p z))
      (W := up (B₂.X (r + r)) Θ (pairPoint e p) W)
      ⟨⟨s1.1, fun Z ⟨i, w, j, k⟩ => mem_of_proportional c (hImageMem w (v j)) i k⟩, fun S s => s2 ⟨s.1, s.2 ⟨m z t, z, u, proportional_refl4 _⟩⟩⟩,
      ← (al₂ _ _ (ad _ _ (am z t)).1 le_sup_right).2]
    have := MixedShimura2.K.ClosedLatticeEmbedding.dim_eq3 hy h.1
    unfold MixedDatum.toFamily2
    omega
  refine ⟨⟨hSubvariety, fun W h => let ⟨z, u, v⟩ := ex W h; ⟨_, le W h z u v⟩⟩, fun V hV => Set.Finite.of_finite_image
    ((zp _ ((MixedShimura2.K.ClosedLatticeEmbedding.subvariety_iff_map hy hV.1).1 hV)).subset ?_) (hy.B.injOn.mono fun W o => o.1.1)⟩
  rintro _ ⟨W, o, rfl⟩
  refine ⟨(MixedShimura2.K.ClosedLatticeEmbedding.subvariety_iff_map hy o.1.1).1 o.1, MixedShimura2.K.ClosedLatticeEmbedding.mono hy o.2.1, fun W' c1 c2 hWSub => ?_⟩
  obtain ⟨W₁, c, rfl⟩ := MixedShimura2.K.ClosedLatticeEmbedding.exists_closed_preimage hy c1.1 (hWSub.trans (MixedShimura2.K.ClosedLatticeEmbedding.commutant_bound_of_pow_sub hy hV.1).2)
  have s := (MixedShimura2.K.ClosedLatticeEmbedding.subvariety_iff_map hy c).2 c1
  have hDimLt := (MixedShimura2.K.ClosedLatticeEmbedding.ssubset_iff_map_ssubset hy o.1.1 c).2 c2
  have lt := o.2.2 W₁ s hDimLt (MixedShimura2.K.ClosedLatticeEmbedding.subset_of_image_subset hy c hV.1 hWSub)
  obtain ⟨z, u, v⟩ := ex W o.1
  obtain ⟨z₁, u₁, v₁⟩ := ex W₁ s
  obtain ⟨γ, b, δ, d, w, f, rfl⟩ := v₁ (hDimLt.1 u)
  have hNormalized6 := (mem_of_admissible_pairIndex hCompatEquiv f).2
  have d1 := hMaximal W o.1 w (mem_of_proportional o.1.1 u hNormalized6 (MixedShimura2.C.projectively_equivalent_symm (action_preserves_locus_and_orthogonal a x trace_mul_neg base_ad_cube_mul_vec hParam16 hNormalized6 b d).2))
    (v.trans (hFSubset _ (hFSub w hNormalized6) _ ⟨γ, b, δ, d, w, am w hNormalized6, rfl⟩))
  have d2 := hMaximal W₁ s z₁ u₁ v₁
  have d3 : dim _ _ (F w) + _ = _ := (hLevelSub _ w (am w hNormalized6) le_sup_right).2
  have hDimEq : dim _ _ (F z₁) + _ = _ := (hLevelSub _ w f le_sup_right).2
  have hLocal := finrank_add_finrank_inf_le_of_le (tangent_span_mono2 (locus_mono2 (canonical_le_of_admissible a f le_sup_right) (pairPoint e p w)) (pairPoint e p w)) (MixedDatum.tangent4 (pairPoint e p '' B.X r) (pairPoint e p w))
  rw [(routing_lower_bound _ _ B₂ _ _ (ad _ _ (am w hNormalized6)).1).2.1, (routing_lower_bound _ _ B₂ _ _ (ad _ _ f).1).2.1,
    ← ((hLevel _ _ (ad _ _ f).1).2.2.1 _ (((ad _ _ f).2 _).2 (am z₁ (closed_subset_ambient c u₁)))).2.2.1] at hLocal
  omega
omit trace_mul_neg base_ad_cube_mul_vec

theorem jacobian_control_of_inputs (y : AuxiliaryConstructionInputs) (routing_lower_bound : SpecialLocalParametrization) : jacobianControlFromInputs := by
  intro trace_mul_neg l1 _ slotDegree _ normExponent _ al w0 S sp zp g
  refine MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (a.b.frobBase (g + g)) (a.b.stabilizer2 (g + g))))
    (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (normExponent g) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (al g) (w0 g)))) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (normExponent (g + g)) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (al (g + g)) (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (sp (g + g)) (zp (g + g)))))) ?_
  rintro M m0 ⟨⟨⟨⟨c, 𝒮, hg⟩, ⟨c₂, hC2, hg₂⟩, mu⟩, normExponent, al, w0⟩, hSecondBound7, al₂, sp, zp⟩ r 𝔲 𝒟 base_ad_cube_mul_vec B p hp
  obtain ⟨B₂, e, hCompatEquiv⟩ : ∃ (B₂ : MixedDatum (g + g)) (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n), IsProductDatum e :=
    let ⟨D, e, hCompatEquiv⟩ := y.pd B.D B.D
    let ⟨S, ρ, π, s⟩ := y.exists_representation_and_projection (g + g)
    let ⟨E, f, q⟩ := y.pd S D
    ⟨⟨D, S, E, ρ, π, f, s, q⟩, e, hCompatEquiv⟩
  obtain ⟨hMuSpec⟩ := mu (r + r) _ (doubled_sub_symm 𝒟.symm)
  have b := ((S.C B.D).base M m0 base_ad_cube_mul_vec).1
  have b₂ := ((S.C B₂.D).base M m0 base_ad_cube_mul_vec).1
  obtain ⟨⟨𝒯, normExponent⟩, hParam16⟩ := normExponent r 𝔲 𝒟 base_ad_cube_mul_vec B _ _ _ b
  obtain ⟨⟨pairedTheta, hSecondBound7⟩, hETwo⟩ := hSecondBound7 _ _ hMuSpec base_ad_cube_mul_vec B₂ _ _ _ b₂
  obtain ⟨ζ, -, sp⟩ := sp _ _ hMuSpec base_ad_cube_mul_vec B₂
  exact closure_and_finite_of_product_inputs a x trace_mul_neg base_ad_cube_mul_vec y l1 routing_lower_bound slotDegree hCompatEquiv 𝒟.symm normExponent hParam16 hSecondBound7 hETwo (al r 𝔲 𝒟 base_ad_cube_mul_vec B _ _ _ b) (al₂ _ _ hMuSpec base_ad_cube_mul_vec B₂ _ _ _ b₂)
    (w0 r 𝔲 𝒟 base_ad_cube_mul_vec B _ _ _ b).2 sp (zp _ _ hMuSpec base_ad_cube_mul_vec B₂)
    (closed_product_iff_closed_combined a x hCompatEquiv base_ad_cube_mul_vec (a.b.hMLeB2 g r M c 𝒮 hg) (a.b.hMLeB2 _ _ M c₂ hC2 hg₂) 𝒟 hMuSpec b b₂) hp
end MixedShimura3.T
