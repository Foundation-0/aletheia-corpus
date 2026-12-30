import ZilberPink.Shimura.SpecialSubdomains.Algebraicity
import ZilberPink.Shimura.HermitianDomains.KillingForm

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink
open Matrix Complex MvPolynomial
open SiegelZilberPink (Par Lev RkLe ent ex)
namespace SubvarietyGenericStructure
open ShimuraZilberPink.L
variable {n : ℕ} {D : LieLatticeDatum} {U U' : RationalSubspace₃ D.n} {x y : CoordVector D.n ℝ} {γ : IntegralGL₃ D.n}

theorem act_mul (γ δ : IntegralGL₃ n) (v : CoordVector n ℝ) : act (γ * δ) v = act γ (act δ v) := by
  change gm ℝ (γ * δ) *ᵥ v = gm ℝ γ *ᵥ gm ℝ δ *ᵥ v
  rw [gm_mul, mulVec_mulVec]
theorem act_one (v : CoordVector n ℝ) : act 1 v = v := by
  change gm ℝ 1 *ᵥ v = v
  rw [gm_one, one_mulVec]
theorem mulVec_ratCast_eq_act (γ : IntegralGL₃ n) : (qr (gq γ)).mulVec = act γ := by
  have : qr (gq γ) = gm ℝ γ := by ext i j; simp [qr, gq]
  rw [this]; rfl
theorem sub_orb (Γ : Subgroup (IntegralGL₃ n)) (S : Set (CoordVector n ℝ)) : S ⊆ orb Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (act_one v).symm⟩
theorem amem (h : IsAut D.L D.y₀ γ) (hx : x ∈ D.X) : act γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mem_pts_of_mem_domain (hx : x ∈ D.X) : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
theorem ratCast_mulVec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : CoordVector n ℚ) : cq (A *ᵥ a) = qr A *ᵥ cq a := by
  funext i; simp [cq, qr, mulVec, dotProduct]
theorem intCast_mulVec₂ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : CoordVector n ℤ) : cz (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ cz a := by
  funext i; simp [cz, mulVec, dotProduct]
theorem ad_ratCast (a : CoordVector D.n ℚ) : ad D.L ℝ (cq a) = qr (ad D.L ℚ a) := by
  ext p q; simp [ad, cq, qr, Matrix.sum_apply]
theorem killingForm_cq_eq_ratCast (a b : CoordVector D.n ℚ) : cq a ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ cq b = ((a ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [cq, killingFormMatrix, mulVec, dotProduct]
theorem ratCast_mem_realSpan {V : RationalSubspace₃ n} {a : CoordVector n ℚ} (h : a ∈ V) : cq a ∈ rs V := Submodule.subset_span ⟨a, h, rfl⟩
theorem realSpan_mono₅ {V V' : RationalSubspace₃ n} (h : V ≤ V') : rs V ≤ rs V' := Submodule.span_mono (Set.image_mono h)
theorem map_mem_of_mem_realSpan₂ {V : RationalSubspace₃ n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : CoordVector n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (cq a) ∈ W) {v : CoordVector n ℝ} (hv : v ∈ rs V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) hv
theorem ad_mulVec_mem_realSpan_of_normalises (h : D.Nor U y) {v : CoordVector D.n ℝ} (hv : v ∈ rs U) : ad D.L ℝ y *ᵥ v ∈ rs U :=
  map_mem_of_mem_realSpan₂ (ad D.L ℝ y).mulVecLin _ h.2.2 hv
theorem involution_mulVec_mem_realSpan (h : D.Nor U y) {v : CoordVector D.n ℝ} (hv : v ∈ rs U) : tht D.L y *ᵥ v ∈ rs U := by
  rw [tht, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem hv (Submodule.smul_mem _ _ (ad_mulVec_mem_realSpan_of_normalises h (ad_mulVec_mem_realSpan_of_normalises h hv)))
theorem normalises_of_admissible (h : D.Adm U y) : D.Nor U y := ⟨h.1, h.2.1, fun a ha => by
  rw [ad_alt]
  exact neg_mem (map_mem_of_mem_realSpan₂ (ad D.L ℝ (cq a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, ad_ratCast, ← ratCast_mulVec]; exact ratCast_mem_realSpan (h.2.1 a ha b hb)) h.2.2)⟩
theorem normalises_bot (h : y ∈ D.X) : D.Nor ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show cq (0 : CoordVector D.n ℚ) = 0 by funext i; simp [cq], mulVec_zero]; exact zero_mem _⟩
theorem self_mem_ws_of_mem_X (h : y ∈ D.X) : y ∈ D.ws U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem weaklySpecial_eq_of_sub_mem_realSpan (h : x - y ∈ rs U) : D.ws U x = D.ws U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem isClosed_ws_of_isClosed_X (h : IsClosed D.X) : IsClosed (D.ws U y) :=
  h.inter ((rs U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem maj_eq_neg_killingForm_involution (u v : CoordVector D.n ℝ) : u ⬝ᵥ D.maj y *ᵥ v = -(u ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ tht D.L y *ᵥ v) := by
  rw [LieLatticeDatum.maj, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem maj_posDef_of_mem_X (h : y ∈ D.X) : (D.maj y).PosDef := (mem_pts_of_mem_domain h).2
theorem nondeg (h : D.Nor U y) {w : CoordVector D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (maj_posDef_of_mem_X h.1).dotProduct_mulVec_pos (x := cq w) fun e => ne (funext fun i => by simpa [cq] using congrFun e i)
  have z := map_mem_of_mem_realSpan₂ (Matrix.toLinearMap₂' ℝ (killingFormMatrix D.L ℝ) (cq w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', killingForm_cq_eq_ratCast, o a ha]; simp) (involution_mulVec_mem_realSpan h (ratCast_mem_realSpan hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, maj_eq_neg_killingForm_involution, z, neg_zero] at p
  exact p.false
theorem den_map (h : IsAut D.L D.y₀ γ) {N : ℕ} (d : D.Den U N) : D.Den (U.map (gq γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (intCast_mulVec₂ _ _).symm⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have e : (N : ℚ) • cz a - cz (γ.1 *ᵥ b) = gm ℚ γ *ᵥ ((N : ℚ) • cz (γ⁻¹.1 *ᵥ a) - cz b) := by
    rw [mulVec_sub, mulVec_smul, intCast_mulVec₂, intCast_mulVec₂, mulVec_mulVec, (gm_inv γ).1, one_mulVec]
  rw [e, ← o v hv, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ gm ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, killingMatrix_aut_invariant h]
theorem tr (lv : F.LevelCharacterisation) (l12 : F.WeaklySpecialIsoInvariance) (h : IsAut D.L D.y₀ γ) (o : D.Nor U y) :
    D.Nor (U.map (gq γ).mulVecLin) (act γ y) ∧ act γ '' D.ws U y = D.ws (U.map (gq γ).mulVecLin) (act γ y) ∧
      D.md (U.map (gq γ).mulVecLin) (act γ y) = D.md U y := by
  obtain ⟨a, b, c, -⟩ := l12 D D _ U y ((lv D 1).2 γ h) o
  rw [mulVec_ratCast_eq_act] at a b c
  exact ⟨a, b, c⟩
theorem act_mem_realSpan_map {v : CoordVector D.n ℝ} (hv : v ∈ rs U) : act γ v ∈ rs (U.map (gq γ).mulVecLin) := by
  rw [← mulVec_ratCast_eq_act]
  exact map_mem_of_mem_realSpan₂ (qr (gq γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← ratCast_mulVec]; exact ratCast_mem_realSpan ⟨a, ha, rfl⟩) hv

theorem t0s (lv : F.LevelCharacterisation) (l5 : F.L5) (l9 : F.L9) (l12 : F.WeaklySpecialIsoInvariance) (alg : WeaklySpecialAlgebraic₂) : F.T0s := by
  rintro D _ κ _ θ 𝒯 m0 m3 b rfl
  have dw : ∀ U y, D.Adm U y → domain D.L D.y₀ U = D.ws U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.Spc S ↔ ∃ U y, D.Adm U y ∧ S = orb (D.lev 3) (D.ws U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← dw U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [dw U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (l5 D ⊥ p (normalises_bot hp)).2.2.2.2.1
  have le : ∀ U, D.Adm U p → D.ws (D.mt p) p ⊆ D.ws U p := fun U a v h => ⟨h.1, realSpan_mono₅ (V := D.mt p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.Adm U y → p ∈ orb (D.lev 3) (D.ws U y) → ∃ γ ∈ D.lev 3, D.Adm (U.map (gq γ).mulVecLin) p ∧
      act γ '' D.ws U y = D.ws (U.map (gq γ).mulVecLin) p ∧ D.md (U.map (gq γ).mulVecLin) p = D.md U y := by
    rintro U y a ⟨γ, hγ, v, hv, rfl⟩
    obtain ⟨o, e⟩ := (l9 D U y (normalises_of_admissible a)).1 v hv
    obtain ⟨c, d, f⟩ := tr lv l12 (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, act_mem_realSpan_map (by simpa using add_mem hv.2 a.2.2)⟩, by rw [← d, weaklySpecial_eq_of_sub_mem_realSpan hv.2], f.trans e⟩
  have dm := fun U y (a : D.Adm U y) => (alg D 3 κ θ 𝒯 m0 m3 b U y (normalises_of_admissible a)).2
  have me : p ∈ D.spA p := sub_orb _ _ (self_mem_ws_of_mem_X hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, me⟩, fun S h => ?_⟩, dm _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c hv)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (act_mul _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ me)
    exact ⟨_, c, f.trans ((dm U y a).symm.trans ((congrArg _ e.symm).trans (dm _ _ am))),
      den_map (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (orb (D.lev 3)) (((l9 D _ p (normalises_of_admissible am)).2.1 U (normalises_of_admissible a) (le U a)).2 e.le)⟩
end SubvarietyGenericStructure

end ShimuraZilberPink
