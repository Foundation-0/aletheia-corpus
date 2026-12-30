import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace RuleSecond

variable {p m : ℕ}

theorem form_finset_sum (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) (u : A → AA p m) :
    fm ι (∑ k, c k • u k) = fun ω => ∑ k, c k * fm ι (u k) ω := by
  funext ω
  let L : AA p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) :=
    { toFun := fun a => fm ι a ω
      map_add' := fun a b => congrFun (JetTheory.form_add ι a b) ω
      map_smul' := fun r a => congrFun (JetTheory.form_smul ι r a) ω }
  change L (∑ k, c k • u k) = ∑ k, c k * L (u k)
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem nameOf_ne_zero {A : Type} [Fintype A] (k : A) : nameOf A k ≠ 0 := by
  simp [nameOf]

theorem sum_apply_name {A : Type} [Fintype A] (j : A ↪ ℕ) (c : A → ZMod (p ^ (m + 1))) (k : A) :
    (∑ k', c k' • eA (j k') : AA p m) (j k) = c k := by
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, eA, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right fun e => hb (j.injective e))
    (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]

theorem sum_apply_zero {A : Type} [Fintype A] (c : A → ZMod (p ^ (m + 1))) :
    (∑ k, c k • eA (nameOf A k) : AA p m) 0 = 0 := by
  simp [Finsupp.finsetSum_apply, fun k => (nameOf_ne_zero k).symm]

theorem shear_apply_of_ne {a b : ℕ} (u : AA p m) (h : b ≠ a) : (basisShear a u).1 (eA b) = eA b := by
  rw [basisShear_apply]
  simp [h]

theorem shear_apply_self {a : ℕ} {u : AA p m} (h : u a = 1) : (basisShear a u).1 (eA a) = u := by
  rw [basisShear_apply]
  conv_rhs => rw [← Finsupp.single_add_erase a u, h]
  simp

theorem map_shear_hyp_self (a : ℕ) (u : AA p m) : mv (basisShear a u) (hyp 1 a) = hyp 1 a := by
  ext w
  simp only [mv, Submodule.mem_map, mem_hyp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((basisShear a u).1 x) a = 0
    rw [basisShear_apply]
    simp [hx]
  · intro hw
    exact ⟨w, hw, by change (basisShear a u).1 w = w; rw [basisShear_apply, hw, zero_smul, add_zero]⟩

theorem map_shear_hyp_zero {a : ℕ} {u : AA p m} (ha : a ≠ 0) (hu : u 0 = 0) :
    mv (basisShear a u) (hyp 1 0) = hyp 1 0 := by
  ext w
  simp only [mv, Submodule.mem_map, mem_hyp]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ((basisShear a u).1 x) 0 = 0
    rw [basisShear_apply]
    simp [hx, hu, Finsupp.erase_ne (Ne.symm ha)]
  · intro hw
    refine ⟨(basisShear a (-u)).1 w, ?_, ?_⟩
    · rw [basisShear_apply]
      simp [hw, hu, Finsupp.erase_ne (Ne.symm ha)]
    · change (basisShear a u).1 ((basisShear a (-u)).1 w) = w
      rw [basisShear_apply, basisShear_apply]
      simp

variable [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W}

theorem zeta_line (S : Sys D) {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) {u : AA p m} (hu : IsUnimodularVector u) :
    S.zM γ lam ι (sp u) = S.G γ (m + 1) (m + 1) (fm ι u) := by
  rw [show sp u = ln u (m + 1) from (line_top u).symm, S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _), S.frameZeta_lineModule hγ hu le_rfl]

end RuleSecond

open RuleSecond in
theorem ruleSecond : RuleSecond := by
  intro carrierSpec move keeps tmove hz _ p _ _ W _ D S U lam m hU hI ok R ι A _ _ i l c hc
  set v : AA p m := ∑ k, c k • eA (i k) with hvd
  set v' : AA p m := ∑ k, c k • eA (nameOf A k) with hv'd
  have hv : v (i l) = 1 := by rw [hvd, sum_apply_name, hc]
  have hv' : v' (nameOf A l) = 1 := by rw [hv'd, sum_apply_name, hc]
  have extend_apply : ∀ k, Function.extend (nameOf A) (fun k => ι (i k)) id (nameOf A k) = ι (i k) :=
    fun k => (nameOf A).injective.extend_apply _ _ k
  have inj : Set.InjOn (fun n : Name => (n.1, Function.extend (nameOf A) (fun k => ι (i k)) id n.2))
      ↑(Finset.univ.image fun k => JetTheory.nm (p ^ (m + 1)) (nameOf A k)) := by
    intro n hn n' hn' e
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hn hn'
    obtain ⟨k, rfl⟩ := hn
    obtain ⟨k', rfl⟩ := hn'
    have e2 := congrArg Prod.snd e
    simp only [JetTheory.nm, extend_apply] at e2
    rw [i.injective (ι.injective e2)]
  obtain ⟨σ, T, hσ1, hσI, hσT⟩ := NamePerm.exists_perm_extending _ _ inj fun _ _ => rfl
  have hσnm : ∀ k, σ (JetTheory.nm (p ^ (m + 1)) (nameOf A k)) = JetTheory.nm (p ^ (m + 1)) (ι (i k)) := fun k => by
    rw [hσI _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    exact Prod.ext rfl (extend_apply k)
  obtain ⟨h₀, hren, happ, hmove⟩ := exists_renaming_of_perm σ
    (fun n => show (σ n).1 + 2 = n.1 + 2 by rw [hσ1]) T hσT
  let h : JetTheory.Ren := ⟨h₀, ⟨T, hren⟩⟩
  have hvar : ∀ k, JetTheory.variableMap₂ h (fm (Function.Embedding.refl ℕ) (eA (nameOf A k) : AA p m)) = fm ι (eA (i k)) := by
    intro k
    funext ω
    simp only [fm, eA, JetTheory.form_single, JetTheory.variableMap₂, Function.comp_apply, JetTheory.coord,
      Function.Embedding.refl_apply]
    rw [← hσnm k, ← happ (h₀.symm ω)]
    simp
  have hform : JetTheory.variableMap₂ h (fm (Function.Embedding.refl ℕ) v') = fm ι v := by
    rw [hv'd, hvd, form_finset_sum, form_finset_sum]
    funext ω
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hvar k]
    rfl
  set g : FinitaryGLZModPow p m := basisShear (nameOf A l) v'
  have hg0 : g.1 (eA 0) = eA 0 := shear_apply_of_ne v' (nameOf_ne_zero l).symm
  have hg1 : mv g (hyp 1 0) = hyp 1 0 := map_shear_hyp_zero (nameOf_ne_zero l) (by rw [hv'd]; exact sum_apply_zero c)
  have hZ : ∀ k, JetTheory.variableMap₂ h (fm (Function.Embedding.refl ℕ) (g.1 (eA (nameOf A k)))) =
      Function.update (fun k => fm ι (eA (i k) : AA p m)) l (fm ι v) k := by
    intro k
    by_cases hk : k = l
    · subst hk
      rw [shear_apply_self hv', Function.update_self, hform]
    · rw [shear_apply_of_ne v' ((nameOf A).injective.ne hk), Function.update_of_ne hk, hvar k]
  have hZu : JetTheory.Unif (fun ω α => Function.update (fun k => fm ι (eA (i k) : AA p m)) l (fm ι v) α ω) := by
    have := (JetTheory.FrameCones.unif_frm (Function.Embedding.refl ℕ) g (nameOf A)).variableMap₃ h
    convert this using 1
    funext ω α
    rw [← hZ α]
    rfl
  refine ⟨frameLevel R h g (nameOf A l), ⟨keeps p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZ,
    tmove carrierSpec move p W D S U lam m hU hI ok R _ h g l hZu hg0 hg1 hZ⟩, ?_, ?_⟩
  · change h • homFiltration R.hφ (R.X.a g • (R.X.nl (nameOf A l)).up) = _
    rw [ExactModuleSystem.nl_up_eq_zeta_span_eA, R.X.a_zeta g (.inl (Submodule.fg_span_singleton _)), sp, mv_span, Set.image_singleton,
      shear_apply_self hv', R.val _ (.inl (Submodule.fg_span_singleton _)), zeta_line S ok.pf lam _ (isUnimodularVector_of_coord_eq_one hv'),
      zeta_line S ok.pf lam _ (isUnimodularVector_of_coord_eq_one hv), (S.isNormalPoint_exactJet ok.pf le_rfl).eqv h _ (unif_form_of_unimodular (isUnimodularVector_of_coord_eq_one hv')), hform]
  · change h • homFiltration R.hφ (R.X.a g • (R.X.nl (nameOf A l)).dn) = _
    have hneg : h • JetTheory.negCoordinateFiltration W {nam p m (Function.Embedding.refl ℕ) (nameOf A l)} =
        JetTheory.negCoordinateFiltration W {nam p m ι (i l)} := by
      have e := JetTheory.Blk.neg_congr (W := W) (B := ⟨h, {nam p m (Function.Embedding.refl ℕ) (nameOf A l)}⟩)
        (B' := JetTheory.Blk.names {nam p m ι (i l)}) (by
          show Var.move h₀ (off _) = Var.move (1 : Equiv.Perm NameSampleSpace) (off _)
          rw [(hmove _).2, Finset.image_singleton, Var.move_one]
          exact congrArg (fun n => off ({n} : Finset Name)) (hσnm l))
      simpa [JetTheory.Blk.neg, JetTheory.Blk.names] using e
    rw [ExactModuleSystem.nameLevel_down, R.X.a_zeta g (.inr (cof_hyp 1 _)), map_shear_hyp_self, R.val _ (.inr (cof_hyp 1 _)),
      (hz p W D S U lam m (Function.Embedding.refl ℕ) (nameOf A l) hU hI ok).1,
      (hz p W D S U lam m ι (i l) hU hI ok).1, JetTheory.g_box, smul_comm h lam,
      (S.isNormalPoint_co ok.pf lam (m + 1)).eqv h _ (unif_form_of_unimodular isUnimodularVector_eA), hvar l, hneg]

end AbcNumberFields.DegreeFree.Continued
