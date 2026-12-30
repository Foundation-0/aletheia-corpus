import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.TorusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace RuleFresh

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W}

theorem frameLevel_up {S : Sys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : RuleData S U lam m) (h : GG) (a : ℕ) :
    (frameLevel R h 1 a).up = h • S.zM (gam U) lam (Function.Embedding.refl ℕ) (sp (eA a : AA p m)) := by
  have one : homFiltration (R.X.act.keepsLg 1) (R.X.nl a).up = (R.X.nl a).up := Fil.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inl (Submodule.fg_span_singleton _)), ← ExactModuleSystem.nl_up_eq_zeta_span_eA, ← one]
  exact Fil.ext (funext fun _ => rfl)

theorem frameLevel_dn {S : Sys D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : RuleData S U lam m) (h : GG) (a : ℕ) :
    (frameLevel R h 1 a).dn = h • S.zM (gam U) lam (Function.Embedding.refl ℕ) (hyp (1 : FinitaryGLZModPow p m) a) := by
  have one : homFiltration (R.X.act.keepsLg 1) (R.X.nl a).dn = (R.X.nl a).dn := Fil.ext (funext fun _ => R.X.act.one Unit _)
  rw [← R.val _ (.inr (cof_hyp 1 a)), ← ExactModuleSystem.nameLevel_down, ← one]
  exact Fil.ext (funext fun _ => rfl)

theorem livesOn_line [W.IsDense] (S : Sys D) {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (m a : ℕ) :
    JetTheory.LivesOn {nam p m ι a} (S.zM γ lam ι (sp (eA a : AA p m))) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (Submodule.fg_span_singleton _)]
  refine (S.zF_inN_and_fix_and_norm_sq_of_fg hγ (Submodule.fg_span_singleton _)).2.1.livesOn fun ω ω' e => funext fun v => ?_
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  show fm ι v.1 ω = fm ι v.1 ω'
  rw [← hc, fm, JetTheory.form_smul]
  exact congrArg (c * ·) (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _) e)

theorem livesOn_perm {X : Type} [MulAction JetTheory.Ren X] {y : X} {n : Name} (hy : JetTheory.LivesOn {n} y)
    (σ : Equiv.Perm Name) (g : JetTheory.Ren)
    (hg : ∀ I : Finset Name, Var.move g.1 (fine I) = fine (I.image σ) ∧
      Var.move g.1 (off I) = off (I.image σ)) :
    JetTheory.LivesOn {σ n} (g • y) := by
  have hB : (JetTheory.Blk.mk g {n}).LivesOnBlock (g • y) := by
    show JetTheory.LivesOn {n} (g⁻¹ • g • y)
    rwa [inv_smul_smul]
  have := (JetTheory.Blk.on_congr (B := ⟨g, {n}⟩) (B' := JetTheory.Blk.names {σ n}) ?_ ?_ (g • y)).1 hB
  · simpa [JetTheory.Blk.LivesOnBlock, JetTheory.Blk.names] using this
  · show Var.move g.1 (fine {n}) = Var.move (1 : JetTheory.Ren).1 (fine {σ n})
    rw [(hg _).1, Finset.image_singleton]
    rfl
  · show Var.move g.1 (off {n}) = Var.move (1 : JetTheory.Ren).1 (off {σ n})
    rw [(hg _).2, Finset.image_singleton]
    rfl

end RuleFresh

open RuleFresh in
theorem ruleFresh : RuleFresh := by
  intro cs rm tk tm hz _ p _ _ W _ D S U lam m hU hUI ok R A B _ _ _ _ Z Z' hZ hZ'
  let ι := Function.Embedding.refl ℕ
  let E : ℕ → JetTheory.NameSampleSpace → ZMod (p ^ (m + 1)) := fun l => fm ι (eA l : AA p m)
  obtain ⟨I, hI⟩ := (carrier m Z).2
  obtain ⟨I', hI'⟩ := (carrier m Z').2
  set M := (I ∪ I').sup (fun n : Name => n.2) + Fintype.card A + 1 with hM
  let F : B → ℕ := fun b => M + Fintype.equivFin B b
  have far : ∀ b, JetTheory.nm (p ^ (m + 1)) (F b) ∉ I ∪ I' := fun b hb => by
    have := Finset.le_sup (f := fun n : Name => n.2) hb
    simp only [JetTheory.nm, F] at this
    omega
  let t : A ⊕ B → ℕ := Sum.elim (nameOf A) F
  have tinj : Function.Injective t := by
    have low : ∀ x, nameOf A x ≤ Fintype.card A := fun x => (Fintype.equivFin A x).isLt
    rintro (x | x) (y | y) e
    · exact congrArg Sum.inl ((nameOf A).injective e)
    · have := low x
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · have := low y
      simp only [t, Sum.elim_inl, Sum.elim_inr, F] at e
      omega
    · simp only [t, Sum.elim_inr, F] at e
      exact congrArg Sum.inr ((Fintype.equivFin B).injective (Fin.ext (by omega)))
  set c := nameOf (A ⊕ B)
  let τ : ℕ → ℕ := fun l => if h : ∃ k, c k = l then t h.choose else l
  have hτ : ∀ k, τ (c k) = t k := fun k => by
    have ex : ∃ k', c k' = c k := ⟨k, rfl⟩
    simp only [τ, ex, ↓reduceDIte]
    exact congrArg t (c.injective ex.choose_spec)
  let f : Name → Name := fun n => (n.1, τ n.2)
  let I₀ : Finset Name := Finset.univ.image fun k => JetTheory.nm (p ^ (m + 1)) (c k)
  have inj : Set.InjOn f I₀ := by
    intro n₁ h₁ n₂ h₂ e
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 h₂
    have : t k₁ = t k₂ := by
      rw [← hτ, ← hτ]
      exact congrArg Prod.snd e
    rw [tinj this]
  obtain ⟨σ, S₀, keep, onI, fix⟩ := NamePerm.exists_perm_extending I₀ f inj fun _ _ => rfl
  have hσ : ∀ k, σ (JetTheory.nm (p ^ (m + 1)) (c k)) = JetTheory.nm (p ^ (m + 1)) (t k) := fun k => by
    rw [onI _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))]
    show (_, τ (c k)) = _
    rw [hτ]
    rfl
  obtain ⟨g₀, hg₀, act, moves⟩ := exists_renaming_of_perm σ
    (fun n => by show (σ n).1 + 2 = n.1 + 2; rw [keep]) S₀ fix
  let π : JetTheory.Ren := ⟨g₀, S₀, hg₀⟩
  have hπ : ∀ k, JetTheory.variableMap₂ π (E (c k)) = E (t k) := fun k => by
    funext ω
    show fm ι (eA (c k)) (g₀.symm ω) = fm ι (eA (t k)) ω
    simp only [fm, eA, JetTheory.form_single]
    show (((g₀.symm ω (JetTheory.nm (p ^ (m + 1)) (c k))) : ℕ) : ZMod (p ^ (m + 1))) = ((ω (JetTheory.nm (p ^ (m + 1)) (t k)) : ℕ) : ZMod (p ^ (m + 1)))
    have := act (g₀.symm ω) (JetTheory.nm (p ^ (m + 1)) (c k))
    rw [Equiv.apply_symm_apply, hσ] at this
    rw [this]
  let V : B → JetTheory.NameSampleSpace → ZMod (p ^ (m + 1)) := fun b => E (F b)
  have fixV : ∀ {J : Finset Name} {g : JetTheory.Ren}, Renaming g.1 J → J ⊆ I ∪ I' →
      ∀ b, JetTheory.variableMap₂ g (V b) = V b := fun hJ sub b =>
    JetTheory.Renaming.varMove_eq_of_disjoint hJ (Finset.disjoint_singleton_right.2 fun h => far b (sub h))
      (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))
  have carry : ∀ (Y : A → JetTheory.NameSampleSpace → ZMod (p ^ (m + 1))), JetTheory.Unif (fun ω α => Y α ω) →
      (∀ b, JetTheory.variableMap₂ (carrier m Y) (V b) = V b) →
      ∀ k, JetTheory.variableMap₂ (carrier m Y * π) (E (c k)) = Sum.elim Y V k := by
    intro Y hY hc k
    show JetTheory.variableMap₂ (carrier m Y) (JetTheory.variableMap₂ π (E (c k))) = _
    rw [hπ]
    cases k with
    | inl x => exact cs p m Y hY x
    | inr b => exact hc b
  have unif : ∀ (Y : A → JetTheory.NameSampleSpace → ZMod (p ^ (m + 1))), JetTheory.Unif (fun ω α => Y α ω) →
      (∀ b, JetTheory.variableMap₂ (carrier m Y) (V b) = V b) → JetTheory.Unif (fun ω α => Sum.elim Y V α ω) := by
    intro Y hY hc
    have := (JetTheory.FrameCones.unif_frm ι (1 : FinitaryGLZModPow p m) c).variableMap₃ (carrier m Y * π)
    convert this using 1
    funext ω α
    exact (congrFun (carry Y hY hc α) ω).symm
  have level : ∀ (Y : A → JetTheory.NameSampleSpace → ZMod (p ^ (m + 1))) (hY : JetTheory.Unif (fun ω α => Y α ω))
      (hc : ∀ b, JetTheory.variableMap₂ (carrier m Y) (V b) = V b) (b : B),
      IsTorusLevel (S.comb (gam U) (m + 1)) (ruleOf R) (Sum.elim Y V) (.inr b)
        (frameLevel R (carrier m Y * π) 1 (c (.inr b))) := fun Y hY hc b =>
    ⟨tk p W D S U lam m hU hUI ok R (Sum.elim Y V) (carrier m Y * π) 1 (.inr b) (unif Y hY hc) rfl (mv_one _)
        (carry Y hY hc),
      tm cs rm p W D S U lam m hU hUI ok R (Sum.elim Y V) (carrier m Y * π) 1 (.inr b) (unif Y hY hc) rfl (mv_one _)
        (carry Y hY hc)⟩
  have hV := fixV hI Finset.subset_union_left
  have hV' := fixV hI' Finset.subset_union_right
  refine ⟨V, unif Z hZ hV, unif Z' hZ' hV', fun b => ⟨_, level Z hZ hV b, ?_⟩⟩
  convert level Z' hZ' hV' b using 1
  have move : ∀ {J : Finset Name} {g : JetTheory.Ren}, Renaming g.1 J → J ⊆ I ∪ I' → ∀ {y : W.M.F},
      JetTheory.LivesOn {JetTheory.nm (p ^ (m + 1)) (c (.inr b))} y → (g * π) • y = π • y := by
    intro J g hJ sub y hy
    rw [mul_smul]
    refine livesOn_perm hy σ π moves g J hJ (Finset.disjoint_singleton_left.2 fun h => far b (sub ?_))
    rw [hσ] at h
    exact h
  have up := livesOn_line S ok.pf lam ι m (c (.inr b))
  have dn := (hz p W D S U lam m ι (c (.inr b)) hU hUI ok).2
  refine Lvl.ext ?_ ?_
  · rw [frameLevel_up, frameLevel_up, move hI Finset.subset_union_left up, move hI' Finset.subset_union_right up]
  · rw [frameLevel_dn, frameLevel_dn, move hI Finset.subset_union_left dn, move hI' Finset.subset_union_right dn]

end AbcNumberFields.DegreeFree.Continued
