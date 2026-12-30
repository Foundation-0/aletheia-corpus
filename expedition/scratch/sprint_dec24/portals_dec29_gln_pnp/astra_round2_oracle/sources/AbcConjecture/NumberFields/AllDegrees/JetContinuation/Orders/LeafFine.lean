import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafToriStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.ZetaSupport
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.FixedIndex
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.HyperplaneModule

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace LeafFine
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} (S : Sys D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem smul_modelZeta_line_of_unimodular (ok : Ok p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (g : JetTheory.Ren) {a : AA p m}
    (ha : IsUnimodularVector a) {i : ℕ} (hi : i ≤ m + 1) :
    g • S.zM (gam U) lam ι (ln a i) = S.G (gam U) (m + 1) i (JetTheory.variableMap₂ g (fm ι a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a i), S.frameZeta_lineModule ok.pf ha hi, (S.isNormalPoint_exactJet ok.pf hi).eqv g _ (unif_form_of_unimodular ha)]

theorem fine_modelZeta_span (hU : IsOpen U) (hI : U ⊆ WindowInterval p) (ok : Ok p (gam U) lam) {o : ℕ} (ι : ℕ ↪ ℕ) {a : AA p o}
    (ha : a 0 = 1) (N' : Lvl W.M) (hu : N'.up = S.zM (gam U) lam ι (sp (eA 0 : AA p o)))
    (hd : N'.dn = S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p o) 0)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, N'.IsFinePeriodic p D c (S.zM (gam U) lam ι (sp a)) := by
  obtain ⟨Ω, X, φ, hφ, e⟩ := S.exists_inverseDoubleCosetSystem hU hI ok o ι
  have hN : N' = (X.nl 0).map hφ := Lvl.ext
    (by rw [hu, ← e _ (.inl (Submodule.fg_span_singleton _)), ← X.nl_up_eq_zeta_span_eA]; rfl)
    (by rw [hd, ← e _ (.inr (cof_hyp _ _)), ← X.nameLevel_down]; rfl)
  obtain ⟨c, hc⟩ := X.moduleWeightFixedProperty_single_line ha
  refine ⟨c, hc.mono fun D hD => ?_⟩
  rw [hN, ← e _ (.inl (Submodule.fg_span_singleton _))]
  exact (Lvl.IsFinePeriodic.map_iff hφ).2 (hD ())

end LeafFine

open LeafFine in
theorem leafFine : LeafFine := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N' _ hred _ hN'u hN'd
  have hle : o + 1 ≤ m + 1 := ho
  set I := ({nam p o ι 1, nam p m ι 1} : Finset _)
  have unifZ' : JetTheory.Unif fun ω => JetTheory.red p (o + 1) (fm ι (eA 1 : AA p m) ω) := by
    have := (unif_form_basis (ι := ι) (l := 1) (m := m)).comp
      (JetTheory.balanced_hom (ZMod.castHom (pow_dvd_pow p hle) (ZMod (p ^ (o + 1)))).toAddMonoidHom
        (ZMod.castHom_surjective (pow_dvd_pow p hle)))
    simp only [JetTheory.red_eq_cast hle]
    exact this
  obtain ⟨g, hg, hgv⟩ := JetTheory.conj (Z := fm ι (eA 1 : AA p o))
    (Z' := fun ω => JetTheory.red p (o + 1) (fm ι (eA 1 : AA p m) ω)) (I := I)
    (dependsOn_fm_eA_of_nam_mem (by simp [I]))
    (fun _ _ h => congrArg (JetTheory.red p (o + 1)) (dependsOn_fm_eA_of_nam_mem (by simp [I]) h))
    (JetTheory.FiniteVariables.sameLaw_of_unif unif_form_basis unifZ')
  have hd : Disjoint {nam p o ι 0} I := Finset.disjoint_singleton_left.2 (by
    simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => zero_ne_one (ι.injective (congrArg Prod.snd e)),
      fun e => zero_ne_one (ι.injective (congrArg Prod.snd e))⟩)
  have fix0 : JetTheory.variableMap₂ g (fm ι (eA 0 : AA p o)) = fm ι (eA 0) :=
    Line.FarName.rename_eq_self_of_dependsOn hg hd (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))
  set a : AA p o := eA 0 + (p : ZMod (p ^ (o + 1))) ^ c • eA 1
  have ha : a 0 = 1 := by simp [a]
  have hy : S.G (gam U) (o + 1) (o + 1) (fun ω => JetTheory.red p (o + 1) (Za ω + (p : ZMod (p ^ (m + 1))) ^ c *
      fm ι (eA 1 : AA p m) ω)) = g • S.zM (gam U) lam ι (sp a) := by
    rw [show sp a = ln a (o + 1) from (line_top a).symm, smul_modelZeta_line_of_unimodular S ok ι g (isUnimodularVector_of_coord_eq_one ha) le_rfl]
    congr 1
    funext ω
    have e0 := congrFun fix0 ω
    have e1 := congrFun hgv ω
    have ez := congrFun hred ω
    simp only [JetTheory.variableMap₂, Function.comp_apply] at e0 e1 ez ⊢
    simp only [a, fm, JetTheory.form_add, JetTheory.form_smul] at e0 e1 ⊢
    have hp : JetTheory.red p (o + 1) ((p : ZMod (p ^ (m + 1))) ^ c) = (p : ZMod (p ^ (o + 1))) ^ c := by
      rw [JetTheory.red_eq_cast hle, map_pow, map_natCast]
    rw [JetTheory.red_add hle, JetTheory.red_mul hle, ez, e0, e1, hp]
  have up := (Line.zetaOnName p W Dg S U lam o hU hI ok ι 0 (o + 1) le_rfl).2 g I hg hd
  have dn := (hypZeta p W Dg S U lam o ι 0 hU hI ok).2 g I hg hd
  have hfix : N'.map (W.act_length g) = N' := Lvl.ext (by show g • N'.up = N'.up; rw [hN'u]; exact up)
    (by show g • N'.dn = N'.dn; rw [hN'd]; exact dn)
  obtain ⟨c', hc'⟩ := fine_modelZeta_span S hU hI ok ι ha N' hN'u hN'd
  refine ⟨c', hc'.mono fun D hD => ?_⟩
  have key := (Lvl.IsFinePeriodic.map_iff (W.act_length g)).2 hD
  rw [hfix] at key
  rw [hy]
  exact key

end AbcNumberFields.DegreeFree.Continued
