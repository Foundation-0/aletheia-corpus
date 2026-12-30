import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafToriStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.HyperplaneModule

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

open JetTheory LevelFrame SubspacePoints in
theorem leafSumKeeps : LeafSumKeeps := by
  intro p _ _ W _ Dg S U lam m hU hI ok o ho ι c Za N N' _ hred hunif hNu hNd hN'u hN'd
  have hγ := ok.pf
  have hγ' : IsWindowProfile p (lam • oneI p - gam U) := (profile_oneI.smul lam).sub hγ.1.1
  have hj : o + 1 ≤ m + 1 := ho
  set V := fm ι (eA 0 : AA p o)
  set E := fm ι (eA 1 : AA p m)
  set I₀ := nmS (p ^ (o + 1)) ι {0}
  set I₁ := nmS (p ^ (m + 1)) ι {1}
  have hd : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro a h₁ h₂
    simp only [I₀, I₁, Finset.image_singleton, Finset.mem_singleton] at h₁ h₂
    rw [h₁, nm, nm] at h₂
    exact absurd (ι.injective (Prod.ext_iff.1 h₂).2) (by decide)
  have dV : DependsOn V (I₀ : Set Name) := form_dependsOn_nameSet ι Finsupp.support_single_subset
  have dE : DependsOn E (I₁ : Set Name) := form_dependsOn_nameSet ι Finsupp.support_single_subset
  have hV : Unif V := unif_form_basisVector 0
  have hE : Unif E := unif_form_basisVector 1
  have indVE : Indep V E := indep_of_disjoint dV dE hd
  have upV : N'.up = S.G (gam U) (o + 1) (o + 1) V := by
    rw [hN'u, S.moduleZeta_eq_frameZeta_of_fg (Submodule.fg_span_singleton _), ← line_top,
      S.frameZeta_lineModule hγ (show IsUnimodularVector (eA 0 : AA p o) from isUnimodularVector_frameVector 1 0) le_rfl]
  have upE : N.up = S.G (gam U) (m + 1) (m + 1) E := by
    rw [hNu, S.moduleZeta_eq_frameZeta_of_fg (Submodule.fg_span_singleton _), ← line_top,
      S.frameZeta_lineModule hγ (show IsUnimodularVector (eA 1 : AA p m) from isUnimodularVector_frameVector 1 1) le_rfl]
  have dnV : N'.dn = S.co (gam U) lam (o + 1) V ⊞₂ lam • negCoordinateFiltration W I₀ :=
    hN'd.trans (hypZeta p W Dg S U lam o ι 0 hU hI ok).1
  have dnE : N.dn = S.co (gam U) lam (m + 1) E ⊞₂ lam • negCoordinateFiltration W I₁ :=
    hNd.trans (hypZeta p W Dg S U lam m ι 1 hU hI ok).1
  have cV := co_mem S hγ hV lam
  have cE := co_mem S hγ hE lam
  have gV := G_mem S hγ hV
  have gE := G_mem S hγ hE
  have dn : N'.dn ⊞₂ N.dn =
      (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) ⊞₂ lam • negCoordinateFiltration W (I₀ ∪ I₁) := by
    rw [dnV, dnE, CutMap.box_sub_level hd (cV.2.livesOn dV) (cE.2.livesOn dE)]
  have top : (S.G (gam U) (o + 1) (o + 1) V ⊞₂ S.G (gam U) (m + 1) (m + 1) E) ⊞₂
      (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) = lam • FZ W (CoordinateRestriction₂ (I₀ ∪ I₁)) := by
    have duoV := duo_jet_complement S hγ ok.le hV
    rw [(N_prod_var indVE gV.1 cV.1 duoV.box gV.2 cV.2 gE.2 cE.2).2.2, S.box_co hγ ok.le hV,
      S.box_co hγ ok.le hE, ← smul_box, variableFiltration_form_basis, variableFiltration_form_basis, ← top_union hd]
  have hZE : Unif (pair Za E) := by
    have e : pairVars Za E 0 false = Za := funext fun ω => by simp [pairVars]
    have := SubspacePoints.unif_two hunif (a := false) (b := true) (by decide)
    rwa [e] at this
  set κ : ZMod (p ^ (m + 1)) := (p : ZMod (p ^ (m + 1))) ^ c
  set Y : NameSampleSpace → ZMod (p ^ (m + 1)) := fun ω => Za ω + κ * E ω
  set Yo : NameSampleSpace → ZMod (p ^ (o + 1)) := fun ω => red p (o + 1) (Y ω)
  have hYE : Unif (pair Y E) := WindowJets.unif_shear_one hZE κ
  have hY : Unif Y := (unif_pair_iff.1 hYE).1
  have hYo : Unif Yo := WindowStep.unif_red hj hY
  have split : ∀ ω, Yo ω = V ω + red p (o + 1) κ * red p (o + 1) (E ω) := fun ω => by
    simp only [Yo, Y]
    rw [red_add hj, red_mul hj, ← congrFun hred ω]
  have indYE : Indep Yo E :=
    (unif_pair_iff.1 hYE).2.2.mono (fun ω ω' e => congrArg (red p (o + 1)) e) fun _ _ e => e
  have yEq : S.G (gam U) (o + 1) (o + 1) Yo = S.G (gam U) (m + 1) (o + 1) Y := by
    rw [S.G_self]
    rfl
  have low : ∀ γ, S.G γ (m + 1) (o + 1) Za = S.G γ (o + 1) (o + 1) V := fun γ => by
    rw [← S.G_up le_rfl hj]
    exact congrArg _ hred
  have shear : ∀ γ, IsWindowProfile p γ → S.G γ (o + 1) (o + 1) V ⊞₂ S.G γ (m + 1) (m + 1) E =
      S.G γ (m + 1) (o + 1) Y ⊞₂ S.G γ (m + 1) (m + 1) E := fun γ hγ₀ => by
    have sh := S.sh_pow hγ₀ hj le_rfl (by omega : o + 1 ≤ m + 1 + c) 1 Za E hZE
    simp only [mul_one] at sh
    rw [← low γ]
    exact sh.symm
  have coEq : ∀ n (Z : NameSampleSpace → ZMod (p ^ n)),
      S.co (gam U) lam n Z = S.G (lam • oneI p - gam U) n n Z ⊞₂ lam • rest Dg n Z := fun n Z => by
    rw [S.G_self]
    rfl
  have rV : InInvariantPolarCone (lam • rest Dg (o + 1) V) ∧ Fix V (lam • rest Dg (o + 1) V) :=
    ⟨((Sys.isNormalPoint_rest (D := Dg) _).inN _ hV).smul lam, (cone_fix _).1.smul lam _ ((Sys.isNormalPoint_rest (D := Dg) _).eqv.fix hV)⟩
  have rE : InInvariantPolarCone (lam • rest Dg (m + 1) E) ∧ Fix E (lam • rest Dg (m + 1) E) :=
    ⟨((Sys.isNormalPoint_rest (D := Dg) _).inN _ hE).smul lam, (cone_fix _).1.smul lam _ ((Sys.isNormalPoint_rest (D := Dg) _).eqv.fix hE)⟩
  have g'V := G_mem S hγ' hV
  have g'E := G_mem S hγ' hE
  have regroup : S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E =
      (S.G (lam • oneI p - gam U) (o + 1) (o + 1) V ⊞₂ S.G (lam • oneI p - gam U) (m + 1) (m + 1) E) ⊞₂
        (lam • rest Dg (o + 1) V ⊞₂ lam • rest Dg (m + 1) E) := by
    rw [coEq, coEq, (N_prod_var indVE g'V.1 rV.1 (coEq _ V ▸ cV.1) g'V.2 rV.2 g'E.2 rE.2).2.2]
  have sub₀ : (I₀ : Set Name) ⊆ (I₀ ∪ I₁ : Finset Name) := Finset.coe_subset.2 Finset.subset_union_left
  have sub₁ : (I₁ : Set Name) ⊆ (I₀ ∪ I₁ : Finset Name) := Finset.coe_subset.2 Finset.subset_union_right
  have hx : LivesOn (I₀ ∪ I₁) (S.G (gam U) (o + 1) (o + 1) V ⊞₂ S.G (gam U) (m + 1) (m + 1) E) :=
    (cone_livesOn _).1.box _ (gV.2.livesOn (dV.mono sub₀)) _ (gE.2.livesOn (dE.mono sub₁))
  have hxc : InInvariantPolarCone (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) ∧
      LivesOn (I₀ ∪ I₁) (S.co (gam U) lam (o + 1) V ⊞₂ S.co (gam U) lam (m + 1) E) :=
    ⟨Add.normal_box_of_unif_pair (S.isNormalPoint_co hγ lam (o + 1)) (S.isNormalPoint_co hγ lam (m + 1)) (unif_pair_iff.2 ⟨hV, hE, indVE⟩),
      (cone_livesOn _).1.box _ (cV.2.livesOn (dV.mono sub₀)) _ (cE.2.livesOn (dE.mono sub₁))⟩
  obtain ⟨-, -, -, keeps⟩ := cmp_smul (B := Blk.names (I₀ ∪ I₁)) ⟨hxc.1, block_names_on_iff_livesOn₂.2 hxc.2⟩ (block_names_on_iff_livesOn₂.2 hx)
    (by rw [block_names_top_eq_FZ]; exact top)
  rw [upV, upE, dn, ← block_names_neg_eq_negT₂]
  have fixY := (G_mem S hγ hYo).2
  refine keeps _ (block_names_on_iff_livesOn₂.2 (fixY.livesOn fun ω ω' h => ?_)) ?_
  · rw [split, split, dV fun n hn => h n (sub₀ hn), dE fun n hn => h n (sub₁ hn)]
  have mass : HCone.ip (S.G (gam U) (o + 1) (o + 1) Yo) (FZ W (CoordinateRestriction₂ (I₀ ∪ I₁))) =
      ((o + 1 : ℕ) : ℝ) * profileLogIntegral p (gam U) := by
    have eV : FZ W V = FZ W (CoordinateRestriction₂ I₀) := variableFiltration_form_basis 0
    have eE : FZ W E = FZ W (CoordinateRestriction₂ I₁) := variableFiltration_form_basis 1
    have e : FZ W (CoordinateRestriction₂ (I₀ ∪ I₁)) = FZ W (pair Yo E) := by
      rw [top_union hd, ← eV, ← eE, ← (varFiltration_pair indVE).1]
      refine varFiltration_congr (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        have h₁ := split ω
        have h₂ := split ω'
        rw [show Yo ω = Yo ω' from e₁, show E ω = E ω' from e₂] at h₁
        exact add_right_cancel (h₁.symm.trans h₂)
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        refine Prod.ext ?_ e₂
        show Yo ω = Yo ω'
        rw [split, split, show V ω = V ω' from e₁, show E ω = E ω' from e₂]
    rw [e, (inner_FZ_pair_of_indep indYE fixY).1, coneInner_comm, S.G_mass hγ le_rfl hYo]
  rw [block_names_top_eq_FZ, mass, yEq, shear _ hγ, regroup, shear _ hγ']
  have pos : ∀ u, InPlus u → 0 ≤ HCone.ip (S.G (gam U) (m + 1) (o + 1) Y) u := fun u hu =>
    inner_nonneg_of_le_self (S.isNormalPoint_exactJet hγ hj) (S.G_le hγ hγ le_rfl le_rfl hj) hY hu
  have n₁ := pos _ ⟨I₁, gE.2.mono (funOf_coordinateRestriction₄ dE)⟩
  have n₂ := pos _ ⟨I₁, g'E.2.mono (funOf_coordinateRestriction₄ dE)⟩
  have n₃ := pos _ ⟨I₀ ∪ I₁, (cone_fix _).1.box _ (rV.2.mono (funOf_coordinateRestriction₄ (dV.mono sub₀))) _
    (rE.2.mono (funOf_coordinateRestriction₄ (dE.mono sub₁)))⟩
  have b₁ := coneInner_box_superadditive (S.G (gam U) (m + 1) (o + 1) Y) (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (gam U) (m + 1) (m + 1) E)
  have b₂ := coneInner_box_superadditive (S.G (gam U) (m + 1) (o + 1) Y)
    (S.G (lam • oneI p - gam U) (m + 1) (o + 1) Y ⊞₂ S.G (lam • oneI p - gam U) (m + 1) (m + 1) E)
    (lam • rest Dg (o + 1) V ⊞₂ lam • rest Dg (m + 1) E)
  have b₃ := coneInner_box_superadditive (S.G (gam U) (m + 1) (o + 1) Y) (S.G (lam • oneI p - gam U) (m + 1) (o + 1) Y)
    (S.G (lam • oneI p - gam U) (m + 1) (m + 1) E)
  have g₁ := S.gram (gam U) (gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ hj hj hY
  have g₂ := S.gram (gam U) (lam • oneI p - gam U) (m + 1) (o + 1) (o + 1) Y hγ hγ' hj hj hY
  rw [min_self] at g₁ g₂
  have key : (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * profileLogIntegral p (gam U)) =
      ((o + 1 : ℕ) : ℝ) * profileInnerProduct p (gam U) (gam U) + ((o + 1 : ℕ) : ℝ) * profileInnerProduct p (gam U) (lam • oneI p - gam U) := by
    rw [← mul_add, pip_add_pip_smul_oneI_sub hγ ok.le]
    ring
  change (lam : ℝ) * (((o + 1 : ℕ) : ℝ) * profileLogIntegral p (gam U)) ≤ _
  linarith

end AbcNumberFields.DegreeFree.Continued
