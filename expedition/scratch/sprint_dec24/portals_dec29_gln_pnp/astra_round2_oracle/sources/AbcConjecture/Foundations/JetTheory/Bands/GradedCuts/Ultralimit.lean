module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedCuts.FiniteCells
public import AbcConjecture.Foundations.JetTheory.Bands.Ultraproducts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedCuts
open HCone Hadamard
variable {K : Type} [Field K] {G : Type} [Group G]

section Mesh
variable {M : FiniteLengthSystem.{0} K} {b b' : M.F} {c : ℕ → HarderNarasimhan.Cells M} (hc : ∀ n, IsCells b b' (n + 1) (c n))
include hc

theorem tendsto_cells : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.mass)).add (Fil.tendsto_dist_clip b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le n.succ_ne_zero) lim

theorem tendsto_inner_initial_degen (h : Fil.Opp b b') (x : M.F) :
    Tendsto (fun n => ip ((c n).degen.fil x) b) atTop (𝓝 (ip x b)) ∧
      Tendsto (fun n => ip ((c n).degen.fil x) b') atTop (𝓝 (-ip x b)) := by
  have lim := (tendsto_cells hc).const_mul (2 * nrm x)
  rw [mul_zero] at lim
  have est : ∀ n, |ip ((c n).degen.fil x) b - ip x b| ≤ 2 * nrm x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |ip ((c n).degen.fil x) b' - -ip x b| ≤ 2 * nrm x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (abs_coneInner_sub_le ((c n).degen.fil x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (abs_coneInner_sub_le ((c n).degen.fil x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (abs_coneInner_sub_le x (δ • (c n).z) b)
    have h₄ := (((c n).opp.smul δ).keeps_iff _).1 ((c n).opp.smul_keeps (keeps_in (c n) x) δ)
    have h₅ : ip ((c n).degen.fil x) (δ • (c n).z) = ip x (δ • (c n).z) := by
      rw [coneInner_smul_right, coneInner_smul_right, (c n).inner_degeneration]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).degen.nrm_fil] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (est n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (est n).2) lim)⟩

theorem dist_gr_le (h : Fil.Opp b b') {N : FiniteLengthSystem.{0} K} {g : FiniteLengthSystem.Degen M N} {V' : N.F} (hg : FiniteLengthSystem.IsGrAlong g b V')
    (n : ℕ) (x y : M.F) : dist (g.fil x) (g.fil y) ≤ dist ((c n).degen.fil x) ((c n).degen.fil y) := by
  obtain rfl := grAlong_eq hg h
  have factor := fun w => (hc n).degen_in n.succ_ne_zero g hg.opp (hg.ip_eq w).le (hg.keeps w)
  rw [← factor x, ← factor y]
  simpa using g.fil_lip.dist_le_mul _ _
end Mesh

theorem isGrAlong_of_le {M N P : FiniteLengthSystem.{0} K} {g : FiniteLengthSystem.Degen M N} {D : FiniteLengthSystem.Degen M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : FiniteLengthSystem.IsGrAlong g V V') (opp : Fil.Opp (D.fil V) W) (keeps : ∀ x, Fil.Keeps (D.fil V) W (D.fil x))
    (ip_eq : ∀ x, ip (D.fil x) (D.fil V) = ip x V)
    (le : ∀ x y, dist (g.fil x) (g.fil y) ≤ dist (D.fil x) (D.fil y)) : FiniteLengthSystem.IsGrAlong D V W := by
  refine ⟨opp, keeps, ip_eq, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.fil (r • V ⊞₂ w) = D.fil w ⊞₂ r • D.fil V := fun r w => by
    rw [box_comm, D.fil_box, D.fil_smul]
    rw [D.fil_smul, coneInner_smul_right, coneInner_smul_right, ip_eq]
  have ge : dist (D.fil x) (D.fil y) ≤ dist (g.fil x) (g.fil y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (opp.smul r).dist_box (opp.smul_keeps (keeps x) r) (opp.smul_keeps (keeps y) r), ← box, ← box]
    simpa using D.fil_lip.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem exists_inAlong (S : Stage K G) (b b' : S.src.M.F) (h : Fil.Opp (S.d.fil b) (S.d.fil b'))
    (hb : ∀ g, S.src.a.fil g b = b) (hb' : ∀ g, S.src.a.fil g b' = b') :
    ∃ (T : Stage K G) (E : Ext S T) (c : EDegen S.src.a T.src.a), FiniteLengthSystem.IsGrAlong c.toDegen b (E.i.fil b') ∧
      (∀ x, Fil.Keeps b b' x → c.fil x = E.i.fil x) ∧
      ∀ x, ip (S.d.fil x) (S.d.fil b) ≤ ip x b → Fil.Keeps (S.d.fil b) (S.d.fil b') (S.d.fil x) →
        T.d.fil (c.fil x) = E.i'.fil (S.d.fil x) := by
  have ho : Fil.Opp b b' := opp_of_degen S.d.toDegen h
  choose c hc using fun n : ℕ => exists_isCells ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := exists_stageUltrapower (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass = 1 := fun _ => S.src.one
  obtain ⟨D, gr, fil⟩ := E.U.exists_degen one Set.univ univ_mem fun n _ => (c n).degen
  have tight := fun x => (fil x (fun n => (c n).degen.fil x) fun _ _ => rfl).1
  have lim := fun x => (fil x (fun n => (c n).degen.fil x) fun _ _ => rfl).2
  have equi : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.gr ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.gr ι A) := fun g ι _ A => by
    rw [gr ι A _ fun _ _ => rfl, E.act]
    symm
    refine (gr ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).fixed ho S.src.a g (hb g) (hb' g)
    exact (degen_gr_equivariant (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, Fil.Keeps b b' x → D.fil x = E.i.fil x := fun x hx => by
    rw [lim, E.i_fil]
    exact congrArg _ (funext fun n => in_eq (c n) ((hc n).keeps x hx))
  have prod : ∀ x, ip (D.fil x) (E.i.fil b) = ip x b ∧ ip (D.fil x) (E.i.fil b') = -ip x b := fun x => by
    rw [lim, E.i_fil, E.i_fil]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_inner_ultralimit one (tight x) (Tight.const b))
        ((tendsto_inner_initial_degen hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_inner_ultralimit one (tight x) (Tight.const b'))
        ((tendsto_inner_initial_degen hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have opp : Fil.Opp (E.i.fil b) (E.i.fil b') := (opp_mapFiltration_iff _ _).2 ho
  rw [← fix b ho.keeps_left] at prod opp
  obtain ⟨N, g, V', hg⟩ := S.src.M.exists_grAlong b
  refine ⟨T, E.toExt, ⟨D, equi⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine isGrAlong_of_le hg opp (fun x => (opp.keeps_iff _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_dist one (tight x) (tight y)) fun n => dist_gr_le hc ho hg n x y
  · refine (congrArg T.d.fil (lim x)).trans ?_
    rw [E.d_lim (tight x), E.i'_fil]
    exact congrArg _ (funext fun n => (hc n).degen_in n.succ_ne_zero S.d.toDegen h hip hx)

theorem exists_equivariant_grAlong_of_invariant (O : Obj K G) (V : O.M.F) (hV : ∀ g, O.a.fil g V = V) :
    ∃ (O' : Obj K G) (c : EDegen O.a O'.a) (V' : O'.M.F),
      FiniteLengthSystem.IsGrAlong c.toDegen V V' ∧ ∀ g, O'.a.fil g V' = V' := by
  obtain ⟨N, d, V', a', gr, equi, fix, -⟩ := O.M.exists_grAlong_act V ⟨O.a.toAct, O.a.lg⟩ hV
  exact ⟨⟨N, ⟨a'.toAct, a'.lg⟩, d.mass.trans O.one⟩, ⟨d, equi⟩, V', gr, fix⟩

end AbcFoundations.JetTheory.GradedCuts
