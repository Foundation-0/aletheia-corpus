module

public import AbcConjecture.Foundations.Places.PureIndexFunction
public import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations
open HCone Hadamard Fil
namespace Closed

structure PureBar (T : Closed) (𝔏 : Type) [RkLat 𝔏] where
  mass_one : mass 𝔏 = 1
  bar : 𝔏 →o T.toPP.Sub Unit
  pure : ∀ S, T.Pure (bar S)
  rk_bar : ∀ S, T.rk (bar S) = val S

namespace PureBar
variable {T : Closed}

theorem o_mem_L_unit : T.o ∈ T.L Unit := pow_unit T.o ▸ T.o_mem Unit
theorem o_mem_C_unit : T.o ∈ T.C Unit := T.L_le Unit o_mem_L_unit
theorem coe_chain_o : (Chain.o : T.toNormSys.X).pt.1 = T.o := pow_unit T.o
theorem coe_shift (r : ℝ) (A : T.L Unit) : (ShiftLat.shift r A).1 = T.pw (-r) A.1 := by
  rw [T.power_eq_shift, neg_neg]; rfl
theorem rank_unit : ShiftLat.rank (T.L Unit) = 1 := by
  change ((Fintype.card Unit : ℕ) : ℝ) = 1
  simp
theorem chain_ext {F G : T.toNormSys.X} (h : F.pt.1 = G.pt.1) : F = G := Chain.ext (Subtype.ext h)
theorem vol_le_vol {ι : Type} [Fintype ι] {A B : T.Sub ι} (hA : A ∈ T.L ι) (hB : B ∈ T.L ι) (h : A ≤ B) :
    T.toNormSys.vol A ≤ T.toNormSys.vol B :=
  (T.toNormSys.vol_strictMono ι).monotone (a := ⟨A, hA⟩) (b := ⟨B, hB⟩) h
theorem piPow_neg_piPow {ι : Type} [Fintype ι] {A : T.Sub ι} (hA : A ∈ T.C ι) (c : ℝ) : T.pw (-c) (T.pw c A) = A := by
  rw [← uniformizerPow_add _ _ hA, neg_add_cancel, uniformizerPow_zero hA]
theorem chain_ell_eq (F G : T.toNormSys.X) (r : ℝ) :
    Chain.ell F G r = T.toNormSys.vol F.pt.1 - T.toNormSys.vol (F.pt.1 ⊓ T.pw (-r) G.pt.1) := by
  rw [← coe_shift]; rfl
theorem chain_ell_eq_sup (F G : T.toNormSys.X) (r : ℝ) :
    Chain.ell F G r = T.toNormSys.vol (F.pt.1 ⊔ T.pw (-r) G.pt.1) - T.toNormSys.vol (T.pw (-r) G.pt.1) := by
  rw [← coe_shift, Chain.ell, ValLat.rel_eq_sup]; rfl

variable {𝔏 : Type} [RkLat 𝔏] (P : T.PureBar 𝔏) {s s' : ℝ → 𝔏} {n n' : T.Sub Unit}

theorem bar_mem (S : 𝔏) : P.bar S ∈ T.C Unit := (P.pure S).1
theorem bar_le_o (S : 𝔏) : P.bar S ≤ T.o := pow_unit T.o ▸ (P.pure S).2.1
theorem bar_top : P.bar ⊤ = T.o := by
  rw [← pow_unit T.o]
  refine (P.pure ⊤).eq_of_le pure_o.1 (P.pure ⊤).2.1 ?_
  rw [pure_o.2, P.rk_bar, ← mass, P.mass_one]
  simp
theorem bar_bot : P.bar ⊥ = ⊥ :=
  (pure_bot.1.eq_of_le (P.pure ⊥) bot_le (by rw [pure_bot.2, P.rk_bar, RkLat.val_bot])).symm

def IsJoin (s : ℝ → 𝔏) (n : T.Sub Unit) : Prop := IsLUB (range fun β : ℝ => T.pw (-β) (P.bar (s β))) n

theorem exists_join (hs : Stair s) : ∃ n ∈ T.L Unit, P.IsJoin s n ∧ T.toNormSys.vol n = ∫ β, lev s β := by
  have e : (fun β => T.rk (P.bar (s β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) = lev s := by
    funext β
    simp [lev, P.rk_bar, P.mass_one]
  have anti : Antitone fun β => P.bar (s β) := P.bar.monotone.comp_antitone hs.anti
  obtain ⟨n, hn, sup, vol⟩ := exists_chainJoin (fun β => P.pure (s β)) anti (e ▸ hs.integrable_lev)
  obtain ⟨a, ha⟩ := hs.low
  exact ⟨n, hn, isLUB_of_isCSup (fun β => P.pure (s β)) anti ⟨a, by rw [ha, P.bar_top, pow_unit]⟩ sup hn, e ▸ vol⟩

variable {P}
theorem IsJoin.le (h : P.IsJoin s n) (β : ℝ) : T.pw (-β) (P.bar (s β)) ≤ n := h.1 (mem_range_self β)
theorem IsJoin.le_of (h : P.IsJoin s n) {U : T.Sub Unit} (hU : ∀ β, T.pw (-β) (P.bar (s β)) ≤ U) : n ≤ U :=
  h.2 (forall_mem_range.2 hU)
theorem IsJoin.mem_L (h : P.IsJoin s n) (hs : Stair s) : n ∈ T.L Unit :=
  let ⟨_, hm, h', _⟩ := P.exists_join hs
  h'.unique h ▸ hm
theorem IsJoin.mem_C (h : P.IsJoin s n) (hs : Stair s) : n ∈ T.C Unit := T.L_le Unit (h.mem_L hs)
theorem IsJoin.vol (h : P.IsJoin s n) (hs : Stair s) : T.toNormSys.vol n = ∫ β, lev s β :=
  let ⟨_, _, h', hv⟩ := P.exists_join hs
  h'.unique h ▸ hv
theorem IsJoin.mono (h : P.IsJoin s n) (h' : P.IsJoin s' n') (le : ∀ β, s β ≤ s' β) : n ≤ n' :=
  h.le_of fun β => ((uniformizerPow_le_uniformizerPow_iff _ (P.bar_mem _) (P.bar_mem _)).2 (P.bar.monotone (le β))).trans (h'.le β)

private theorem IsJoin.le_piPow_of_isJoin {c : ℝ} (h : P.IsJoin (fun β => s (β - c)) n') (h' : P.IsJoin s n)
    (hn : n ∈ T.C Unit) : n' ≤ T.pw (-c) n :=
  h.le_of fun β => by
    rw [show -β = -c + -(β - c) by ring, uniformizerPow_add _ _ (P.bar_mem _)]
    exact (uniformizerPow_le_uniformizerPow_iff _ (T.power_mem_aux _ _ (P.bar_mem _)) hn).2 (h'.le _)

theorem IsJoin.pw (h : P.IsJoin s n) (hs : Stair s) (c : ℝ) : P.IsJoin (fun β => s (β - c)) (T.pw (-c) n) := by
  obtain ⟨m, hm, h', -⟩ := P.exists_join (hs.sub c)
  have hmC := T.L_le Unit hm
  have back : n ≤ T.pw (- -c) m := IsJoin.le_piPow_of_isJoin (s := fun β => s (β - c)) (by simpa using h) h' hmC
  have := (uniformizerPow_le_uniformizerPow_iff (-c) (h.mem_C hs) (T.power_mem_aux _ _ hmC)).2 back
  rw [neg_neg, piPow_neg_piPow hmC] at this
  rwa [le_antisymm this (h'.le_piPow_of_isJoin h (h.mem_C hs))]

theorem IsJoin.sup (h : P.IsJoin s n) (h' : P.IsJoin s' n') (cmp : ∀ β, s β ≤ s' β ∨ s' β ≤ s β) :
    P.IsJoin (fun β => s β ⊔ s' β) (n ⊔ n') := by
  have e : ∀ β, T.pw (-β) (P.bar (s β ⊔ s' β)) = T.pw (-β) (P.bar (s β)) ⊔ T.pw (-β) (P.bar (s' β)) := fun β => by
    rw [← uniformizerPow_sup _ (P.bar_mem _) (P.bar_mem _)]
    rcases cmp β with le | le
    · rw [sup_eq_right.2 le, sup_eq_right.2 (P.bar.monotone le)]
    · rw [sup_eq_left.2 le, sup_eq_left.2 (P.bar.monotone le)]
  refine ⟨forall_mem_range.2 fun β => (e β).trans_le (sup_le_sup (h.le β) (h'.le β)), fun U hU => ?_⟩
  have hU' := fun β => (e β).ge.trans (hU (mem_range_self β))
  exact sup_le (h.le_of fun β => le_sup_left.trans (hU' β)) (h'.le_of fun β => le_sup_right.trans (hU' β))

theorem IsJoin.exists_point (h : P.IsJoin s n) (hs : Stair s) : ∃ F : T.toNormSys.X, F.pt.1 = n := by
  obtain ⟨R, -, low, high⟩ := hs.exists_range
  refine Closed.exists_point (h.mem_L hs) (φ := R) ⟨?_, h.le_of fun β => ?_⟩
  · simpa only [low _ le_rfl, P.bar_top, neg_neg] using h.le (-R)
  · rcases le_total β R with hβ | hβ
    · exact ((uniformizerPow_le_uniformizerPow_iff _ (P.bar_mem _) o_mem_C_unit).2 (P.bar_le_o _)).trans (uniformizerPow_anti (neg_le_neg hβ) o_mem_C_unit)
    · rw [high β hβ, P.bar_bot, uniformizerPow_bot]
      exact bot_le

theorem isJoin_zero : P.IsJoin (0 : Fil 𝔏).step T.o := by
  refine ⟨forall_mem_range.2 fun β => ?_, fun U hU => ?_⟩
  · rw [zero_step]
    split_ifs with h
    · rw [P.bar_top]
      exact T.powUniformizerLe _ (neg_nonneg.2 h) _ o_mem_C_unit
    · rw [P.bar_bot, uniformizerPow_bot]
      exact bot_le
  · simpa only [zero_step, le_refl, ite_true, P.bar_top, neg_zero, uniformizerPow_zero o_mem_C_unit] using hU (mem_range_self 0)

variable {y y' : Fil 𝔏} {F G : T.toNormSys.X}

theorem IsJoin.ell_le (h : P.IsJoin y.step F.pt.1) (h' : P.IsJoin y'.step G.pt.1) (hy : Stair y.step)
    (hy' : Stair y'.step) (r : ℝ) : Chain.ell F G r ≤ Fil.ell y y' r := by
  obtain ⟨m, hm, hj, vol⟩ := P.exists_join (hy.inf (hy'.sub r))
  have le : m ≤ F.pt.1 ⊓ T.pw (-r) G.pt.1 :=
    le_inf (hj.mono h fun _ => inf_le_left) (hj.mono (h'.pw hy' r) fun _ => inf_le_right)
  rw [chain_ell_eq, Fil.ell, hy.integral_rel (hy'.sub r), ← vol, h.vol hy]
  exact sub_le_sub_left (vol_le_vol hm ((T.L Unit).inf_mem F.pt.2 (uniformizerPow_mem_L _ G.pt.2)) le) _

theorem IsJoin.ell_eq (h : P.IsJoin y.step F.pt.1) (h' : P.IsJoin y'.step G.pt.1) (hy : Stair y.step)
    (hy' : Stair y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) (r : ℝ) :
    Chain.ell F G r = Fil.ell y y' r := by
  rw [chain_ell_eq_sup, Fil.ell, hy.integral_rel_sup (hy'.sub r), (h'.pw hy' r).vol (hy'.sub r),
    (h.sup (h'.pw hy' r) fun _ => cmp _ _).vol (hy.sup (hy'.sub r))]

theorem IsJoin.dist_le (h : P.IsJoin y.step F.pt.1) (h' : P.IsJoin y'.step G.pt.1) (hy : Stair y.step)
    (hy' : Stair y'.step) : dist F G ≤ dist y y' := by
  rw [Chain.dist_def, Fil.dist_def]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (integral_mono
    ((Chain.integrableOn_ell F G).add (Chain.integrableOn_ell G F))
    ((hy.integrableOn_ell hy').add (hy'.integrableOn_ell hy)) fun r => ?_) zero_le_two)
  exact add_le_add (h.ell_le h' hy hy' r) (h'.ell_le h hy' hy r)

theorem IsJoin.dist_eq (h : P.IsJoin y.step F.pt.1) (h' : P.IsJoin y'.step G.pt.1) (hy : Stair y.step)
    (hy' : Stair y'.step) (cmp : ∀ a b, y.step a ≤ y'.step b ∨ y'.step b ≤ y.step a) : dist F G = dist y y' := by
  simp only [Chain.dist_def, Fil.dist_def, h.ell_eq h' hy hy' cmp, h'.ell_eq h hy' hy fun a b => (cmp b a).symm]

theorem IsJoin.dist_o (h : P.IsJoin y.step F.pt.1) (hy : Stair y.step) : dist F Chain.o = nrm y := by
  refine h.dist_eq (coe_chain_o (T := T) ▸ isJoin_zero) hy within_zero.stair fun a b => ?_
  rw [zero_step]
  split_ifs
  exacts [.inl le_top, .inr bot_le]

variable (P) in
theorem exists_lipschitz_nuTilde : ∃ joinMap : Fil 𝔏 → T.toNormSys.X, Continuous joinMap ∧
    ∀ y : Fil 𝔏, (range y.step).Finite → P.IsJoin y.step (joinMap y).pt.1 := by
  have ex : ∀ y : {y : Fil 𝔏 | (range y.step).Finite}, ∃ F : T.toNormSys.X, P.IsJoin y.1.step F.pt.1 := fun y => by
    obtain ⟨n, -, hn, -⟩ := P.exists_join (stair_of_finite y.2)
    obtain ⟨F, rfl⟩ := hn.exists_point (stair_of_finite y.2)
    exact ⟨F, hn⟩
  choose f hf using ex
  have lip : LipschitzWith 1 f := LipschitzWith.mk_one fun y y' =>
    (hf y).dist_le (hf y') (stair_of_finite y.2) (stair_of_finite y'.2)
  refine ⟨dense_setOf_finite.extend f,
    (dense_setOf_finite.uniformContinuous_extend lip.uniformContinuous).continuous, fun y hy => ?_⟩
  rw [dense_setOf_finite.extend_eq lip.continuous ⟨y, hy⟩]
  exact hf ⟨y, hy⟩

end PureBar
end Closed
end AbcFoundations
