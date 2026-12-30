module
public import AbcConjecture.Foundations.JetTheory.Level
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables
import AbcConjecture.Foundations.JetTheory.GradedStructure.DigitChart
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Basic
import AbcConjecture.Foundations.JetTheory.MeetLift.Basic
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.IndependentCopies

@[expose] public section
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.JetProj
open HCone JetTheory

section Copies
variable {Γ Δ : Type}

private theorem indep_copies {Z : NameSampleSpace → Γ} {Wv : ℕ → NameSampleSpace → Δ} {g : ℕ → Ren} (h : IsIidOver Z Wv g) (N : ℕ) :
    Indep (fun ω (l : Fin (N + 1)) => Wv l ω) Z := by
  induction N with
  | zero => exact (ShiftOrder.indep_fst (h.ind 0)).mono (fun _ _ e => funext fun l => by rwa [Fin.val_eq_zero l]) fun _ _ e => e
  | succ N ih =>
    have last : Indep (Wv (N + 1)) (pair (fun ω (l : Fin (N + 1)) => Wv l ω) Z) :=
      (h.ind (N + 1)).mono (fun _ _ e => e) fun _ _ e => congrArg Prod.swap e
    refine (last.assoc ih).1.mono (fun _ _ e => funext fun l => ?_) fun _ _ e => e
    induction l using Fin.lastCases with
    | last => exact congrArg Prod.fst e
    | cast l => exact congrFun (congrArg Prod.snd e) l

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] [Fintype Δ]

theorem norm_condProj_le {Z : NameSampleSpace → Γ} {e : NameSampleSpace → Δ} (he : Unif e) (ind : Indep e Z) {Ξ x a b : W.M.F} (hΞ : Fix Z Ξ)
    (hx : Fix (pair Z e) x) (hN : InInvariantPolarCone a) (ha : Fix e a) (hb : Fix Z b) (near : Near Ξ x (a ⊞₂ b))
    (opp : ∀ {Θ : Type} (V : NameSampleSpace → Θ), Indep V Z →
      ∃ Ξ', Fil.Opp Ξ Ξ' ∧ Fil.Keeps Ξ Ξ' b ∧ ∀ y, Fix V y → Fil.Keeps Ξ Ξ' y) : nrm (prZ Z x) ≤ nrm b := by
  obtain ⟨Wv, g, rfl, iid⟩ := MinimizerSplitting.exists_iid he ind
  have limx := (mean_var iid hx).2
  have limy := (mean_var iid (MinimizerSplitting.fix_box (ha.mono (ShiftOrder.funOf_snd Z _)) (hb.mono (ShiftOrder.funOf_fst Z _)))).2
  rw [proj_box_eq_of_indep ind (ShiftOrder.funOf_refl Z) hN ha hb, MinimizerSplitting.proj_eq_self_of_fix hb] at limy
  have d3 := MeetLift.ray_bound_lim (Ξ := Ξ) limx limy fun N => by
    obtain ⟨Ξ', hΞ', keepb, keep⟩ := opp _ (indep_copies iid N)
    refine ⟨Ξ, Ξ', hΞ', fun i hi => ⟨?_, ?_⟩, le_rfl⟩
    · rw [g_box, hb _ (iid.keep i)]
      refine (CutLift.isCone_keeps hΞ').box _ (keep _ ?_) _ keepb
      exact (iid.move i ▸ ha.smul (g i)).mono fun _ _ e => congrFun e ⟨i, Nat.lt_succ_of_le hi⟩
    · rw [Near, ← hΞ _ (iid.keep i), MeetLift.g_dRay]
      exact near
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1
    (le_trans (le_add_of_nonneg_right (sq_nonneg _)) d3)
end Copies

section Top
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {j : ℕ} {L : NameSampleSpace → ZMod (p ^ (j + 1))}

theorem indep_top (hL : Unif L) : Indep (dig p j ∘ L) (red p j ∘ L) :=
  (GradedStructure.indep_digits_of_disjoint hL (s := {j}) (t := Finset.range j) (by simp) (Finset.range_subset_range.2 j.le_succ)
    (by simp)).mono (GradedStructure.digit_funOf_digits (by simp))
    (GradedStructure.funOf_digits_of_forall fun _ _ e => (GradedStructure.red_eq_red j.le_succ).2 fun l hl => e l (Finset.mem_range.2 hl))

theorem funOf_low_top (L : NameSampleSpace → ZMod (p ^ (j + 1))) : FunOf L (pair (red p j ∘ L) (dig p j ∘ L)) :=
  fun _ _ e => GradedStructure.eq_of_digit_eq fun i hi => by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with lt | rfl
    · exact (GradedStructure.red_eq_red j.le_succ).1 (congrArg Prod.fst e) i lt
    · exact congrArg Prod.snd e

theorem fix_xi (hL : Unif L) : Fix (red p j ∘ L) (ResidueFiltrationSum W (j + 1) L) :=
  (cone_fix _).1.finsetBoxSum₂ fun i hi => (fix_varFiltration (hL.1.comp _)).mono fun ω ω' e => by
    have le := Finset.mem_range_succ_iff.1 hi
    rw [Function.comp_apply, Function.comp_apply, ← red_red le j.le_succ, ← red_red le j.le_succ (L ω')]
    exact congrArg _ e

variable [W.IsDense] {γ : ℕ → ℝ → ℝ≥0}

theorem digitSum_top (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hL : Unif L) :
    digitSum D (j + 1) γ L = D.band (γ j) (dig p j ∘ L) ⊞₂ digitSum D j γ (red p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (GradedStructure.unif_digits hL)
  rw [digitSum, GradedStructure.boxSum_range_succ flat fun i hi => mem _ ⟨i, hi⟩ (hγ i), box_comm]
  refine congrArg _ (CutLift.finsetBox_congr₂ fun i hi => congrArg _ (funext fun ω => ?_))
  exact (digit_red (Finset.mem_range.1 hi) j.le_succ _).symm

theorem exists_opp (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hL : Unif L) {Θ : Type} (V : NameSampleSpace → Θ)
    (hV : Indep V (red p j ∘ L)) : ∃ Ξ', Fil.Opp (ResidueFiltrationSum W (j + 1) L) Ξ' ∧
      Fil.Keeps (ResidueFiltrationSum W (j + 1) L) Ξ' (digitSum D j γ (red p j ∘ L)) ∧ ∀ y, Fix V y → Fil.Keeps (ResidueFiltrationSum W (j + 1) L) Ξ' y := by
  obtain ⟨e, he, ind⟩ := exists_indep (ZMod p) (hV.2.1.pair hV.1)
  obtain ⟨g, move, keep⟩ := ShiftOrder.exists_conj (GradedStructure.uniform_digit hL j.lt_succ_self) he (indep_top hL) (ShiftOrder.indep_fst ind)
  have hL' := hL.variableMap₃ g
  have low : red p j ∘ variableMap₂ g L = red p j ∘ L := keep
  have top : dig p j ∘ variableMap₂ g L = e := move
  have indL : Indep (variableMap₂ g L) V := (ind.assoc hV.symm).1.mono
    (fun _ _ e => funOf_low_top (variableMap₂ g L) _ _ (by rw [low, top]; exact congrArg Prod.swap e)) fun _ _ e => e
  obtain ⟨B, hB, off⟩ := hL'.exists_blk indL
  obtain ⟨opp, -, -, keeps, keepsOff⟩ := xi_opp (D := D) hL' hB
  have same : ResidueFiltrationSum W (j + 1) (variableMap₂ g L) = ResidueFiltrationSum W (j + 1) L := by
    rw [← eqv_Xi _ g L hL, fix_xi hL g keep]
  rw [same] at opp keeps keepsOff
  refine ⟨_, opp, ?_, fun y hy => keepsOff y (hy.off off)⟩
  have up : digitSum D j γ (red p j ∘ variableMap₂ g L) = _ := digitSum_up j.le_succ hγ hL'
  rw [← low, up]
  refine keeps _ fun i => ?_
  split_ifs
  exacts [hγ i, IsBoundedBorelProfile.const 0]

theorem norm_condProj_le_norm_digitSum (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hL : Unif L) {x : W.M.F} (hx : Fix L x)
    (near : Near (ResidueFiltrationSum W (j + 1) L) x (digitSum D (j + 1) γ L)) :
    nrm (prZ (red p j ∘ L) x) ≤ nrm (digitSum D j γ (red p j ∘ L)) := by
  have top := GradedStructure.uniform_digit hL j.lt_succ_self
  rw [digitSum_top hγ hL] at near
  exact norm_condProj_le top (indep_top hL) (fix_xi hL) (hx.mono (funOf_low_top L)) ((D.isNormalPoint₂ (hγ j)).inN _ top)
    ((D.eqv _ (hγ j)).fix top) ((isNormalPoint_digitSum hγ).eqv.fix (hL.comp (balanced_red j.le_succ))) near
    (exists_opp hγ hL)
end Top

end AbcFoundations.WittJets.JetProj
