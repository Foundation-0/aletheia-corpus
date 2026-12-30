module

public import AbcConjecture.Foundations.Places.Folner.Defs
import AbcConjecture.Foundations.Preliminaries.Probability.Quadrant

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace Fil
variable {L : Type*} [RkLat L]

theorem isProbabilityMeasure_jointLaw (hm : mass L = 1) (x y : Fil L) : IsProbabilityMeasure (law2 x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [jointLaw_univ, hm])

theorem jointLaw_smul_smul {t : ℝ≥0} (ht : t ≠ 0) (x y : Fil L) :
    law2 (t • x) (t • y) = (law2 x y).map fun z => (t : ℝ) • z :=
  jointLaw_unique _ _ fun a b => by
    have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), smul_step ht, smul_step ht,
      ← jointLaw_Ici_prod_Ici]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]

theorem jointLaw_zero_zero (hm : mass L = 1) : law2 (0 : Fil L) 0 = Measure.dirac 0 :=
  jointLaw_unique _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), zero_step, zero_step]
    by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;>
      simp [indicator, ha, hb, RkLat.val_bot, Prod.le_def, ← hm, mass]
end Fil

namespace PModel
variable (P : PModel) {I : Finset Name} {x x' : LeveledPartitionParty Name}

instance (x x' : LeveledPartitionParty Name) : IsProbabilityMeasure (Fil.law2 (P.F x) (P.F x')) :=
  Fil.isProbabilityMeasure_jointLaw (L := P.M.Sub Unit) P.rep.mass _ _

theorem jointLaw_move (hx : x.Plus) (hx' : x'.Plus) (g : GG Name) :
    Fil.law2 (P.F (x.move g.1)) (P.F (x'.move g.1)) = Fil.law2 (P.F x) (P.F x') := by
  obtain ⟨act, lg, step⟩ := P.rep.exists_act isLeveledPartitionPartyClass_plus P.model P.gen
  refine Fil.jointLaw_unique _ _ fun a b => ?_
  rw [Fil.jointLaw_Ici_prod_Ici, ← step g x a hx, ← step g x' b hx']
  exact (lg g Unit _).symm.trans (congrArg FiniteLengthSystem.lg ((act.hom g).app_inf _ _))

theorem jointLaw_copy (hx : x.IsOn I) (hx' : x'.IsOn I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    Fil.law2 (P.F ((x.copy c).scale w)) (P.F ((x'.copy c).scale w)) =
      (Fil.law2 (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne : w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy c I
  rw [P.rep.F_scale isLeveledPartitionPartyClass_plus P.model ⟨_, hx.copy c⟩ ne, P.rep.F_scale isLeveledPartitionPartyClass_plus P.model ⟨_, hx'.copy c⟩ ne,
    Fil.jointLaw_smul_smul ne, hg x hx, hg x' hx', P.jointLaw_move ⟨I, hx⟩ ⟨I, hx'⟩]

theorem jointLaw_add {I' : Finset Name} {y y' : LeveledPartitionParty Name} (hx : x.IsOn I) (hx' : x'.IsOn I) (hy : y.IsOn I')
    (hy' : y'.IsOn I') (hd : Disjoint I I') : Fil.law2 (P.F (x.add y)) (P.F (x'.add y')) =
      ((Fil.law2 (P.F x) (P.F x')).prod (Fil.law2 (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have step : ∀ {A : Finset Name} {z : LeveledPartitionParty Name}, z.IsOn A → ∀ a,
      PP.Word (stepsOn LeveledPartitionParty.Plus P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FiniteLengthSystem.Indep.jointLaw_box (P.prod.indep hd) (PP.closed_word _) (PP.closed_word _) P.rep.mass (step hx) (step hy)
    (step hx') (step hy')

theorem jointLaw_sum₂ (hx : x.IsOn I) (hx' : x'.IsOn I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    Fil.law2 (P.F (LeveledPartitionParty.sum s fun k => (x.copy (c k)).scale (w k)))
        (P.F (LeveledPartitionParty.sum s fun k => (x'.copy (c k)).scale (w k))) =
      (Measure.pi fun _ : J => Fil.law2 (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disj : ∀ {k k'}, k ≠ k' → Disjoint (I.image (Name.emb (c k))) (I.image (Name.emb (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (Name.emb_inj e).1).symm
  have on : ∀ {z : LeveledPartitionParty Name}, z.IsOn I → ∀ s : Finset J, (LeveledPartitionParty.sum s fun k => (z.copy (c k)).scale (w k)).IsOn
      (s.biUnion fun k => I.image (Name.emb (c k))) := fun hz s =>
    LeveledPartitionParty.isOn_sum s _ _ (fun k _ => (hz.copy _).scale (hw k)) fun _ _ _ _ ne => disj ne
  induction s using Finset.induction_on with
  | empty =>
    rw [LeveledPartitionParty.sum_empty, LeveledPartitionParty.sum_empty, P.rep.zero,
      Fil.jointLaw_zero_zero (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [LeveledPartitionParty.sum_insert, LeveledPartitionParty.sum_insert, map_sum_insert_pi _ w hk, ← ih, ← P.jointLaw_copy hx hx' (c k) (hw k)]
    exact P.jointLaw_add ((hx.copy _).scale (hw k)) ((hx'.copy _).scale (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disj fun e => hk (e ▸ hk'))
end PModel

theorem CopyWord.ap_eq_sum_univ (W : CopyWord) (x : LeveledPartitionParty Name) :
    W.ap x = LeveledPartitionParty.sum Finset.univ fun c : W.s => (x.copy c).scale (W.w c) := by
  funext t
  simp only [CopyWord.ap, LeveledPartitionParty.sum, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.copy c).scale (W.w c) t,
    Finset.inf_attach W.s fun c => (x.copy c).scale (W.w c) t]

end AbcFoundations
