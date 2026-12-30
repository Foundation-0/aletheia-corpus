module

public import AbcConjecture.Foundations.JetTheory.Bands.GroupActions
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedCuts
open HCone Hadamard

section Lattice
variable {L : Type*} [RkLat L]

def StepsOf (z b : Fil L) : Prop := ∀ a, z.step a = ⊤ ∨ z.step a = ⊥ ∨ ∃ t, z.step a = b.step t

theorem stepsOf_clip_self (A : ℝ≥0) (x : Fil L) : StepsOf (x.clip A) x := fun a => by
  rw [Fil.step_clip_eq_ite]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨a, rfl⟩), .inr (.inl rfl)]

theorem StepsOf.keeps {z b n n' : Fil L} (h : StepsOf z b) (hn : Fil.Opp n n') (hb : Fil.Keeps n n' b) :
    Fil.Keeps n n' z := fun a => by
  rcases h a with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [hn.keepsSub_lattice.2.1, hn.keepsSub_lattice.1, hb t]

theorem keepsSub_of_comparable {z z' : Fil L} (h : Fil.Opp z z') {A : L}
    (hA : ∀ a, A ≤ z.step a ∨ z.step a ≤ A) : Fil.KeepsSub z z' A := by
  refine (h.keepsSub_iff A).2 fun a ha => ?_
  rcases hA a with le | le
  · rw [inf_eq_left.2 le, sup_eq_left.2 inf_le_left]
  · rw [inf_eq_right.2 le, inf_comm A, ← sup_inf_assoc_of_le _ le, (h.isCompl ha).sup_eq_top, top_inf_eq]

theorem box_step_between {x : Fil L} {B : ℝ} (hx : Fil.Within x B) (y : Fil L) (s : ℝ) :
    y.step (s + B) ≤ (x ⊞₂ y).step s ∧ (x ⊞₂ y).step s ≤ y.step (s - B) := by
  constructor
  · have := Fil.inf_le_box_step x y (-B) (s + B)
    rwa [hx.low _ le_rfl, top_inf_eq, show -B + (s + B) = s by ring] at this
  · refine Fil.box_step_le (z := y.addConst B) (fun a b => ?_) s
    rcases le_or_gt a B with le | lt
    · exact inf_le_right.trans (y.anti (by linarith))
    · rw [hx.high a lt, bot_inf_eq]
      exact bot_le

theorem opp_unique {z z' w : Fil L} (h : Fil.Opp z z') (hw : Fil.Opp z w) (hk : Fil.Keeps z z' w) : w = z' :=
  h.cancel hk h.keeps_right ((box_comm _ _).trans (hw.trans ((box_comm _ _).trans h).symm))

theorem dist_opp {b b' z z' : Fil L} (hb : Fil.Opp b b') (hz : Fil.Opp z z') (h : Fil.Keeps b b' z')
    (h' : Fil.Keeps z z' b) : dist z' b' = dist z b := by
  have h₁ := (hb.keeps_iff _).1 h
  have h₂ := (hz.keeps_iff _).1 h'
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [dist_sq_eq, dist_sq_eq, (opp_nrm hb).1, (opp_nrm hz).1, coneInner_comm z b]
  rw [coneInner_comm b z'] at h₂
  linarith

theorem clip_smul_eq_smul_clip {k : ℝ≥0} (hk : k ≠ 0) (A : ℝ≥0) (x : Fil L) : (k • x).clip (k * A) = k • x.clip A := by
  have pos : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
  ext a
  rw [Fil.smul_step hk, Fil.step_clip_eq_ite, Fil.step_clip_eq_ite, Fil.smul_step hk]
  exact if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul, mul_neg]) rfl
    (if_congr (by rw [div_le_iff₀' pos, NNReal.coe_mul]) rfl rfl)
end Lattice

variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

theorem StepsOf.inner_degen_eq_of_inner_le (d : FiniteLengthSystem.Degen M N) {x b z : M.F} (h : StepsOf z b)
    (hx : ip (d.fil x) (d.fil b) ≤ ip x b) : ip (d.fil x) (d.fil z) = ip x z := by
  have law : Fil.law2 (d.fil x) (d.fil b) = Fil.law2 x b := Fil.law2_mapVal_of_inner _ _ _ hx
  have law' : Fil.law2 (d.fil x) (d.fil z) = Fil.law2 x z := Fil.jointLaw_unique _ _ fun s t => by
    rw [Fil.jointLaw_Ici_prod_Ici, d.fil_step, d.fil_step]
    rcases h t with e | e | ⟨r, e⟩ <;> rw [e]
    · rw [d.gr_top, inf_top_eq, inf_top_eq]
      exact (d.lengthGr Unit _).symm
    · rw [d.gr_bot, inf_bot_eq, inf_bot_eq, RkLat.val_bot, RkLat.val_bot]
    · rw [← Fil.jointLaw_Ici_prod_Ici, ← law, Fil.jointLaw_Ici_prod_Ici, d.fil_step, d.fil_step]
  rw [Fil.ip_eq_integral_law2, Fil.ip_eq_integral_law2, law']

theorem StepsOf.degen (d : FiniteLengthSystem.Degen M N) {b z : M.F} (h : StepsOf z b) : StepsOf (d.fil z) (d.fil b) := fun a => by
  rw [d.fil_step]
  rcases h a with e | e | ⟨r, e⟩ <;> rw [e]
  exacts [.inl (d.gr_top Unit), .inr (.inl d.gr_bot), .inr (.inr ⟨r, rfl⟩)]

theorem opp_degen (d : FiniteLengthSystem.Degen M N) {x x' : M.F} (h : Fil.Opp x x') (e : ip (d.fil x) (d.fil x') ≤ ip x x') :
    Fil.Opp (d.fil x) (d.fil x') :=
  box_eq_zero_of_ip_le (by rw [d.nrm_fil, d.nrm_fil, (opp_nrm h).1]) (by rw [d.nrm_fil, ← (opp_nrm h).2.1]; exact e)

section Along
variable {c : FiniteLengthSystem.Degen M N} {V : M.F} {V' : N.F} (h : FiniteLengthSystem.IsGrAlong c V V')
include h

theorem grAlong_opp {x x' : M.F} (ho : Fil.Opp x x') (hk : Fil.Keeps x x' V) : Fil.Opp (c.fil x) (c.fil x') ∧
    Fil.Keeps (c.fil x) (c.fil x') (c.fil V) ∧ Fil.Keeps (c.fil x) (c.fil x') V' := by
  have zero : x ⊞₂ x' = 0 := ho
  have opp : Fil.Opp (c.fil x) (c.fil x') :=
    c.fil_opp ho (h.rig (by rw [zero, coneInner_zero_right, (ho.keeps_iff _).1 hk]))
  have kept := (degen_keeps c opp hk).1
  refine ⟨opp, kept, (opp.keeps_iff _).2 ?_⟩
  have h₁ := (h.opp.keeps_iff _).1 (h.keeps x)
  have h₂ := (h.opp.keeps_iff _).1 (h.keeps x')
  have h₃ := (opp.keeps_iff _).1 kept
  rw [coneInner_comm V', coneInner_comm V']
  rw [coneInner_comm (c.fil V), coneInner_comm (c.fil V)] at h₃
  linarith

theorem grAlong_eq {W : M.F} (ho : Fil.Opp V W) : c.fil W = V' :=
  opp_unique h.opp (grAlong_opp h ho ho.keeps_left).1 (h.keeps W)
end Along

end AbcFoundations.JetTheory.GradedCuts
