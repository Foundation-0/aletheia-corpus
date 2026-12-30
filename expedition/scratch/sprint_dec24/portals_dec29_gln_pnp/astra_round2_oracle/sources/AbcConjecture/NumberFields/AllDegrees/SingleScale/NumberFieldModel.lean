import AbcConjecture.NumberFields.AllDegrees.ArithmeticModel
import AbcConjecture.Foundations.Heights.LiftSum.Rounding

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations HCone Hadamard NumberField AbcFoundations.Heights

structure Host where
  F : Type
  [fld : Field F]
  [nf : NumberField F]
  A₀ : Arith
  d₀ : Degree A₀
  B : ArithOver A₀ F
  dg : DegreeOver d₀ B
attribute [instance] Host.fld Host.nf

namespace Host
variable (A : Host)
abbrev toLeveledPartitionPartyModel : LeveledPartitionPartyModel A.F := A.B.toLeveledPartitionPartyModel
abbrev M : FiniteLengthSystem.{0} A.F := A.B.toLeveledPartitionPartyModel.M
abbrev act := A.B.toLeveledPartitionPartyModel.act
abbrev O : Type := 𝓞 A.F
abbrev FieldPair : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev res (P : A.FieldPair) := A.A₀.res P.1
abbrev red (P : A.FieldPair) : A.M.Sub Unit →o (A.res P).M.Sub Unit := A.B.red P
abbrev reduceFiltration₂ (P : A.FieldPair) (y : A.M.F) : (A.res P).M.F := A.B.reduceFiltration₃ P y
abbrev pl (q : Nat.Primes) : Place (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev Word (S : A.M.Sub Unit) : Prop := A.B.toLeveledPartitionPartyModel.Word S
def Fin' (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.Word (y.step a)
abbrev mvS (g : GG) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T
def deg (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.deg (y.step a)
def Phi (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.deg T + Real.log q * A.B.bAt q T n
def TwistedHeight (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.pl q).b y n

theorem mass : A.M.mass = 1 := A.B.mass
theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem reduction_length (P : A.FieldPair) (S : A.M.Sub Unit) : FiniteLengthSystem.lg (M := (A.res P).M) (A.red P S) = FiniteLengthSystem.lg S := A.B.reduction_length P S
theorem red_top_unit (P : A.FieldPair) : A.red P ⊤ = ⊤ := A.B.red_top_unit P
theorem red_act (P : A.FieldPair) (g : GG) (S : A.M.Sub Unit) : A.red P (A.mvS g S) = ((A.res P).act.hom g).app Unit (A.red P S) :=
  A.B.red_act P g Unit S
theorem deg_top : A.deg ⊤ = 0 := by
  rw [deg, ← A.B.ext_top, A.dg.deg_ext _ Arith.word_top, A.d₀.deg_top]
theorem deg_bot : A.deg ⊥ = 0 := by
  rw [deg, ← Fil.map_bot_of_val (L' := A.M.Sub Unit) A.B.ext A.B.ext_length, A.dg.deg_ext _ Arith.word_bot, A.d₀.deg_bot]
theorem deg_nonpos {S : A.M.Sub Unit} (h : A.Word S) : A.deg S ≤ 0 := A.dg.nonpos S h
theorem deg_renaming_invariant (g : GG) {S : A.M.Sub Unit} (h : A.Word S) : A.deg (A.mvS g S) = A.deg S := A.dg.act g S h
theorem vol_smul (ℓ) (g : GG) (n : A.X ℓ) :
    (A.pl ℓ).vol (g • n) = (A.pl ℓ).vol n ∧ g • (Chain.o : A.X ℓ) = Chain.o :=
  ⟨(A.B.actT ℓ).vol g n.pt.2, (A.B.actT ℓ).mvX_o g⟩
private theorem latticeJoin_renaming_equivariant (ℓ) (g : GG) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.pl ℓ).joinMap (A.toLeveledPartitionPartyModel.mv g y) = (A.B.actT ℓ).mvX g ((A.pl ℓ).joinMap y) := by
  have hy' : (Set.range (A.toLeveledPartitionPartyModel.mv g y).step).Finite :=
    (hy.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.pl ℓ).bar S ∈ (A.pl ℓ).T.C Unit := fun S => ((A.pl ℓ).pure S).1
  refine Chain.ext (Subtype.ext ((A.B.actT ℓ).eq_app_of_isLUB g (fun β => (A.pl ℓ).T.power_mem_aux _ _ (hC _))
    ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap y).pt.2) ((A.pl ℓ).T.L_le _ ((A.pl ℓ).joinMap _).pt.2) ((A.pl ℓ).nuTilde_isLUB y hy) ?_))
  simp only [(A.B.actT ℓ).pw g _ _ (hC _)]
  simpa only [← A.B.bar_unit, A.B.actT_bar, LeveledPartitionPartyModel.mv_step] using (A.pl ℓ).nuTilde_isLUB _ hy'
theorem nu_smul (ℓ) (g : GG) (y z : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).nu (A.toLeveledPartitionPartyModel.mv g y) = g • (A.pl ℓ).nu y ∧
    (A.pl ℓ).b (A.toLeveledPartitionPartyModel.mv g z) (g • n) = (A.pl ℓ).b z n := by
  have key := (A.pl ℓ).equivariant _ ((A.B.actT ℓ).isometry_mvX g) (A.toLeveledPartitionPartyModel.mv g)
    (A.toLeveledPartitionPartyModel.isometry_mv g).continuous (A.toLeveledPartitionPartyModel.mv_smul g)
    (fun y => by rw [Fil.ctr, Fil.ctr, A.toLeveledPartitionPartyModel.mean_mv, A.toLeveledPartitionPartyModel.mv_addConst])
    fun _ hy => A.latticeJoin_renaming_equivariant ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem word_bot : A.Word ⊥ := PP.Word.bot Unit
theorem word_top : A.Word ⊤ := PP.Word.top Unit
theorem word_inf {S S' : A.M.Sub Unit} (h : A.Word S) (h' : A.Word S') : A.Word (S ⊓ S') := PP.Word.inf h h'
theorem word_sup {S S' : A.M.Sub Unit} (h : A.Word S) (h' : A.Word S') : A.Word (S ⊔ S') := PP.Word.sup h h'
theorem word_act (g : GG) {S : A.M.Sub Unit} (h : A.Word S) : A.Word (A.mvS g S) := h.act g
variable {y z : A.M.F} {δ : ℝ}
theorem Fin'.of_mem {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Word S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.Fin' y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ word_top, e ▸ word_bot, hs _ e]
theorem Fin'.of_steps (hz : A.Fin' z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.Fin' y :=
  Fin'.of_mem hz.1 (Set.forall_mem_range.2 hz.2) h
theorem Fin'.zero : A.Fin' 0 :=
  Fin'.of_mem Set.finite_empty (by simp) fun a => by rw [Fil.zero_step]; split_ifs <;> simp
theorem Fin'.ind {S : A.M.Sub Unit} (h : A.Word S) : A.Fin' (Fil.ind S) :=
  Fin'.of_mem (Set.finite_singleton S) (by simpa using h) fun a => by rw [Fil.ind_step]; split_ifs <;> simp
theorem Fin'.smul (h : A.Fin' y) (ξ : ℝ≥0) : A.Fin' (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [HCone.zero_smul']; exact Fin'.zero
  · exact h.of_steps fun a => .inr (.inr ⟨_, (Fil.smul_step hξ y a).symm⟩)
theorem Fin'.addConst (h : A.Fin' y) (c : ℝ) : A.Fin' (y.addConst c) :=
  h.of_steps fun _ => .inr (.inr ⟨_, rfl⟩)
theorem Fin'.clip (h : A.Fin' y) (a : ℝ≥0) : A.Fin' (y.clip a) :=
  h.of_steps fun b => by rw [Fil.step_clip_eq_ite]; split_ifs <;> simp
theorem Fin'.round (h : A.Fin' y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.Fin' (y.round δ θ hδ) :=
  h.of_steps fun _ => .inr (.inr ⟨_, rfl⟩)
theorem Fin'.mv (h : A.Fin' y) (g : GG) : A.Fin' (A.toLeveledPartitionPartyModel.mv g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => word_act g (h.2 a)⟩
theorem Fin'.box (h : A.Fin' y) (h' : A.Fin' z) : A.Fin' (y ⊞₂ z) :=
  ⟨Fil.finite_box h.1 h'.1, Fil.box_step_mem_of_finite (𝒟 := {S | A.Word S}) (fun _ => FiniteLengthSystem.word_sSup)
    (fun _ => FiniteLengthSystem.word_sInf) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.FieldPair)
theorem reduceFiltration_step (y : A.M.F) (a : ℝ) : (A.reduceFiltration₂ P y).step a = A.red P (y.step a) := rfl
theorem reduceFiltration_smul (ξ : ℝ≥0) (y : A.M.F) : A.reduceFiltration₂ P (ξ • y) = ξ • A.reduceFiltration₂ P y := Fil.mapVal_smul _ _ _ ξ y
theorem reduceFiltration_addConst (y : A.M.F) (c : ℝ) : A.reduceFiltration₂ P (y.addConst c) = (A.reduceFiltration₂ P y).addConst c := rfl
theorem reduceFiltration_clip (y : A.M.F) (a : ℝ≥0) : A.reduceFiltration₂ P (y.clip a) = (A.reduceFiltration₂ P y).clip a :=
  Fil.mapVal_clip_comm _ _ _ a y
theorem reduceFiltration_round (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.reduceFiltration₂ P (y.round δ θ hδ) = (A.reduceFiltration₂ P y).round δ θ hδ := rfl
theorem reduceFiltration_renaming (g : GG) (y : A.M.F) : A.reduceFiltration₂ P (A.toLeveledPartitionPartyModel.mv g y) = (A.res P).mv g (A.reduceFiltration₂ P y) :=
  Fil.ext (funext fun a => A.red_act P g (y.step a))
theorem reduceFiltration_indicator (S : A.M.Sub Unit) : A.reduceFiltration₂ P (Fil.ind S) = Fil.ind (A.red P S) := Fil.mapVal_ind _ _ _ S
theorem reduceFiltration_law (y : A.M.F) : (A.reduceFiltration₂ P y).law = y.law := Fil.law_mapVal _ _ _ y
theorem reduceFiltration_mean (y : A.M.F) : (A.reduceFiltration₂ P y).mean = y.mean := Fil.mean_mapVal _ _ _ y
theorem norm_reduceFiltration (y : A.M.F) : nrm (A.reduceFiltration₂ P y) = nrm y := (Fil.inner_le_mapVal _ _ _ y y).2
theorem lipschitzWith_reduceFiltration : LipschitzWith 1 (A.reduceFiltration₂ P) := Fil.mapVal_lip _ (A.reduction_length P) (A.red_top_unit P)
theorem inner_le_inner_reduceFiltration (y z : A.M.F) : ip y z ≤ ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P z) := (Fil.inner_le_mapVal _ _ _ y z).1
theorem isIntegerLabel_reduceFiltration {y : A.M.F} {R : ℕ} (h : HarderNarasimhan.IsIntegerLabel y R) : HarderNarasimhan.IsIntegerLabel (A.reduceFiltration₂ P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_top_unit P),
    (congrArg (A.red P) h.2.2).trans (Fil.map_bot_of_val _ (A.reduction_length P))⟩


theorem reduceFiltration_extendFiltration (y : A.A₀.M.F) : A.reduceFiltration₂ P (A.B.extendFiltration y) = A.A₀.reduceFiltration P.1 y := Fil.ext (funext fun _ => A.B.red_ext P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrable_deg (h : A.Fin' y) : Integrable fun a => A.deg (y.step a) :=
  Fil.integrable_comp_step h.1 A.deg A.deg_bot A.deg_top
theorem D_nonneg (h : A.Fin' y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem D_zero : A.D 0 = 0 := by
  simp only [D, Fil.zero_step, apply_ite A.deg, A.deg_top, A.deg_bot, ite_self, integral_zero, neg_zero]
theorem D_ind {S : A.M.Sub Unit} : A.D (Fil.ind S) = -A.deg S := by
  have e : (fun a => A.deg ((Fil.ind S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Fil.ind_step_of_nonpos S h₀, A.deg_top, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Fil.ind_step_of_mem S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Fil.ind_step_of_one_lt S h₁, A.deg_bot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem D_mv (g : GG) (h : A.Fin' y) : A.D (A.toLeveledPartitionPartyModel.mv g y) = A.D y := by
  simp only [D, deg, LeveledPartitionPartyModel.mv_step, A.dg.act g _ (h.2 _)]
theorem D_smul (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).addConst c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).addConst c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [HCone.zero_smul', A.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, Fil.smul_step hξ]
    rw [Measure.integral_comp_div fun a => A.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_round (h : A.Fin' y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.round δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using Fil.exists_round_le h.1 hδ (fun S => -A.deg S) (by rw [A.deg_bot, neg_zero])
    (by rw [A.deg_top, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem height_clip_le (h : A.Fin' y) (a : ℝ≥0) : A.D (y.clip a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrable_deg h) (A.integrable_deg (h.clip a)) fun b => ?_)
  simp only [Fil.step_clip_eq_ite]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.deg_top.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.deg_bot.symm
theorem D_addConst (y : A.M.F) (c : ℝ) : A.D (y.addConst c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.deg (y.step a)) c)
theorem exists_round_smul (fy : A.Fin' y) {r : ℝ} (hy : y.Within r) (t : ℝ≥0) :
    ∃ y', A.Fin' y' ∧ HarderNarasimhan.IsIntegerLabel y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  obtain ⟨θ, hθ, hD⟩ := A.exists_round (fy.smul t) one_pos
  refine ⟨((t • y).round 1 θ one_pos).addConst (-θ), ((fy.smul t).round θ one_pos).addConst _,
    TameOperations.intLab_round (hy.smul t) hθ, ?_, ?_⟩
  · rw [D_addConst, ← A.D_smul t 0 y, Fil.addConst_zero]
    exact hD
  · have shift := Fil.dist_addConst_self mass ((t • y).round 1 θ one_pos) (-θ)
    have round := Fil.dist_round (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).round 1 θ one_pos).addConst (-θ)) ((t • y).round 1 θ one_pos) (t • y), hθ.2]
end Height
end Host

end AbcNumberFields.DegreeFree.Layer
