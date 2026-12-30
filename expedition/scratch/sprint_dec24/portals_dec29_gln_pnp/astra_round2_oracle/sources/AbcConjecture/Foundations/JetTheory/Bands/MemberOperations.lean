module

public import AbcConjecture.Foundations.JetTheory.Bands.Member
import AbcConjecture.Foundations.JetTheory.Bands.MemberPairs.CompatibleMembers
import AbcConjecture.Foundations.Preliminaries.Filtrations.ParallelSets
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard MemberPairs

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N P : FiniteLengthSystem.{0} K}
variable {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N} {c : Act (FinitaryGL p) P}
structure IsMember (a : Act (FinitaryGL p) M) (F : Vec p → M.F) (H : Form p → M.F) : Prop where
  F_g : ∀ (g : FinitaryGL p) d, d ≠ 0 → a.fil g (F d) = F (g.1 d)
  H_g : ∀ (g : FinitaryGL p) φ, FinForm p φ → a.fil g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).mean = 0
  opp : Fil.Opp (F (e p 0)) (H (eStar p 0))
  inner_F_F_eq_zero : ip (F (e p 0)) (F (e p 1)) = 0
  inner_F_H_eq_zero : ip (F (e p 0)) (H (eStar p 1)) = 0
  inner_H_H_eq_zero : ip (H (eStar p 0)) (H (eStar p 1)) = 0
  flatF : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  flatH : H (eStar p 0 + eStar p 1) ⊞₂ H (eStar p 1) = H (eStar p 0) ⊞₂ H (eStar p 1)
def IsMember.member {F H} (h : IsMember a F H) : Member a := { h with F := F, H := H }
def EDegen.Keeps (d : EDegen a b) (X : Member a) : Prop := Fil.Opp (d.fil (X.f 0)) (d.fil (X.h 0))
def EDegen.Carries (d : EDegen a b) (X : Member a) (Y : Member b) : Prop :=
  Y.f 0 = d.fil (X.f 0) ∧ Y.h 0 = d.fil (X.h 0)
namespace Member
variable {X Y Z : Member a}
private theorem ext_line_hyperplane (hF : ∀ d, X.F d = Y.F d) (hH : ∀ φ, X.H φ = Y.H φ) : X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
theorem isMember_smul (t : ℝ≥0) (X : Member a) : IsMember a (fun d => t • X.F d) fun φ => t • X.H φ where
  F_g g d hd := by rw [fil_smul, X.F_g g d hd]
  H_g g φ hφ := by rw [fil_smul, X.H_g g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc]
  mean := by rw [Fil.mean_smul, X.mean, mul_zero]
  opp := X.opp.smul t
  inner_F_F_eq_zero := by rw [coneInner_smul_smul, X.inner_F_F_eq_zero, mul_zero]
  inner_F_H_eq_zero := by rw [coneInner_smul_smul, X.inner_F_H_eq_zero, mul_zero]
  inner_H_H_eq_zero := by rw [coneInner_smul_smul, X.inner_H_H_eq_zero, mul_zero]
  flatF := by rw [← smul_box, ← smul_box, X.flatF]
  flatH := by rw [← smul_box, ← smul_box, X.flatH]
def smul (t : ℝ≥0) (X : Member a) : Member a := (isMember_smul t X).member
instance : SMul ℝ≥0 (Member a) := ⟨smul⟩
@[simp] theorem smul_F (t : ℝ≥0) (X : Member a) (d) : (t • X).F d = t • X.F d := rfl
@[simp] theorem smul_H (t : ℝ≥0) (X : Member a) (φ) : (t • X).H φ = t • X.H φ := rfl
theorem isMember_box (h : Compat X Y) : IsMember a (fun d => X.F d ⊞₂ Y.F d) fun φ => X.H φ ⊞₂ Y.H φ where
  F_g g d hd := by rw [fil_box, X.F_g g d hd, Y.F_g g d hd]
  H_g g φ hφ := by rw [fil_box, X.H_g g φ hφ, Y.H_g g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc, Y.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc, Y.H_smul c φ hc]
  mean := by rw [Fil.mean_box, X.mean, Y.mean, add_zero]
  opp := Y.opp.box X.opp h.1 h.2.1
  inner_F_F_eq_zero := inner_box_box_eq_zero X.opp Y.opp h.1 (keeps_f X.compatible_self 0 1) (keeps_f h.symm 0 1) (keeps_f h 0 1)
    (keeps_f Y.compatible_self 0 1) X.inner_F_F_eq_zero (inner_f_f_of_ne h zero_ne_one) (inner_f_f_of_ne h.symm zero_ne_one) Y.inner_F_F_eq_zero
  inner_F_H_eq_zero := inner_box_box_eq_zero X.opp Y.opp h.1 (keeps_h X.compatible_self 0 1) (keeps_h h.symm 0 1) (keeps_h h 0 1)
    (keeps_h Y.compatible_self 0 1) X.inner_F_H_eq_zero (inner_f_h_eq_zero_of_ne h zero_ne_one) (inner_f_h_eq_zero_of_ne h.symm zero_ne_one) Y.inner_F_H_eq_zero
  inner_H_H_eq_zero := inner_box_box_eq_zero X.opp.symm Y.opp.symm h.2.1.symm (keeps_h X.compatible_self 0 1).symm
    (keeps_h h.symm 0 1).symm (keeps_h h 0 1).symm (keeps_h Y.compatible_self 0 1).symm X.inner_H_H_eq_zero
    (inner_h_h_eq_zero_of_ne h zero_ne_one) (inner_h_h_eq_zero_of_ne h.symm zero_ne_one) Y.inner_H_H_eq_zero
  flatF := by
    rw [interchange_line_line h (finForm_eStar 0) (by simp) (e_ne_zero 1) (by simp),
      interchange_line_line h (finForm_eStar 0) (by simp) (e_ne_zero 1) (by simp), X.flatF, Y.flatF]
  flatH := by
    rw [interchange_hyperplane_hyperplane h (u := e p 0) finForm_eStar_add (by simp) (finForm_eStar 1) (by simp),
      interchange_hyperplane_hyperplane h (u := e p 0) (finForm_eStar 0) (by simp) (finForm_eStar 1) (by simp), X.flatH, Y.flatH]
def box (X Y : Member a) (h : Compat X Y) : Member a := (isMember_box h).member
@[simp] theorem box_F (h : Compat X Y) (d) : (X.box Y h).F d = X.F d ⊞₂ Y.F d := rfl
@[simp] theorem box_H (h : Compat X Y) (φ) : (X.box Y h).H φ = X.H φ ⊞₂ Y.H φ := rfl
def IsSum (X Y Z : Member a) : Prop := Compat X Y ∧ Z.f 0 = X.f 0 ⊞₂ Y.f 0 ∧ Z.h 0 = X.h 0 ⊞₂ Y.h 0
def MemberLe (X Z : Member a) : Prop := ∃ Y, IsSum X Y Z
theorem isSum_box (h : Compat X Y) : IsSum X Y (X.box Y h) := ⟨h, rfl, rfl⟩
theorem isMember_dual (X : Member a) :
    IsMember (a.comp (tau p)) (fun d => X.H (toForm d))
      fun φ => open Classical in if FinForm p φ then X.F (toVec φ) else 0 where
  F_g g d hd := by rw [Act.comp_fil, X.H_g _ _ (finForm_toForm hd), ← coact_tau]
  H_g g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.coact g), Act.comp_fil, X.F_g _ _ (toVec_ne_zero hφ), tau_toVec g hφ]
  F_smul c d hc := by rw [toForm_smul, X.H_smul c _ hc]
  H_smul c φ hc := by
    by_cases hφ : FinForm p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), toVec_smul hc hφ, X.F_smul c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (finForm_smul_iff hc).1 hφ)]
  mean := by rw [toForm_e, X.mean_H (finForm_eStar 0)]
  opp := by simpa only [toForm_e, ite_eq_left (finForm_eStar _), toVec_eStar] using X.opp.symm
  inner_F_F_eq_zero := by simpa only [toForm_e] using X.inner_H_H_eq_zero
  inner_F_H_eq_zero := by
    simpa only [toForm_e, ite_eq_left (finForm_eStar _), toVec_eStar] using inner_h_f_of_ne X.compatible_self zero_ne_one
  inner_H_H_eq_zero := by simpa only [ite_eq_left (finForm_eStar _), toVec_eStar] using X.inner_F_F_eq_zero
  flatF := by simpa only [toForm_e_add, toForm_e] using X.flatH
  flatH := by
    simpa only [ite_eq_left (finForm_eStar _), ite_eq_left finForm_eStar_add, toVec_eStar, toVec_eStar_add] using X.flatF
def dual (X : Member a) : Member (a.comp (tau p)) := (isMember_dual X).member
theorem dual_F (X : Member a) (d) : X.dual.F d = X.H (toForm d) := rfl
theorem dual_H (X : Member a) {φ} (h : FinForm p φ) : X.dual.H φ = X.F (toVec φ) := ite_eq_left h
@[simp] theorem dual_f (X : Member a) (i) : X.dual.f i = X.h i := by
  rw [f, dual_F X, toForm_e]
@[simp] theorem dual_h (X : Member a) (i) : X.dual.h i = X.f i := by
  rw [h, dual_H X (finForm_eStar i), toVec_eStar]
theorem isMember_res (X : Member a) (ι : ℕ ↪ ℕ) :
    IsMember (a.comp (reidx p ι)) (fun d => X.F (upV ι d)) fun φ => X.H (upF ι φ) := by
  obtain ⟨g, hv, hφ⟩ := exists_plane (p := p) ι
  have f₀ : X.F (upV ι (e p 0)) = a.fil g (X.f 0) := by rw [X.F_g g _ (e_ne_zero 0), hv _ (by simp)]
  have f₁ : X.F (upV ι (e p 1)) = a.fil g (X.f 1) := by rw [X.F_g g _ (e_ne_zero 1), hv _ (by simp)]
  have f₂ : X.F (upV ι (e p 0 + e p 1)) = a.fil g (X.F (e p 0 + e p 1)) := by
    rw [X.F_g g _ e_add_ne_zero, hv _ (by simp)]
  have h₀ : X.H (upF ι (eStar p 0)) = a.fil g (X.h 0) := by rw [X.H_g g _ (finForm_eStar 0), ← hφ _ (by simp)]
  have h₁ : X.H (upF ι (eStar p 1)) = a.fil g (X.h 1) := by rw [X.H_g g _ (finForm_eStar 1), ← hφ _ (by simp)]
  have h₂ : X.H (upF ι (eStar p 0 + eStar p 1)) = a.fil g (X.H (eStar p 0 + eStar p 1)) := by
    rw [X.H_g g _ finForm_eStar_add, ← hφ _ (by simp)]
  exact {
    F_g g d hd := by
      rw [Act.comp_fil, X.F_g _ _ ((map_ne_zero_iff _ (up_injective ι)).2 hd), reidx_up]
    H_g g φ hφ := by rw [Act.comp_fil, X.H_g _ _ (hφ.upF ι), ← coact_reindex_extendForm]
    F_smul c d hc := by rw [LinearMap.map_smul, X.F_smul c _ hc]
    H_smul c φ hc := by rw [extendForm_smul, X.H_smul c _ hc]
    mean := by rw [up_e, X.mean_F (e_ne_zero _)]
    opp := by rw [f₀, h₀]; exact (opp_mapFiltration_iff _ _).2 X.opp
    inner_F_F_eq_zero := by rw [f₀, f₁]; exact (inner_mapFiltration₂ _ _ _ _).trans X.inner_F_F_eq_zero
    inner_F_H_eq_zero := by rw [f₀, h₁]; exact (inner_mapFiltration₂ _ _ _ _).trans X.inner_F_H_eq_zero
    inner_H_H_eq_zero := by rw [h₀, h₁]; exact (inner_mapFiltration₂ _ _ _ _).trans X.inner_H_H_eq_zero
    flatF := by rw [f₀, f₁, f₂, ← fil_box, ← fil_box, X.flatF]
    flatH := by rw [h₀, h₁, h₂, ← fil_box, ← fil_box, X.flatH] }
def res (X : Member a) (ι : ℕ ↪ ℕ) : Member (a.comp (reidx p ι)) := (isMember_res X ι).member
@[simp] theorem res_f (X : Member a) (ι i) : (X.res ι).f i = X.f (ι i) := congrArg X.F (up_e ι i)
@[simp] theorem res_h (X : Member a) (ι i) : (X.res ι).h i = X.h (ι i) := congrArg X.H (extendForm_dualBasis ι i)
theorem isMember_map (d : EDegen a b) (h : d.Keeps X) :
    IsMember b (fun v => d.fil (X.F v)) fun φ => d.fil (X.H φ) := by
  have kf := keeps_f X.compatible_self 0 1
  have kh := keeps_h X.compatible_self 0 1
  have s₀ := finForm_eStar (p := p) 0
  have s₁ := finForm_eStar (p := p) 1
  have s₂ := finForm_eStar_add (p := p)
  exact {
    F_g g v hv := by rw [← d.fil_act, X.F_g g v hv]
    H_g g φ hφ := by rw [← d.fil_act, X.H_g g φ hφ]
    F_smul c v hc := by rw [X.F_smul c v hc]
    H_smul c φ hc := by rw [X.H_smul c φ hc]
    mean := (degen_mean _ _).trans X.mean
    opp := h
    inner_F_F_eq_zero := (coneInner_comm _ _).trans ((degen_keeps _ h kf).2.1.trans ((coneInner_comm _ _).trans X.inner_F_F_eq_zero))
    inner_F_H_eq_zero := (coneInner_comm _ _).trans ((degen_keeps _ h kh).2.1.trans ((coneInner_comm _ _).trans X.inner_F_H_eq_zero))
    inner_H_H_eq_zero := (coneInner_comm _ _).trans ((degen_keeps _ h kh).2.2.trans ((coneInner_comm _ _).trans X.inner_H_H_eq_zero))
    flatF := by
      have k : Fil.Keeps (X.F (e p 0 + e p 1)) (X.h 0) (X.f 1) :=
        X.compatible_self.keepsF s₀ (by simp) (e_ne_zero 1) (.inl (by simp))
      rw [box_comm, ← degen_box_F d h s₀ (by simp) k, box_comm, X.flatF, box_comm,
        degen_box_F d h s₀ (by simp) kf, box_comm]
    flatH := by
      have k : Fil.Keeps (X.f 0) (X.H (eStar p 0 + eStar p 1)) (X.h 1) :=
        X.compatible_self.keepsH s₂ (by simp) s₁ (.inl (by simp))
      rw [box_comm, ← degen_box_H d h s₂ (by simp) k, box_comm, X.flatH, box_comm,
        degen_box_H d h s₀ (by simp) kh, box_comm] }
def map (X : Member a) (d : EDegen a b) (h : d.Keeps X) : Member b := (isMember_map d h).member
theorem keeps_hom (i : EquivariantHom a b) (X : Member a) : i.degen.Keeps X := (opp_mapFiltration_iff _ _).2 X.opp
def mapH (X : Member a) (i : EquivariantHom a b) : Member b := X.map i.degen (keeps_hom i X)
@[simp] theorem mapEquivariant_F (X : Member a) (i : EquivariantHom a b) (v) : (X.mapH i).F v = i.fil (X.F v) := rfl
@[simp] theorem mapEquivariant_H (X : Member a) (i : EquivariantHom a b) (φ) : (X.mapH i).H φ = i.fil (X.H φ) := rfl
theorem carries_map (d : EDegen a b) (h : d.Keeps X) : d.Carries X (X.map d h) := ⟨rfl, rfl⟩
theorem carries_mapEquivariant (i : EquivariantHom a b) (X : Member a) : i.degen.Carries X (X.mapH i) := ⟨rfl, rfl⟩
theorem mapEquivariant_smul (i : EquivariantHom a b) (t : ℝ≥0) (X : Member a) : (t • X).mapH i = t • X.mapH i :=
  ext_line_hyperplane (fun _ => mapFiltration_smul₃ i.hom (i.lg Unit) t _) fun _ => mapFiltration_smul₃ i.hom (i.lg Unit) t _
theorem mapEquivariant_dual (i : EquivariantHom a b) (X : Member a) : X.dual.mapH (i.res (tau p)) = (X.mapH i).dual :=
  ext_line_hyperplane (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.fil (FinForm p φ) _ _).trans (if_congr Iff.rfl rfl (mapFiltration_zero₃ i.hom (i.lg Unit)))
theorem smul_dual (t : ℝ≥0) (X : Member a) : (t • X).dual = t • X.dual :=
  ext_line_hyperplane (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (FinForm p φ) _ _).trans (if_congr Iff.rfl rfl (HCone.smul_zero t))).symm
theorem smul_res (t : ℝ≥0) (X : Member a) (ι) : (t • X).res ι = t • X.res ι := rfl

theorem Compat.smul (h : Compat X Y) (s t : ℝ≥0) : Compat (s • X) (t • Y) :=
  have k : ∀ {z}, Y.KeepsAt 0 z → (t • Y).KeepsAt 0 (s • z) := fun hz => Y.opp.smul_keeps (Y.opp.keeps_smul hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
private theorem IsSum.eqv (h : IsSum X Y Z) : Eqv Z (X.box Y h.1) := h.2
private theorem IsSum.f_eq (h : IsSum X Y Z) (i) : Z.f i = X.f i ⊞₂ Y.f i := h.eqv.F (e_ne_zero i)
private theorem IsSum.h_eq (h : IsSum X Y Z) (i) : Z.h i = X.h i ⊞₂ Y.h i := h.eqv.H (finForm_eStar i)
private theorem IsSum.diff_at (h : IsSum X Y Z) (i) : Y.f i = Z.f i ⊞₂ X.h i ∧ Y.h i = Z.h i ⊞₂ X.f i := by
  rw [h.f_eq, h.h_eq, box_comm (X.f i), box_comm (X.h i), (opp_at X i).box_cancel (keeps_f h.1.symm i i),
    (opp_at X i).symm.box_cancel (keeps_h h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
theorem IsSum.compat {W} (h : IsSum X Y Z) (hX : Compat X W) (hY : Compat Y W) : Compat Z W := by
  rw [Compat, h.f_eq, h.h_eq, h.f_eq, h.h_eq]
  exact ⟨W.opp.keeps_box hX.1 hY.1, W.opp.keeps_box hX.2.1 hY.2.1, W.opp.keeps_box hX.2.2.1 hY.2.2.1,
    W.opp.keeps_box hX.2.2.2 hY.2.2.2⟩
theorem IsSum.compat_of_isSum_right {W} (h : IsSum X Y Z) (hX : Compat X W) (hZ : Compat Z W) : Compat Y W := by
  rw [Compat, (h.diff_at 0).1, (h.diff_at 0).2, (h.diff_at 1).1, (h.diff_at 1).2]
  exact ⟨W.opp.keeps_box hZ.1 hX.2.1, W.opp.keeps_box hZ.2.1 hX.1, W.opp.keeps_box hZ.2.2.1 hX.2.2.2,
    W.opp.keeps_box hZ.2.2.2 hX.2.2.1⟩
theorem IsSum.symm (h : IsSum X Y Z) : IsSum Y X Z :=
  ⟨h.1.symm, h.2.1.trans (box_comm _ _), h.2.2.trans (box_comm _ _)⟩
theorem IsSum.F (h : IsSum X Y Z) {d} (hd : d ≠ 0) : Z.F d = X.F d ⊞₂ Y.F d := h.eqv.F hd
theorem IsSum.H (h : IsSum X Y Z) {φ} (hφ : FinForm p φ) : Z.H φ = X.H φ ⊞₂ Y.H φ := h.eqv.H hφ
theorem IsSum.leg (h : IsSum X Y Z) (s) : Z.leg s = X.leg s ⊞₂ Y.leg s := by
  rw [Member.leg, h.F (vecAt_ne_zero s), h.H (finForm_formAt s),
    interchange_line_hyperplane h.1 (vecAt_ne_zero s) (finForm_formAt s) (formAt_vecAt.2 rfl), smul_box]
  rfl
theorem IsSum.ipL {W} (h : IsSum X Y Z) (hX : Compat X W) (hY : Compat Y W) :
    ipL Z W = ipL X W + ipL Y W := by
  rw [Member.ipL, h.2.1, coneInner_comm, W.opp.inner_box_left_of_keeps hX.1 hY.1, coneInner_comm (W.f 0), coneInner_comm (W.f 0)]
theorem IsSum.diff (h : IsSum X Y Z) : Y.f 0 = Z.f 0 ⊞₂ X.h 0 ∧ Y.h 0 = Z.h 0 ⊞₂ X.f 0 := h.diff_at 0
theorem IsSum.smul (h : IsSum X Y Z) (t : ℝ≥0) : IsSum (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (smul_box _ _ _), (congrArg (t • ·) h.2.2).trans (smul_box _ _ _)⟩
theorem isSum_smul (X : Member a) (s t : ℝ≥0) : IsSum (s • X) (t • X) ((s + t) • X) :=
  ⟨X.compatible_self.smul s t, (smul_box_smul _ _ _).symm, (smul_box_smul _ _ _).symm⟩
theorem leg_smul (t : ℝ≥0) (X : Member a) (s) : (t • X).leg s = t • X.leg s := by
  rw [leg, leg, smul_F, smul_H, ← smul_box, ← mul_smul, ← mul_smul, mul_comm]
theorem smul_smul (s t : ℝ≥0) (X : Member a) : s • t • X = (s * t) • X :=
  ext_line_hyperplane (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
theorem one_smul (X : Member a) : (1 : ℝ≥0) • X = X :=
  ext_line_hyperplane (fun _ => _root_.one_smul ℝ≥0 _) fun _ => _root_.one_smul ℝ≥0 _
theorem MemberLe.compat (h : MemberLe X Y) : Compat X Y :=
  have ⟨_, hs⟩ := h
  (hs.compat X.compatible_self hs.1.symm).symm
theorem MemberLe.refl (X : Member a) : MemberLe X X :=
  ⟨(0 : ℝ≥0) • X, by simpa only [add_zero, one_smul] using isSum_smul X 1 0⟩
theorem MemberLe.trans (h : MemberLe X Y) (h' : MemberLe Y Z) (hc : Compat X Z) : MemberLe X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE : Compat X E := (hE.compat_of_isSum_right (MemberLe.compat ⟨D, hD⟩).symm hc.symm).symm
  have hDE : Compat D E := hD.compat_of_isSum_right hXE hE.1
  refine ⟨D.box E hDE, ((isSum_box hDE).compat hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.opp.box_assoc hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.opp.symm.box_assoc hXE.2.1.symm hDE.2.1.symm]
    rfl
theorem MemberLe.smul (h : MemberLe X Y) (t : ℝ≥0) : MemberLe (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
theorem MemberLe.congr {X' Y'} (h : MemberLe X Y) (hX : Eqv X X') (hY : Eqv Y Y') : MemberLe X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
theorem le_smul (X : Member a) {s t : ℝ≥0} (h : s ≤ t) : MemberLe (s • X) (t • X) :=
  ⟨(t - s) • X, by simpa only [add_tsub_cancel_of_le h] using isSum_smul X s (t - s)⟩
theorem Compat.dual (h : Compat X Y) : Compat X.dual Y.dual := by
  simp only [Compat, KeepsAt, dual_f, dual_h]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
theorem Compat.res (h : Compat X Y) (ι) : Compat (X.res ι) (Y.res ι) := by
  simp only [Compat, KeepsAt, res_f, res_h]
  exact ⟨keeps_f h _ _, keeps_h h _ _, keeps_f h _ _, keeps_h h _ _⟩
theorem MemberLe.dual (h : MemberLe X Y) : MemberLe X.dual Y.dual :=
  h.elim fun D hD => ⟨D.dual, hD.1.dual, by simpa only [dual_f] using hD.2.2, by simpa only [dual_h] using hD.2.1⟩
private theorem mapEquivariant_iff (i : EquivariantHom a b) : Compat (X.mapH i) (Y.mapH i) ↔ Compat X Y :=
  have k : ∀ {z}, (Y.mapH i).KeepsAt 0 (i.fil z) ↔ Y.KeepsAt 0 z := keeps_mapFiltration_iff i.hom (i.lg Unit)
  and_congr k (and_congr k (and_congr k k))
theorem MemberLe.mapH (h : MemberLe X Y) (i : EquivariantHom a b) : MemberLe (X.mapH i) (Y.mapH i) :=
  h.elim fun D hD => ⟨D.mapH i, (mapEquivariant_iff i).2 hD.1,
    (congrArg i.fil hD.2.1).trans (mapFiltration_box₂ i.hom (i.lg Unit) _ _),
    (congrArg i.fil hD.2.2).trans (mapFiltration_box₂ i.hom (i.lg Unit) _ _)⟩
theorem compat_mapEquivariant_iff (i : EquivariantHom a b) : Compat (X.mapH i) (Y.mapH i) ↔ Compat X Y := mapEquivariant_iff i
theorem leg_mapEquivariant (i : EquivariantHom a b) (X : Member a) (s) : (X.mapH i).leg s = i.fil (X.leg s) :=
  ((mapFiltration_smul₃ i.hom (i.lg Unit) _ _).trans (congrArg _ (mapFiltration_box₂ i.hom (i.lg Unit) _ _))).symm
theorem exists_leg_dual : ∃ (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} (X : Member a) s, X.dual.leg s = X.leg (γ • s) := by
  refine ⟨MemberPairs.flip p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, ec⟩, c', hc', ec'⟩ := dual_node s
  rw [leg, leg, dual_F, dual_H X (finForm_formAt s), ec, ec', toVec_toForm (smul_ne_zero hc' (vecAt_ne_zero _)),
    X.F_smul c' _ hc', X.H_smul c _ hc, box_comm]
private theorem isMember_lim (X : ℕ → Member a) {x x' : M.F} (hx : Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx' : Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    IsMember a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have tF : ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun hv => tendsto_nhds_limUnder ((exists_tendsto_F hx hv).imp fun _ h => h.1)
  have tH : ∀ {φ}, FinForm p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((exists_tendsto_H hx' hφ).imp fun _ h => h.1)
  have f₀ := tF (e_ne_zero 0)
  have f₁ := tF (e_ne_zero 1)
  have h₀ := tH (finForm_eStar 0)
  have h₁ := tH (finForm_eStar 1)
  exact {
    F_g g v hv := by
      have := ((continuous_fil a g).tendsto _).comp (tF hv)
      simp only [Function.comp_def, Member.F_g _ g v hv] at this
      exact this.limUnder_eq.symm
    H_g g φ hφ := by
      have := ((continuous_fil a g).tendsto _).comp (tH hφ)
      simp only [Function.comp_def, Member.H_g _ g φ hφ] at this
      exact this.limUnder_eq.symm
    F_smul c v hc := by simp only [Member.F_smul _ c v hc]
    H_smul c φ hc := by simp only [Member.H_smul _ c φ hc]
    mean := by
      rw [← Fil.inner_ind_top₂]
      exact inner_eq_zero_of_tendsto tendsto_const_nhds f₀ fun n => (Fil.inner_ind_top₂ _).trans (X n).mean
    opp := tendsto_nhds_unique (tendsto_box f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).opp)
    inner_F_F_eq_zero := inner_eq_zero_of_tendsto f₀ f₁ fun n => (X n).inner_F_F_eq_zero
    inner_F_H_eq_zero := inner_eq_zero_of_tendsto f₀ h₁ fun n => (X n).inner_F_H_eq_zero
    inner_H_H_eq_zero := inner_eq_zero_of_tendsto h₀ h₁ fun n => (X n).inner_H_H_eq_zero
    flatF := tendsto_nhds_unique (tendsto_box (tF e_add_ne_zero) f₁)
      ((tendsto_box f₀ f₁).congr fun n => (X n).flatF.symm)
    flatH := tendsto_nhds_unique (tendsto_box (tH finForm_eStar_add) h₁)
      ((tendsto_box h₀ h₁).congr fun n => (X n).flatH.symm) }
theorem exists_lim (X : ℕ → Member a) (hc : ∀ m n, Compat (X m) (X n)) (h : CauchySeq fun n => (X n).f 0) :
    ∃ Y : Member a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, Compat (X n) W) → Compat Y W := by
  have h' : CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dist_h (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(isMember_lim X hf hh).member, hf, hh, fun W hW => compatible_of_tendsto hf hh hW⟩
theorem MemberLe.of_tendsto {X Y : ℕ → Member a} {X' Y' : Member a} (h : ∀ n, MemberLe (X n) (Y n))
    (hXX : ∀ m n, Compat (X m) (X n)) (hXY : ∀ m n, Compat (X m) (Y n)) (hYY : ∀ m n, Compat (Y m) (Y n))
    (hX : Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY : Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    MemberLe X' Y' := by
  choose D hD using h
  have hDX : ∀ m n, Compat (D m) (X n) := fun m n => (hD m).compat_of_isSum_right (hXX m n) (hXY n m).symm
  have hDY : ∀ m n, Compat (D m) (Y n) := fun m n => (hD m).compat_of_isSum_right (hXY m n) (hYY m n)
  have hDD : ∀ m n, Compat (D m) (D n) := fun m n => (hD m).compat_of_isSum_right (hDX n m).symm (hDY n m).symm
  have conv : Tendsto (fun n => (D n).f 0) atTop (𝓝 (Y'.f 0 ⊞₂ X'.h 0)) :=
    (tendsto_box hY.1 hX.2).congr fun n => (hD n).diff.1.symm
  obtain ⟨D', hf, hh, hW⟩ := exists_lim D hDD conv.cauchySeq
  exact ⟨D', (hW X' fun n => (compatible_of_tendsto hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendsto_box hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendsto_box hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
theorem exists_of_halves (Q : Half a) (Q' : Half (a.comp (tau p))) (h : Fil.Opp (Q.F (e p 0)) (Q'.F (e p 0)))
    (h' : ip (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X : Member a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, FinForm p φ → X.H φ = Q'.F (toVec φ) := by
  classical
  have hm : IsMember a Q.F fun φ => if FinForm p φ then Q'.F (toVec φ) else 0 := {
    F_g := Q.F_g
    H_g g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.coact g), ← tau_toVec g hφ, ← Q'.F_g _ _ (toVec_ne_zero hφ),
        Act.comp_fil, tau_tau]
    F_smul := Q.F_smul
    H_smul c φ hc := by
      by_cases hφ : FinForm p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), toVec_smul hc hφ, Q'.F_smul c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (finForm_smul_iff hc).1 hφ)]
    mean := Q.mean
    opp := by simpa only [ite_eq_left (finForm_eStar _), toVec_eStar] using h
    inner_F_F_eq_zero := Q.inner_F_F_eq_zero
    inner_F_H_eq_zero := by simpa only [ite_eq_left (finForm_eStar _), toVec_eStar] using h'
    inner_H_H_eq_zero := by simpa only [ite_eq_left (finForm_eStar _), toVec_eStar] using Q'.inner_F_F_eq_zero
    flatF := Q.flatF
    flatH := by
      simpa only [ite_eq_left (finForm_eStar _), ite_eq_left finForm_eStar_add, toVec_eStar, toVec_eStar_add]
        using Q'.flatF }
  exact ⟨hm.member, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end Member
namespace EDegen.Carries
open Member
variable {d : EDegen a b} {X Y Z : Member a} {X' Y' Z' : Member b}
theorem keeps (h : d.Carries X X') : d.Keeps X := by rw [EDegen.Keeps, ← h.1, ← h.2]; exact X'.opp
theorem F (h : d.Carries X X') {v} (hv : v ≠ 0) : X'.F v = d.fil (X.F v) :=
  Eqv.F (Y := X.map d h.keeps) h hv
theorem H (h : d.Carries X X') {φ} (hφ : FinForm p φ) : X'.H φ = d.fil (X.H φ) :=
  Eqv.H (Y := X.map d h.keeps) h hφ
theorem leg (h : d.Carries X X') (s) : X'.leg s = d.fil (X.leg s) := by
  obtain ⟨i, hi⟩ := exists_eStar_ne (vecAt_ne_zero s)
  have k := X.compatible_self.keepsH (finForm_eStar i) hi (finForm_formAt s) (.inl (formAt_vecAt.2 rfl))
  rw [Member.leg, h.F (vecAt_ne_zero s), h.H (finForm_formAt s), box_comm,
    ← degen_box_F d h.keeps (finForm_eStar i) hi k, box_comm]
  exact (degen_smul d.toDegen _ _).symm
theorem trans {d' : EDegen b c} {X'' : Member c} (h : d.Carries X X') (h' : d'.Carries X' X'') :
    (d.trans d').Carries X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
theorem congr (h : d.Carries X X') (hX : Eqv X Y) (hY : Eqv X' Y') : d.Carries Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
theorem compat (h : d.Carries X X') (h' : d.Carries Y Y') (hc : Compat X Y) :
    Compat X' Y' ∧ ipL X' Y' = ipL X Y := by
  have k : ∀ {z}, Y.KeepsAt 0 z → _ := fun hz => degen_keeps d.toDegen h'.keeps hz
  have f₁ : X'.f 1 = d.fil (X.f 1) := h.F (e_ne_zero 1)
  have h₁ : X'.h 1 = d.fil (X.h 1) := h.H (finForm_eStar 1)
  rw [Compat, KeepsAt, KeepsAt, KeepsAt, KeepsAt, ipL, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
theorem smul (h : d.Carries X X') (t : ℝ≥0) : d.Carries (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (degen_smul d.toDegen t _).symm,
    (congrArg (t • ·) h.2).trans (degen_smul d.toDegen t _).symm⟩
theorem sum (h : d.Carries X X') (h' : d.Carries Y Y') (hs : IsSum X Y Z) (hs' : IsSum X' Y' Z') :
    d.Carries Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, degen_box_F d h'.keeps (finForm_eStar 0) (eStar_e_ne 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, degen_box_H d h'.keeps (finForm_eStar 0) (eStar_e_ne 0) hs.1.2.1]⟩
theorem diff (h : d.Carries X X') (h' : d.Carries Z Z') (hs : IsSum X Y Z) (hs' : IsSum X' Y' Z') :
    d.Carries Y Y' :=
  have hc : Compat Z X := (MemberLe.compat ⟨Y, hs⟩).symm
  ⟨by rw [hs'.diff.1, hs.diff.1, h.2, h'.1, degen_box_H d h.keeps (finForm_eStar 0) (eStar_e_ne 0) hc.1],
    by rw [hs'.diff.2, hs.diff.2, h.1, h'.2, degen_box_F d h.keeps (finForm_eStar 0) (eStar_e_ne 0) hc.2.1]⟩
theorem dual (h : d.Carries X X') : (d.res (tau p)).Carries X.dual X'.dual :=
  ⟨by simpa using h.2, by simpa using h.1⟩
theorem res (h : d.Carries X X') (ι) : (d.res (reidx p ι)).Carries (X.res ι) (X'.res ι) :=
  ⟨by simpa using h.F (e_ne_zero _), by simpa using h.H (finForm_eStar _)⟩
end EDegen.Carries
def Half.KeptBy (Q : Half a) (G : Member a) : Prop := G.KeepsAt 0 (Q.F (e p 0)) ∧ G.KeepsAt 0 (Q.F (e p 1))
def Half.Far (Q : Half a) : Prop :=
  ∀ ξ : M.F, (∀ᶠ n in atTop, a.fil (finitarySwap p 0 n) ξ = ξ) → ip (Q.F (e p 0)) ξ ≤ 0
theorem Member.of_keptBy {X G : Member a} {Q : Half a} {Q' : Half (a.comp (tau p))}
    (h : ∀ i, X.f i = Q.F (e p i)) (h' : ∀ i, X.h i = Q'.F (e p i)) (hQ : Q.KeptBy G) (hQ' : Q'.KeptBy G.dual) :
    X.Compat G := by
  simp only [Half.KeptBy, Member.KeepsAt, Member.dual_f, Member.dual_h] at hQ'
  rw [Member.Compat, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩

end AbcFoundations.JetTheory
