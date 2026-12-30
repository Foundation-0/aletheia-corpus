module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
public import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.BandFibers
open HCone Hadamard Member FlatFamily

theorem eq_of_norm_sq_le_inner₃ {E : Type*} [MetricSpace E] [HCone E] {x y : E} (h : nrm x ^ 2 ≤ nrm y ^ 2)
    (h' : nrm y ^ 2 ≤ ip x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
section Members
variable {X Y A A' C D T : Member a}
theorem keepsAt_f' (h : Compat X Y) (i j : ℕ) : Y.KeepsAt i (X.f j) :=
  h.keepsF (finForm_eStar i) (by simp) (e_ne_zero j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem keepsAt_h' (h : Compat X Y) (i j : ℕ) : Y.KeepsAt i (X.h j) :=
  h.keepsH (finForm_eStar i) (by simp) (finForm_eStar j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem inner_hyperplane_line_eq_zero (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.h i) (Y.f j) = 0 := by
  rw [coneInner_comm, h.symm.inner_line_hyperplane (finForm_eStar i) (e_ne_zero j)]
  simp [hij]
theorem inner_line_line_eq_zero (h : Compat X Y) {i j : ℕ} (hij : i ≠ j) : ip (X.f i) (Y.f j) = 0 := by
  have h₁ := (opp_at Y j).inner_eq_neg_inner (keepsAt_f' h j i)
  rw [coneInner_comm, inner_hyperplane_line_eq_zero h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem level_of_sums (hC : IsSum A D C) (hT : IsSum A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := opp_at D i
  have kA := keepsAt_f' hC.1 i i
  have kA' := keepsAt_h' hT.1 i i
  rw [f, Member.h, hC.F (e_ne_zero i), hT.H (finForm_eStar i),
    ← o.symm.box_assoc (o.keeps_box kA o.keeps_left).symm kA'.symm, box_comm _ (A'.h i), ← o.box_assoc kA' kA,
    o.box_cancel (o.keeps_box kA' kA), box_comm]
theorem isSum_mapEquivariant (h : IsSum X Y C) (i : EquivariantHom a b) : IsSum (X.mapH i) (Y.mapH i) (C.mapH i) :=
  ⟨(compat_mapEquivariant_iff i).2 h.1, (congrArg i.fil h.2.1).trans (mapFiltration_box₂ _ _ _ _),
    (congrArg i.fil h.2.2).trans (mapFiltration_box₂ _ _ _ _)⟩
theorem V_and_opposite_mapEquivariant (X : Member a) (i : EquivariantHom a b) : (X.mapH i).V = i.fil X.V ∧ (X.mapH i).V' = i.fil X.V' :=
  ⟨(mapFiltration_box₂ _ _ _ _).symm, (mapFiltration_box₂ _ _ _ _).symm⟩
theorem V_carries {d : EDegen a b} {X' : Member b} (h : d.Carries X X') : d.fil X.V = X'.V ∧ d.fil X.V' = X'.V' := by
  have hf := fun i => h.F (e_ne_zero i)
  have hh := fun i => h.H (finForm_eStar i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact degen_box d.toDegen (by rw [X.inner_F_F_eq_zero]; exact (hf 0 ▸ hf 1 ▸ X'.inner_F_F_eq_zero).le)
  · rw [V', V', Member.h, Member.h, Member.h, Member.h, hh, hh]
    exact degen_box d.toDegen (by rw [X.inner_H_H_eq_zero]; exact (hh 0 ▸ hh 1 ▸ X'.inner_H_H_eq_zero).le)
end Members

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : Member a} (B : BandSystem X)
def Perp (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.prof δ).KeepsAt i u ∧ ip u ((B.prof δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem Perp.inner_profile_h_eq_zero_of_perp (h : Perp B i u) (δ) : ip u ((B.prof δ).h i) = 0 := by
  rw [(opp_at _ i).inner_eq_neg_inner (h δ).1, (h δ).2, neg_zero]
theorem Perp.box (h : Perp B i u) (h' : Perp B i v) : Perp B i (u ⊞₂ v) := fun δ =>
  ⟨(opp_at _ i).keeps_box (h δ).1 (h' δ).1, by
    rw [coneInner_comm, (opp_at _ i).inner_box_left_of_keeps (h δ).1 (h' δ).1, coneInner_comm _ u, coneInner_comm _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem Perp.smul (h : Perp B i u) (t : ℝ≥0) : Perp B i (t • u) := fun δ =>
  ⟨(opp_at _ i).keeps_smul (h δ).1 t, by rw [coneInner_smul_left, (h δ).2, mul_zero]⟩
theorem perp_f (B : BandSystem X) (γ) (h : j ≠ i) : Perp B i ((B.prof γ).f j) := fun δ =>
  ⟨keepsAt_f' (B.compat γ δ) i j, inner_line_line_eq_zero (B.compat γ δ) h⟩
theorem perp_h (B : BandSystem X) (γ) (h : j ≠ i) : Perp B i ((B.prof γ).h j) := fun δ =>
  ⟨keepsAt_h' (B.compat γ δ) i j, inner_hyperplane_line_eq_zero (B.compat γ δ) h⟩
theorem perp_lev (B : BandSystem X) (γ γ') (h : j ≠ i) : Perp B i (B.lev γ γ' j) :=
  (perp_f B γ h).box (perp_h B γ' h)
theorem Perp.lev (h : Perp B i u) (γ γ') :
    Fil.Keeps (B.lev γ γ' i) (B.lev γ' γ i) u ∧ ip u (B.lev γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ ip u (B.lev δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.inner_profile_h_eq_zero_of_perp δ', add_zero, BandSystem.lev] using coneInner_box_superadditive u ((B.prof δ).f i) ((B.prof δ').h i)
  have le := (B.lev_opp γ γ' i).ip_add_ip_nonpos u
  exact ⟨(B.lev_opp γ γ' i).keeps_of_le (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem ceil_box (B : BandSystem X) (γ : BoundedBorelProfile (p := p)) (i : ℕ) :
    (B.prof γ.ceil).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.prof γ).h i = B.lev γ.omP γ.omM i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (finForm_eStar i)
  rw [Member.h, ← smul_H, ← hs]
  refine level_of_sums (D := B.prof (γ.ceil.tsub γ.omP)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.omP.1 μ ≤ γ.ceil.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem act_lev (B : BandSystem X) (γ γ') : a.fil (finitarySwap p 0 1) (B.lev γ γ' 1) = B.lev γ γ' 0 := by
  rw [BandSystem.lev, act_box, F_g _ _ _ (e_ne_zero 1), H_g _ _ _ (finForm_eStar 1), finitarySwap_basis,
    show _ ∘ₗ _ = _ from coact_finitarySwap_dualBasis 0 1 1, Equiv.swap_apply_right, BandSystem.lev]

end AbcFoundations.JetTheory.BandFibers
