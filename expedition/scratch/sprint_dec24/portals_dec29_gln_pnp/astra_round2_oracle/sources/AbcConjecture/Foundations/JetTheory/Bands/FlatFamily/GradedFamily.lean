module

public import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.PreservingGradings
public import AbcConjecture.Foundations.JetTheory.Bands.Degenerations
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FlatFamily
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} {ε : ℝ} (Φ : Fib X ε)
variable {a' : Act (FinitaryGL p) N} (c : EDegen (a.comp (reidx p shE)) a') (b' : N.F)

def CenteredGradedFiber (v : Vec p) : N.F := c.toDegen.fil (Φ.H v) ⊞₂ b'
variable {c b'}
theorem fil_Pl_eq (hb' : ∀ g, a'.fil g b' = b') (g : FinitaryGL p) {v : Vec p} (hv : v ≠ 0) :
    a'.fil g (CenteredGradedFiber Φ c b' v) = CenteredGradedFiber Φ c b' (g.1 v) := by
  rw [CenteredGradedFiber, act_box, hb', CenteredGradedFiber, ← Φ.H_g g v hv]
  exact congrArg (· ⊞₂ b') (c.fil_act g _).symm
theorem inner_Pl_nodes_eq (hb' : ∀ g, a'.fil g b' = b') {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    ip (CenteredGradedFiber Φ c b' (vecAt s)) (CenteredGradedFiber Φ c b' (vecAt t)) = ip (CenteredGradedFiber Φ c b' (e p 0)) (CenteredGradedFiber Φ c b' (e p 1)) := by
  obtain ⟨g, hg₀, hg₁⟩ := exists_move_nodes h
  rw [← inner_act_act a' g (CenteredGradedFiber Φ c b' (e p 0)), fil_Pl_eq Φ hb' g (e_ne_zero 0), fil_Pl_eq Φ hb' g (e_ne_zero 1), hg₀, hg₁]

variable (hc : FiniteLengthSystem.IsGrAlong c.toDegen Φ.b b')
include hc
theorem Pl_box_eq_fiber (v : Vec p) : CenteredGradedFiber Φ c b' v ⊞₂ c.toDegen.fil Φ.b = c.toDegen.fil (Φ.H v) :=
  hc.opp.symm.box_cancel (hc.keeps _).symm
theorem keeps_gradedDifference_self (v : Vec p) : Fil.Keeps (c.toDegen.fil Φ.b) b' (CenteredGradedFiber Φ c b' v) :=
  hc.opp.keeps_box (hc.keeps _) hc.opp.keeps_right
theorem inner_gr_Pl_eq_sub (z : M.F) (v : Vec p) :
    ip (c.toDegen.fil z) (CenteredGradedFiber Φ c b' v) = ip (c.toDegen.fil z) (c.toDegen.fil (Φ.H v)) - ip z Φ.b := by
  have h₁ := hc.opp.symm.inner_box_of_keeps (hc.keeps (Φ.H v)).symm (hc.keeps z).symm
  rw [hc.opp.inner_eq_neg_inner (hc.keeps z), hc.ip_eq] at h₁
  exact h₁
theorem inner_Pl_barycenter_eq_zero {v : Vec p} (hv : v ≠ 0) : ip (CenteredGradedFiber Φ c b' v) (c.toDegen.fil Φ.b) = 0 := by
  rw [coneInner_comm, inner_gr_Pl_eq_sub Φ hc, coneInner_comm, coneInner_self]
  exact sub_eq_zero.2 ((hc.ip_eq _).trans (inner_fiber_barycenter Φ hv))
theorem norm_gradedDifference_sq {v : Vec p} (hv : v ≠ 0) : nrm (CenteredGradedFiber Φ c b' v) ^ 2 = nrm Φ.H₀ ^ 2 - nrm Φ.b ^ 2 := by
  have h₁ := nrm_box_sq (CenteredGradedFiber Φ c b' v) (c.toDegen.fil Φ.b)
  rw [Pl_box_eq_fiber Φ hc, inner_Pl_barycenter_eq_zero Φ hc hv, degen_nrm, degen_nrm, nrm_H Φ hv] at h₁
  linarith
theorem mean_gradedDifference : (CenteredGradedFiber Φ c b' (e p 0)).mean = 0 := by
  have h₁ := Fil.mean_box (CenteredGradedFiber Φ c b' (e p 0)) (c.toDegen.fil Φ.b)
  rw [Pl_box_eq_fiber Φ hc, degen_mean, degen_mean, mean_b] at h₁
  linarith
theorem inner_gradedDifference_nonpos_of_swap_fixed (hb' : ∀ g, a'.fil g b' = b') {ξ : N.F} (hξ : ∀ᶠ n in atTop, a'.fil (finitarySwap p 0 n) ξ = ξ) :
    ip (CenteredGradedFiber Φ c b' (e p 0)) ξ ≤ 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hξ
  obtain ⟨ex, htb⟩ := Φ.exch.tailBarycenter_comp_embedding (addRightEmbedding m)
  have hc' : FiniteLengthSystem.IsGrAlong c.toDegen (tb ((fun n => Φ.H (e p n)) ∘ addRightEmbedding m)) b' := by rwa [htb]
  have bound := fun n => (ex.norm_iteratedBox_gr_sq_le hc' n).trans_eq (mul_comm _ _)
  refine nonpos_of_norm_partialSum_sq_le (ξ := ξ) bound fun i => ?_
  rw [← inner_act_act a' (finitarySwap p 0 (i + m)), hm _ (Nat.le_add_left m i), fil_Pl_eq Φ hb' _ (e_ne_zero 0), finitarySwap_basis,
    Equiv.swap_apply_left]
  rfl
theorem inner_Pl_nonpos (hb' : ∀ g, a'.fil g b' = b') : ip (CenteredGradedFiber Φ c b' (e p 0)) (CenteredGradedFiber Φ c b' (e p 1)) ≤ 0 := by
  refine inner_gradedDifference_nonpos_of_swap_fixed Φ hc hb' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [fil_Pl_eq Φ hb' _ (e_ne_zero 1), finitarySwap_basis, Equiv.swap_apply_of_ne_of_ne one_ne_zero hn.ne]
theorem keeps_gradedDifference_and_inner_eq {x x' : M.F} (ho : Fil.Opp x x') (hb : Fil.Keeps x x' Φ.b) {v : Vec p}
    (hH : Fil.Keeps x x' (Φ.H v)) : Fil.Keeps (c.toDegen.fil x) (c.toDegen.fil x') (CenteredGradedFiber Φ c b' v) ∧
      ip (CenteredGradedFiber Φ c b' v) (c.toDegen.fil x) = ip (Φ.H v) x - ip Φ.b x := by
  obtain ⟨o, -, k⟩ := grAlong_opp hc ho hb
  obtain ⟨k', e, -⟩ := degen_keeps c.toDegen o hH
  refine ⟨o.keeps_box k' k, ?_⟩
  rw [coneInner_comm, inner_gr_Pl_eq_sub Φ hc, coneInner_comm, coneInner_comm x]
  exact congrArg (· - _) e

theorem sR_labels_le [IsAlgClosed K] (hM : M.mass = 1) (hl : X.KeepsAt 0 Φ.H₀) (t : ℝ≥0) :
    sR (fun s => Φ.H (vecAt s) ⊞₂ t • X.h 0) ^ 2 ≤ sR (fun s => CenteredGradedFiber Φ c b' (vecAt s)) ^ 2 +
      (p + 1) ^ 2 * (nrm Φ.b ^ 2 + t ^ 2 * nrm (X.f 0) ^ 2 - 2 * t * ip Φ.b (X.f 0)) := by
  have l := (opp_at X 0).symm
  have lb := (keeps_b_zero Φ hl).symm
  have lH := fun s : OnePoint (ZMod p) => (keeps_H_zero Φ hl (vecAt_ne_zero s)).symm
  obtain ⟨o, kb, kb'⟩ := grAlong_opp hc l lb
  have kP := fun s => keeps_gradedDifference_and_inner_eq Φ hc l lb (lH s)
  have ot := o.smul t
  have label : ∀ s, c.toDegen.fil (Φ.H (vecAt s) ⊞₂ t • X.h 0) =
      CenteredGradedFiber Φ c b' (vecAt s) ⊞₂ (c.toDegen.fil Φ.b ⊞₂ t • c.toDegen.fil (X.h 0)) := fun s => by
    rw [← ot.box_assoc (o.smul_keeps (kP s).1 t) (o.smul_keeps kb t), Pl_box_eq_fiber Φ hc, degen_box,
      degen_smul]
    rw [degen_smul, coneInner_smul_right, coneInner_smul_right, (degen_keeps c.toDegen o (lH s)).2.1]
  have orth : ∀ s, ip (CenteredGradedFiber Φ c b' (vecAt s)) (c.toDegen.fil Φ.b ⊞₂ t • c.toDegen.fil (X.h 0)) = 0 := fun s => by
    have h₁ : ip Φ.H₀ (X.h 0) = ip Φ.b (X.h 0) := by
      rw [l.symm.inner_eq_neg_inner hl, l.symm.inner_eq_neg_inner lb.symm, inner_barycenter_f_zero Φ hl]
    rw [o.inner_box_smul_of_keeps kb (kP s).1 t, inner_Pl_barycenter_eq_zero Φ hc (vecAt_ne_zero s), (kP s).2,
      inner_fiber_eq_of_fixed Φ (sh_h_zero X) (vecAt_ne_zero s), h₁, sub_self, mul_zero, add_zero]
  have level : nrm (c.toDegen.fil Φ.b ⊞₂ t • c.toDegen.fil (X.h 0)) ^ 2 =
      nrm Φ.b ^ 2 + t ^ 2 * nrm (X.f 0) ^ 2 - 2 * t * ip Φ.b (X.f 0) := by
    rw [nrm_box_sq, nrm_smul, coneInner_smul_right, degen_nrm, degen_nrm, l.symm.nrm_eq,
      (degen_keeps c.toDegen o lb).2.1, l.symm.inner_eq_neg_inner lb.symm]
    ring
  have split := sR_sq_box_level ((degen_mass c.toDegen).trans hM) (fun s => CenteredGradedFiber Φ c b' (vecAt s))
    (ot.box hc.opp (o.smul_keeps kb t) (o.smul_keeps kb' t))
    (fun s => ot.box_keeps hc.opp (o.smul_keeps kb t) (o.smul_keeps kb' t) (o.smul_keeps (kP s).1 t)
      (keeps_gradedDifference_self Φ hc _)) (Finset.sum_eq_zero fun s _ => orth s)
  have up := sR_le_degen hM c.toDegen fun s => Φ.H (vecAt s) ⊞₂ t • X.h 0
  rw [← level]
  refine (pow_le_pow_left₀ (nrm_nonneg _) up 2).trans_eq (Eq.trans ?_ split)
  exact congrArg (fun z => sR z ^ 2) (funext label)

end AbcFoundations.JetTheory.FlatFamily
