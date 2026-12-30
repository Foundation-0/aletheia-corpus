module

public import AbcConjecture.Foundations.WittJets.LevelOperators.ProductFormula
public import AbcConjecture.Foundations.WittJets.LevelOperators.InitialParts
import AbcConjecture.Foundations.WittJets.ExactJets.Submodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ}

theorem mv_shr_hyp [Fact p.Prime] (a : ℕ) (u : AA p m) : mv (basisShear a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : FinitaryGLZModPow p m) a, (basisShear a u).1 v = v := fun v hv => by
    rw [basisShear_apply, mem_hyp.1 hv, zero_smul, add_zero]
  refine le_antisymm ?_ fun v hv => ⟨v, hv, fix v hv⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (fix v hv).symm ▸ hv

theorem shear_eA_eq_add_erase (a : ℕ) (u : AA p m) : (basisShear a u).1 (eA a) = eA a + u.erase a := by
  rw [basisShear_apply, Finsupp.single_eq_same, one_smul]

theorem shear_erase_eq_shear (a : ℕ) (u : AA p m) : basisShear a (u.erase a) = basisShear a u := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [basisShear_apply, basisShear_apply, Finsupp.erase_idem]

structure IsPrj (π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m) : Prop where
  idem : ∀ v, π (π v) = π v
  far : ∀ᶠ l in atTop, π (eA l) = eA l
  centre : π (eA 0) = eA 0
  coord : ∀ v, π v 0 = v 0

namespace IsPrj
variable {π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} (h : IsPrj π)
include h

theorem sub_mem_ker (v : AA p m) : v - π v ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, h.idem, sub_self]

theorem isCompl : IsCompl (LinearMap.ker π) (LinearMap.range π) := by
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rintro _ hv ⟨w, rfl⟩
    rw [← h.idem w]; exact hv
  · exact Submodule.mem_sup.2 ⟨_, h.sub_mem_ker v, _, ⟨v, rfl⟩, sub_add_cancel _ _⟩

theorem cof_range : Cof (LinearMap.range π) := h.far.mono fun _ hl => ⟨_, hl⟩

theorem fg_ker : (LinearMap.ker π).FG := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 h.far
  refine Submodule.fg_def.2 ⟨(fun l => eA l - π (eA l)) '' Set.Iio d, (Set.finite_Iio d).image _, ?_⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨l, -, rfl⟩
    exact h.sub_mem_ker _
  have key : ∀ v, v - π v ∈ Submodule.span (ZMod (p ^ (m + 1))) ((fun l => eA l - π (eA l)) '' Set.Iio d) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, add_sub_add_comm]; exact add_mem hv hw
    | single l c =>
      rw [← Finsupp.smul_single_one, π.map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rcases lt_or_ge l d with hl | hl
      · exact Submodule.subset_span ⟨l, hl, rfl⟩
      · rw [hd l hl, sub_self]; exact zero_mem _
  simpa [LinearMap.mem_ker.1 hv] using key v

theorem ker_coord {v : AA p m} (hv : v ∈ LinearMap.ker π) : v 0 = 0 := by
  rw [← h.coord v, LinearMap.mem_ker.1 hv, Finsupp.zero_apply]

theorem map_line (v : AA p m) : π (eA 0 + v.erase 0) = eA 0 + (π v).erase 0 := by
  have e : ∀ w : AA p m, w.erase 0 = w - w 0 • eA 0 := fun w => by
    rw [Finsupp.smul_single_one, eq_sub_iff_add_eq, Finsupp.erase_add_single]
  rw [e, e, map_add, map_sub, π.map_smul, h.centre, h.coord]

theorem span_sup_ker (x : AA p m) : sp x ⊔ LinearMap.ker π = sp (π x) ⊔ LinearMap.ker π := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, h.sub_mem_ker x, add_sub_cancel _ _⟩
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton_self _, _, neg_mem (h.sub_mem_ker x), by abel⟩

theorem disjoint_span_ker {x : AA p m} (hx : x 0 = 1) : Disjoint (sp x) (LinearMap.ker π) := by
  refine Submodule.disjoint_def.2 fun v hv hv' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  have hc : c = 0 := by simpa [hx] using h.ker_coord hv'
  rw [hc, zero_smul]
end IsPrj

theorem exists_nodup_indices_projection_eq_erase {β : Type} (𝔴 : List (AA p m × β)) :
    ∃ π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m, IsPrj π ∧ ∃ z : List ((AA p m × β) × ℕ),
      z.map Prod.fst = 𝔴 ∧ (z.map Prod.snd).Nodup ∧ ∀ q ∈ z, q.2 ≠ 0 ∧ π (eA q.2) = q.1.1.erase 0 := by
  classical
  obtain ⟨d, d0, hd⟩ : ∃ d, 0 < d ∧ ∀ l ∈ 𝔴, ∀ n, d ≤ n → l.1 n = 0 := by
    refine ⟨((𝔴.map Prod.fst).toFinset.biUnion Finsupp.support).sup id + 1, Nat.succ_pos _, fun l hl n hn => ?_⟩
    by_contra hne
    have : n ∈ (𝔴.map Prod.fst).toFinset.biUnion Finsupp.support :=
      Finset.mem_biUnion.2 ⟨l.1, List.mem_toFinset.2 (List.mem_map_of_mem hl), Finsupp.mem_support_iff.2 hne⟩
    exact absurd (Finset.le_sup (f := id) this) (not_le.2 hn)
  let f : ℕ → AA p m := fun n => if h : d ≤ n ∧ n - d < 𝔴.length then (𝔴[n - d]'h.2).1.erase 0 else eA n
  let π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m := Finsupp.linearCombination _ f
  have πe : ∀ n, π (eA n) = f n := fun n => by simp [π]
  have low : ∀ v : AA p m, (∀ n, d ≤ n → v n = 0) → π v = v := fun v hv => by
    conv_rhs => rw [← v.sum_single]
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    have : ¬ d ≤ n := fun e => Finsupp.mem_support_iff.1 hn (hv n e)
    simp [f, this]
  refine ⟨π, ⟨fun v => ?_, ?_, ?_, fun v => ?_⟩, 𝔴.zipIdx d, List.zipIdx_map_fst _ _, ?_, fun q hq => ?_⟩
  · refine LinearMap.congr_fun (f := π ∘ₗ π) (g := π) (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (π (eA n)) = π (eA n)
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · refine low _ fun k hk => ?_
      rw [πe]
      simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_ne (d0.trans_le hk).ne']
      exact hd _ (List.getElem_mem _) k hk
    · have : π (eA n) = eA n := by rw [πe]; exact dite_eq_right hn
      rw [this, this]
  · refine (eventually_ge_atTop (d + 𝔴.length)).mono fun n hn => ?_
    rw [πe]; exact dite_eq_right (by omega)
  · rw [πe]; exact dite_eq_right (by omega)
  · refine LinearMap.congr_fun (f := Finsupp.lapply 0 ∘ₗ π) (g := Finsupp.lapply 0)
      (Finsupp.lhom_ext' fun n => LinearMap.ext_ring ?_) v
    change π (eA n) 0 = eA n 0
    rw [πe]
    by_cases hn : d ≤ n ∧ n - d < 𝔴.length
    · simp only [f, dite_eq_left hn]
      rw [Finsupp.erase_same, Finsupp.single_eq_of_ne (by omega)]
    · simp only [f, dite_eq_right hn]
  · rw [List.zipIdx_map_snd]; exact List.nodup_range'
  · obtain ⟨h₁, h₂, h₃⟩ := List.mem_zipIdx (x := q.1) (i := q.2) hq
    refine ⟨by omega, ?_⟩
    rw [πe, h₃]; exact dite_eq_left ⟨h₁, by omega⟩

theorem exists_perm_map {α β : Type*} (f : α → β) {l l' : List β} (h : l.Perm l') :
    ∀ z : List α, z.map f = l → ∃ z', z.Perm z' ∧ z'.map f = l' := by
  induction h with
  | nil => exact fun z e => ⟨z, .refl _, e⟩
  | cons x _ ih =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨z', hz, rfl⟩ := ih z e₁
    exact ⟨a :: z', hz.cons a, rfl⟩
  | swap x y l =>
    intro z e
    obtain ⟨a, z, rfl, rfl, e₁⟩ := List.map_eq_cons_iff.1 e
    obtain ⟨b, z, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₁
    exact ⟨b :: a :: z, .swap _ _ _, rfl⟩
  | trans _ _ ih ih' =>
    intro z e
    obtain ⟨z', hz, e'⟩ := ih z e
    obtain ⟨z'', hz', e''⟩ := ih' z' e'
    exact ⟨z'', hz.trans hz', e''⟩

namespace Lvl
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {n : Lvl M} {u u₀ v v₀ : (End M)ˣ}
def InitialUnitTendsto (n : Lvl M) (u u₀ : (End M)ˣ) : Prop := n.Conv u.1 u₀.1 ∧ n.Conv u⁻¹.1 u₀⁻¹.1
theorem InitialUnitTendsto.one : n.InitialUnitTendsto 1 1 := ⟨Conv.one, Conv.one⟩
theorem InitialUnitTendsto.inv (h : n.InitialUnitTendsto u u₀) : n.InitialUnitTendsto u⁻¹ u₀⁻¹ := ⟨h.2, h.1⟩
theorem InitialUnitTendsto.mul (h : n.InitialUnitTendsto u u₀) (h' : n.InitialUnitTendsto v v₀) : n.InitialUnitTendsto (u * v) (u₀ * v₀) :=
  ⟨h.1.mul h'.1, by rw [mul_inv_rev, mul_inv_rev]; exact h'.2.mul h.2⟩
end Lvl

namespace ExactModuleSystem
variable [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

theorem mvL_shear_nl_zero (v : AA p m) : X.mvL (basisShear 0 v) (X.nl 0) = X.lv v := by
  rw [← X.level_zero_eq_nameLevel, X.moveLevel_level (mv_shr_hyp 0 v) (shear_eA_eq_add_erase 0 v), Finsupp.erase_zero, map_zero, add_zero]

theorem shear_smul_zeta_eq_lv_up (v : AA p m) : X.a (basisShear 0 v) • X.ζ (sp (eA 0)) = (X.lv v).up := by
  rw [X.a_zeta _ (.inl (Submodule.fg_span_singleton _)), mv_span, Set.image_singleton, shear_eA_eq_add_erase]; rfl

theorem gam_erase (a : ℕ) (u : AA p m) (D : ℕ) (t : Kb p) : X.gam a (u.erase a) D t = X.gam a u D t := by
  rw [gam, gam, shear_erase_eq_shear]

theorem pw_map_erase_zero (D : ℕ) (𝔴 : List (AA p m × Kb p)) : X.pw D (𝔴.map fun l => (l.1.erase 0, l.2)) = X.pw D 𝔴 := by
  simp only [pw, gw, List.map_map, Function.comp_def, gam_erase]

variable {π : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m} (h : IsPrj π)
def lvC : Lvl Ω := X.spl h.fg_ker h.cof_range h.isCompl

theorem initialStepsTendsto_up (v : AA p m) : (X.lvC h).InitialStepsTendsto (X.lv v).up (X.lv (π v)).up := by
  have one : ∀ w : AA p m, (eA 0 + w.erase 0 : AA p m) 0 = 1 := fun w => by simp
  have fg : ∀ x : AA p m, IsAdmissibleModule (sp x) := fun x => .inl (Submodule.fg_span_singleton _)
  change (X.lvC h).InitialStepsTendsto (X.ζ (sp _)) (X.ζ (sp _))
  refine .of_box (X.spl_keeps _ _ _ (fg _) ?_) ((X.law_line (one _)).trans (X.law_line (one _)).symm) ?_
  · refine le_antisymm (le_sup_of_le_right (le_inf le_rfl ?_)) (sup_le inf_le_left inf_le_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, h.map_line v⟩
  · change _ ⊞₂ X.ζ (LinearMap.ker π) = _ ⊞₂ X.ζ (LinearMap.ker π)
    rw [← X.zeta_sup (fg _) (.inl h.fg_ker) (h.disjoint_span_ker (one _)),
      ← X.zeta_sup (fg _) (.inl h.fg_ker) (h.disjoint_span_ker (one _)), h.span_sup_ker, h.map_line]

theorem initialStepsTendsto_down (v : AA p m) : (X.lvC h).InitialStepsTendsto (X.lv v).dn (X.lv (π v)).dn := by
  have le : LinearMap.ker π ≤ hyp 1 0 := fun w hw => mem_hyp.2 (h.ker_coord hw)
  refine .of_keeps (x := X.ζ (hyp 1 0)) (X.spl_keeps _ _ _ (.inr (cof_hyp 1 0)) ?_)
  rw [inf_eq_right.2 le, inf_comm, ← sup_inf_assoc_of_le _ le, h.isCompl.sup_eq_top, top_inf_eq]

theorem conv_fn (v : AA p m) (f : ℝ → Kb p) : (X.lvC h).Conv ((X.lv v).fn f) ((X.lv (π v)).fn f) := by
  have keeps : (X.lv v).Keeps (X.ζ (LinearMap.ker π)) :=
    X.lv_keeps_zeta_of_le_hyperplane v (.inl h.fg_ker) fun _ hw => mem_hyp.2 (h.ker_coord hw)
  exact Lvl.Conv.fn (m := X.lvC h) keeps (X.initialStepsTendsto_up h v) (X.initialStepsTendsto_down h v) f

theorem initialUnitTendsto_torus (v : AA p m) (D : ℕ) (t : (Kb p)ˣ) :
    (X.lvC h).InitialUnitTendsto ((X.lv v).tor p D t) ((X.lv (π v)).tor p D t) :=
  ⟨X.conv_fn h v _, by rw [← map_inv, ← map_inv]; exact X.conv_fn h v _⟩
end ExactModuleSystem

end AbcFoundations.WittJets
