import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace FarWordMove

variable {p m : ℕ} [Fact p.Prime]

open Classical in
def psiOf {M : FiniteLengthSystem.{0} (Kb p)} (L : AA p m → Lvl M) (D : ℕ) : AA p m → List (AA p m × Kb p) → (End M)ˣ
  | _, [] => 1
  | v, l :: u => if h : l.2 = 0 then psiOf L D v u else
      ((L v).tor p D (Units.mk0 _ h))⁻¹ * (L (v + l.1)).tor p D (Units.mk0 _ h) * psiOf L D (v + l.1) u

variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

theorem psi_eq (D : ℕ) (v : AA p m) (u : List (AA p m × Kb p)) : X.psi D v u = psiOf X.lv D v u := by
  induction u generalizing v with
  | nil => rfl
  | cons l u ih => simp only [ExactModuleSystem.psi, psiOf, ih]

theorem map_psiOf {M M' : FiniteLengthSystem.{0} (Kb p)} {Φ : M.toPP.Hom M'.toPP} (hΦ : FiniteLengthSystem.PreservesLength Φ) (L : AA p m → Lvl M)
    (D : ℕ) (v : AA p m) (u : List (AA p m × Kb p)) :
    Units.map (homEnd Φ).toMonoidHom (psiOf L D v u) = psiOf (fun w => Lvl.map hΦ (L w)) D v u := by
  induction u generalizing v with
  | nil => exact map_one _
  | cons l u ih =>
    simp only [psiOf]
    split_ifs
    · exact ih v
    · rw [map_mul, map_mul, map_inv, Lvl.map_tor, Lvl.map_tor, ih]

theorem psiOf_move {M : FiniteLengthSystem.{0} (Kb p)} (L L' : AA p m → Lvl M) (g : FinitaryGLZModPow p m) (P : AddSubmonoid (AA p m))
    (hL : ∀ w ∈ P, L w = L' (g.1 w)) (D : ℕ) (u : List (AA p m × Kb p)) (hu : ∀ l ∈ u, l.1 ∈ P) :
    ∀ v ∈ P, psiOf L D v u = psiOf L' D (g.1 v) (u.map fun l => (g.1 l.1, l.2)) := by
  induction u with
  | nil => intro v _; rfl
  | cons l u ih =>
    intro v hv
    have ih := ih fun l hl => hu l (List.mem_cons_of_mem _ hl)
    have hl := add_mem hv (hu l List.mem_cons_self)
    simp only [List.map_cons, psiOf]
    split_ifs
    · exact ih v hv
    · rw [hL v hv, hL _ hl, ih _ hl, map_add]

theorem tot_move (g : FinitaryGLZModPow p m) (u : List (AA p m × Kb p)) : tot (u.map fun l => (g.1 l.1, l.2)) = g.1 (tot u) := by
  rw [tot, tot, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

theorem tot_mem {P : AddSubmonoid (AA p m)} {u : List (AA p m × Kb p)} (h : ∀ l ∈ u, l.1 ∈ P) : tot u ∈ P := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

theorem wordPoint_eq_toriProd_smul (D : ℕ) (u : List (AA p m × Kb p)) : X.pw D u = ofUnit (X.psi D 0 u) • (X.lv (tot u)).up := by
  have h := X.shear_smul_pw_eq_psi_smul_lv_up D 0 u
  rwa [basisShear_zero, map_one, one_smul, zero_add] at h

theorem filtrationMap_wordPoint {M : FiniteLengthSystem.{0} (Kb p)} {Φ : Ω.toPP.Hom M.toPP} (hΦ : FiniteLengthSystem.PreservesLength Φ) (D : ℕ)
    (u : List (AA p m × Kb p)) :
    homFiltration hΦ (X.pw D u) = ofUnit (psiOf (fun w => Lvl.map hΦ (X.lv w)) D 0 u) • (Lvl.map hΦ (X.lv (tot u))).up := by
  rw [wordPoint_eq_toriProd_smul, homFiltration_unit_smul, psi_eq, map_psiOf]
  rfl

theorem filtrationMap_action_smul {M : FiniteLengthSystem.{0} (Kb p)} {Φ : Ω.toPP.Hom M.toPP} (hΦ : FiniteLengthSystem.PreservesLength Φ) (g : FinitaryGLZModPow p m) (x : Ω.F) :
    homFiltration hΦ (X.a g • x) = homFiltration ((X.act.keepsLg g).comp hΦ) x :=
  Fil.ext (funext fun _ => rfl)

theorem filtrationMap_comp {M M' M'' : FiniteLengthSystem.{0} (Kb p)} {Φ : M.toPP.Hom M'.toPP} {Ψ : M'.toPP.Hom M''.toPP}
    (hΦ : FiniteLengthSystem.PreservesLength Φ) (hΨ : FiniteLengthSystem.PreservesLength Ψ) (x : M.F) : homFiltration (hΦ.comp hΨ) x = homFiltration hΨ (homFiltration hΦ x) :=
  Fil.ext (funext fun _ => rfl)

omit [Fact p.Prime] in
theorem swap_fix {s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) {w : AA p m} (h0 : w 0 = 0) (hi : w i = 0) :
    s.1 w = w := by
  conv_lhs => rw [← Finsupp.sum_single w]
  conv_rhs => rw [← Finsupp.sum_single w]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hw := Finsupp.mem_support_iff.1 hl
  have hl0 : l ≠ 0 := by rintro rfl; exact hw h0
  have hli : l ≠ i := by rintro rfl; exact hw hi
  have e := hs l
  rw [Equiv.swap_apply_of_ne_of_ne hl0 hli] at e
  rw [← Finsupp.smul_single_one, map_smul]
  exact congrArg _ e

theorem mv_hyp_swap {s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) : mv s (hyp 1 0) = hyp 1 i := by
  rw [mv_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, (hs l).symm⟩
    exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_right 0 i)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun e => hl ?_, ?_⟩
    · exact (Equiv.swap_apply_eq_iff.1 e).trans (Equiv.swap_apply_left 0 i)
    · change s.1 (eA _) = eA l
      rw [hs, Equiv.swap_apply_self]

theorem swap_image {M : FiniteLengthSystem.{0} (Kb p)} {φ : Ω.toPP.Hom M.toPP} (hφ : FiniteLengthSystem.PreservesLength φ) (z : Sm p m → M.F)
    (hz : ∀ N, IsAdmissibleModule N → homFiltration hφ (X.ζ N) = z N) {s : FinitaryGLZModPow p m} {i : ℕ} (hs : IsSwap s i) {w : AA p m}
    (h0 : w 0 = 0) (hi : w i = 0) :
    homFiltration ((X.act.keepsLg s).comp hφ) (X.lv w).up = z (sp (eA i + w)) ∧
      homFiltration ((X.act.keepsLg s).comp hφ) (X.lv w).dn = z (hyp 1 i) := by
  constructor
  · change homFiltration _ (X.ζ (sp (eA 0 + w.erase 0))) = _
    rw [← filtrationMap_action_smul, X.a_zeta s (.inl (Submodule.fg_span_singleton _)), mv_span, Set.image_singleton, map_add,
      Finsupp.erase_of_notMem_support (by simpa using h0), swap_fix hs h0 hi, hs, Equiv.swap_apply_left]
    exact hz _ (.inl (Submodule.fg_span_singleton _))
  · change homFiltration _ (X.ζ (hyp 1 0)) = _
    rw [← filtrationMap_action_smul, X.a_zeta s (.inr (CoordinateModules.cof_hyp_one 0)), mv_hyp_swap hs]
    exact hz _ (.inr (CoordinateModules.cof_hyp_one i))

omit [Fact p.Prime] in
theorem linearForm_add₂ (ι : ℕ ↪ ℕ) (a b : AA p m) : fm ι (a + b) = fm ι a + fm ι b := by
  funext ω
  simp [fm, JetTheory.form, Finsupp.sum_add_index', add_mul]

def moveSet (h : GG) (g : FinitaryGLZModPow p m) (ι : ℕ ↪ ℕ) (i : ℕ) : AddSubmonoid (AA p m) where
  carrier := {w | w 0 = 0 ∧ w i = 0 ∧ g.1 w 0 = 0 ∧ g.1 w i = 0 ∧ variableMap₂ h (fm ι w) = fm ι (g.1 w)}
  add_mem' := by
    rintro a b ⟨a0, ai, ga0, gai, ha⟩ ⟨b0, bi, gb0, gbi, hb⟩
    refine ⟨by simp [a0, b0], by simp [ai, bi], by simp [ga0, gb0], by simp [gai, gbi], ?_⟩
    rw [map_add, linearForm_add₂, linearForm_add₂, ← ha, ← hb]
    rfl
  zero_mem' := by
    refine ⟨rfl, rfl, by simp, by simp, ?_⟩
    simp only [map_zero]
    funext ω
    simp [fm, JetTheory.form]

end FarWordMove

open FarWordMove in
theorem farWordMove : FarWordMove := by
  intro hHZ hMLM p _ _ W _ D S U lam m hU hUI hOk ι Ω κ X φ hφ hlink h g s i E u hs hi0 hu hei hfix
  let K := (X.act.keepsLg s).comp hφ
  have hu' : ∀ l ∈ u, l.1 ∈ moveSet h g ι i := hu
  have hL : ∀ w ∈ moveSet h g ι i, Lvl.map (K.comp (W.act_length h)) (X.lv w) = Lvl.map K (X.lv (g.1 w)) := by
    rintro w ⟨h0, hi, hg0, hgi, hv⟩
    obtain ⟨up, dn⟩ := swap_image X hφ _ hlink hs h0 hi
    obtain ⟨up', dn'⟩ := swap_image X hφ _ hlink hs hg0 hgi
    refine Lvl.ext ?_ ?_
    · change homFiltration (K.comp (W.act_length h)) (X.lv w).up = homFiltration K (X.lv (g.1 w)).up
      rw [filtrationMap_comp K (W.act_length h), up, up']
      have e := hMLM p W D S U lam m hU hUI hOk ι h (eA i + w) (eA i + g.1 w) (m + 1)
        (isUnimodularVector_of_coord_eq_one (l := i) (by simp [hi])) (isUnimodularVector_of_coord_eq_one (l := i) (by simp [hgi])) le_rfl
        (by rw [linearForm_add₂, linearForm_add₂, ← hv]; exact congrArg (· + variableMap₂ h (fm ι w)) hei)
      rwa [line_top, line_top] at e
    · change homFiltration (K.comp (W.act_length h)) (X.lv w).dn = homFiltration K (X.lv (g.1 w)).dn
      rw [filtrationMap_comp K (W.act_length h), dn, dn']
      exact hfix _ (hHZ p W D S U lam m ι i hU hUI hOk).2
  rw [filtrationMap_action_smul, filtrationMap_action_smul, show h • homFiltration K (X.pw E u) = homFiltration (K.comp (W.act_length h)) (X.pw E u) from
    Fil.ext (funext fun _ => rfl), filtrationMap_wordPoint, filtrationMap_wordPoint, psiOf_move _ (fun w => Lvl.map K (X.lv w)) g _ hL E u hu' 0
    (zero_mem _), map_zero,
    tot_move, hL _ (tot_mem hu')]

end AbcNumberFields.DegreeFree.Continued.Line
