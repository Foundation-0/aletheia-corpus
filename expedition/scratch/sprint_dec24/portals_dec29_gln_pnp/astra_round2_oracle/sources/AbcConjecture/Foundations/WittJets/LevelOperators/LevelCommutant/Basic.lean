module

public import AbcConjecture.Foundations.WittJets.LevelOperators.ProductFormula
public import AbcConjecture.Foundations.WittJets.LevelOperators.GeneralLinear

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory

section Com
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def CommutesWithLevel (N : Lvl M) (e : ValuePreservingAut (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.mapEnd (N.fn f)) = (e.1 S).mapEnd (N.fn f)

namespace CommutesWithLevel
variable {N : Lvl M} {e e' : ValuePreservingAut (M.Sub Unit)}
theorem one : CommutesWithLevel N 1 := fun _ _ => rfl
theorem mul (h : CommutesWithLevel N e) (h' : CommutesWithLevel N e') : CommutesWithLevel N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).mapEnd _
  rw [h', h]
theorem prod {l : List (ValuePreservingAut (M.Sub Unit))} (h : ∀ e ∈ l, CommutesWithLevel N e) : CommutesWithLevel N l.prod :=
  List.prod_induction _ (fun _ _ => mul) one h
theorem unit {u : (End M)ˣ} (h : N.CommutesWithLevel₂ u.1) : CommutesWithLevel N (ofUnit u) := fun f S => by
  change (S.mapEnd _).mapEnd u.1 = (S.mapEnd u.1).mapEnd _
  rw [← PP.Sub.mapEnd_mul, ← PP.Sub.mapEnd_mul, (h f).eq]
theorem shifts (h : CommutesWithLevel N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : Shifts (N.fn f) x y c) :
    Shifts (N.fn f) (e • x) (e • y) c := fun a => by
  rw [ValuePreservingAut.smul_step, ValuePreservingAut.smul_step, ← h]
  exact e.1.monotone (s a)
theorem mul_tor (h : CommutesWithLevel N e) (p D : ℕ) (t : Kˣ) : e * ofUnit (N.tor p D t) = ofUnit (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end CommutesWithLevel

theorem FamilyLevelFixedProperty.smul_of_commutesWithLevel {N : Lvl M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : FamilyLevelFixedProperty N p y) {e : ℕ → ι → ValuePreservingAut (M.Sub Unit)}
    (he : ∀ D i, CommutesWithLevel N (e D i)) : FamilyLevelFixedProperty N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).shifts (hD i f hf hp)⟩
end Com

section Shear
variable {p m : ℕ}
theorem grMap_shear_of_weight_eq {k : ℕ →₀ ℤ} {a : ℕ} {u : AA p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    GrMap (basisShear a u) k k := grMap_basisShear (mem_weightSpace₂.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem shear_mul_shear_zero {a : ℕ} (ha : a ≠ 0) {w : AA p m} (hw : w 0 = 0) (u : AA p m) :
    basisShear a w * basisShear 0 u = basisShear 0 (u + u a • w.erase a) * basisShear a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (basisShear a w).1 ((basisShear 0 u).1 v) = (basisShear 0 _).1 ((basisShear a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [basisShear_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem isAdmissibleModule_span (v : AA p m) : IsAdmissibleModule (sp v) := Or.inl (Submodule.fg_span_singleton v)
theorem homog_span_basis (k : ℕ →₀ ℤ) (a : ℕ) : Homog k (sp (eA a : AA p m)) :=
  homog_of_le (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end Shear

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

namespace ExactModuleSystem
theorem commutesWithLevel_of_fixed {g : FinitaryGLZModPow p m} {N : Lvl Ω} (h : X.mvL g N = N) : CommutesWithLevel N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).mapEnd _
  rw [app_mapEnd, N.homEnd_fn (X.act.keepsLg g)]
  exact congrArg (fun N' : Lvl Ω => PP.Sub.mapEnd (N'.fn f) _) h
theorem commutesWithLevel_gamma {k : ℕ →₀ ℤ} {a : ℕ} {u : AA p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : Kb p) :
    CommutesWithLevel (X.wl k) (X.gam a u D t) := by
  unfold gam
  split_ifs with ht
  · exact CommutesWithLevel.one
  · have hc : (X.wl k).CommutesWithLevel₂ ((X.nl a).tor p D (Units.mk0 t ht)).1 := X.weightLevel_commute _ _ _
    exact ((CommutesWithLevel.unit hc.inv).mul (X.commutesWithLevel_of_fixed (X.moveLevel_weightLevel (grMap_shear_of_weight_eq h)))).mul (CommutesWithLevel.unit hc)
theorem commutesWithLevel_gf_of_weight_eq {k : ℕ →₀ ℤ} {𝔴 : WittWord p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    CommutesWithLevel (X.wl k) (X.gf 𝔴 D i) := by
  refine CommutesWithLevel.prod fun e he => ?_
  simp only [WittWord.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.commutesWithLevel_gamma (h x hx) D _
theorem tor_zeta (k : ℕ →₀ ℤ) (a D : ℕ) (t : (Kb p)ˣ) :
    ofUnit ((X.wl k).tor p D t) • X.ζ (sp (eA a)) = X.ζ (sp (eA a)) :=
  unit_smul_eq fun c => Lvl.stab_fn (X.weightedLevel_keeps_zeta_of_homog (isAdmissibleModule_span _) (homog_span_basis k a) c) _

theorem gf_cons_eq_gam_mul (x : AA p m × (ι → Kb p)) (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) :
    X.gf (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) * X.gf 𝔴 D i := by simp [gf, gw, WittWord.at]
theorem gf_nil_eq_one (D : ℕ) (i : ι) : X.gf ([] : WittWord p m ι) D i = 1 := rfl
theorem wordPoint_eq (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) : X.pf 𝔴 D i = X.gf 𝔴 D i • X.ζ (sp (eA 0)) := rfl
theorem wordPoint_cons (x : AA p m × (ι → Kb p)) (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) :
    X.pf (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) • X.pf 𝔴 D i := by rw [wordPoint_eq, gf_cons_eq_gam_mul, mul_smul, wordPoint_eq]
theorem torus_conj_wordElement (𝔴 : WittWord p m ι) (r : ι → (Kb p)ˣ) (D : ℕ) (i : ι) :
    ofUnit ((X.nl 0).tor p D (r i))⁻¹ * X.gf 𝔴 D i * ofUnit ((X.nl 0).tor p D (r i)) =
      X.gf (𝔴.map fun x => (x.1, (fun i => (r i : Kb p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [gf_nil_eq_one]
  | cons x 𝔴 ih =>
    rw [List.map_cons, gf_cons_eq_gam_mul, gf_cons_eq_gam_mul, ← ih]
    simp only [Pi.mul_apply]
    rw [← tor_gam, map_inv]
    group
theorem shear_mul_gam_eq_gam_mul_shear {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : AA p m) (D : ℕ) (t : Kb p) :
    X.a (basisShear a (eA b)) * X.gam 0 u D t = X.gam 0 (u + u a • eA b) D t * X.a (basisShear a (eA b)) := by
  unfold gam
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : CommutesWithLevel (X.nl 0) (X.a (basisShear a (eA b))) := X.commutesWithLevel_of_fixed (X.moveLevel_weightLevel (grMap_shear_of_weight_eq fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (basisShear a (eA b))) (ofUnit ((X.nl 0).tor p D (Units.mk0 t ht))) := hc.mul_tor p D _
  have h₂ := congrArg X.a (shear_mul_shear_zero ha (w := eA b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem shear_word_product_formula {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → Kb p) (𝔴 : WittWord p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (basisShear a (eA b))) • X.pf 𝔴 D i =
      X.pf (𝔴.flatMap fun x => [x, (x.1 a • eA b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, wordProduct_nil]
    split_ifs
    · exact one_smul _ _
    · rw [X.a_zeta _ (isAdmissibleModule_span _), map_span_singleton₂, basisShear_apply, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, wordPoint_cons, wordPoint_cons, wordPoint_cons, ← ih]
    by_cases hs : s i = 0
    · simp [hs, gam_zero]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.shear_mul_gam_eq_gam_mul_shear ha hb hab, gam_add, mul_assoc]
end ExactModuleSystem

end AbcFoundations.WittJets
