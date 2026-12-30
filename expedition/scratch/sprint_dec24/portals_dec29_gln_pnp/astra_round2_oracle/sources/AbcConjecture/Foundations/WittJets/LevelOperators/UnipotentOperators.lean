module

public import AbcConjecture.Foundations.WittJets.Definitions.WittAction
import AbcConjecture.Foundations.WittJets.LevelOperators.GradedSeries.PowerSeries

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → Lvl M) (D : ℕ)

def uw (w : ZMod (p ^ n)) : (End M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def torusConjUnipotent (w : ZMod (p ^ n)) (τ : K) : (End M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * uw L D w * (L 0).tor p D (Units.mk0 τ h)
def mkU (ξ : WittVector p K) : (End M)ˣ :=
  (List.ofFn fun j : Fin n => torusConjUnipotent L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem torusConjUnipotent_zero (w : ZMod (p ^ n)) : torusConjUnipotent L D w 0 = 1 := dite_eq_left rfl

theorem map_torusConjUnipotent {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (homEnd Φ).toMonoidHom (torusConjUnipotent L D w τ) = torusConjUnipotent (fun z => (L z).map h) D w τ := by
  unfold torusConjUnipotent uw
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, Lvl.map_tor _ h]

private def overPlane : Subalgebra K (End M) where
  carrier := {x | (∀ φ, (∀ z, (L z).CommutesWithLevel₂ φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).KeepsSub T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one T).smul a⟩

private theorem fn_mem (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).fn f ∈ overPlane L :=
  ⟨fun _ h => (h z f).symm, fun _ h => Lvl.stab_fn (h z) f⟩

private theorem mem_of_blocks {G : IntGrading M} (hπ : ∀ a, G.π a ∈ overPlane L) (x : End M)
    (h : ∀ a b, G.π a * x * G.π b ∈ overPlane L) : x ∈ overPlane L := by
  refine ⟨fun φ hφ => LoweringGroup.ext_blocks G fun a b => ?_, fun T hT => G.stab_of_blocks' fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem exists_series_torusConjUnipotent (hL : ∀ z, (L z).dn = (L 0).dn) : ∃ G : IntGrading M, (∀ i, G.π i = (L 0).pr p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, GradedSeries.Ser G (overPlane L) (fun τ => (torusConjUnipotent L D w (τ j)).1) c) ∧
      ∃ c, GradedSeries.Ser G (overPlane L) (fun τ => (torusConjUnipotent L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).exists_intGrading hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, fn', -, lt'⟩ := (L (w * 2⁻¹)).exists_intGrading hp D
  have same : ∀ i, G'.lt i = G.lt i := fun i => by rw [lt, lt', hL]
  have hπ : ∀ a, G.π a ∈ overPlane L := fun a => π a ▸ fn_mem L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.fn fun i => (t : K) ^ i := fun t => (fn _).symm
  have ser : ∀ (u : (End M)ˣ) (f : K → (End M)ˣ), u.1 ∈ overPlane L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, GradedSeries.Ser G (overPlane L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine GradedSeries.exists_ser_oneVar (f := fun t => (f t).1) (mem_of_blocks L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact GradedSeries.one_block up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact GradedSeries.conj_block up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have ss : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have tor₀ : ((L 0).tor p D (-1)).1 = G.fn s := by simp only [tor, s]
  have tor₁ : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.fn s := by
    simp only [Lvl.tor_val, fn', s]
  have val : (uw L D w).1 = G'.fn s * G.fn s := by rw [uw, Units.val_mul, tor₀, tor₁]
  have val' : (uw L D w)⁻¹.1 = G.fn s * G'.fn s := by
    rw [uw, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor₀, tor₁]
  have mem₀ : G.fn s ∈ overPlane L := fn s ▸ fn_mem L 0 _
  have mem₁ : G'.fn s ∈ overPlane L := fn' s ▸ fn_mem L _ _
  have block : ∀ a b, G.π a * (uw L D w).1 * G.π b = s b • (G.π a * G'.fn s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.fn s), G.fn_mul_π, mul_smul_comm]
  have block' : ∀ a b, G.π a * (uw L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.fn s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.π_mul_fn, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine ser (uw L D w) (torusConjUnipotent L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (torusConjUnipotent_zero L D w)
      fun t ht => dite_eq_right ht
    · rw [block, GradedSeries.fn_up same s h, _root_.smul_zero]
    · rw [block, GradedSeries.fn_diag same, smul_smul, ss, one_smul]
  · refine ser (uw L D w)⁻¹ (fun t => (torusConjUnipotent L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [torusConjUnipotent_zero, inv_one]) fun t ht => ?_
    · rw [block', GradedSeries.fn_up same s h, _root_.smul_zero]
    · rw [block', GradedSeries.fn_diag same, smul_smul, ss, one_smul]
    · rw [torusConjUnipotent, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem graded_of_ser {N : Lvl M} {G : IntGrading M} (π : ∀ i, G.π i = N.pr p D i) {A : Subalgebra K (End M)}
    {F : (Fin n → K) → End M} {c : MvPowerSeries (Fin n) (End M)} (h : GradedSeries.Ser G A F c)
    {f : WittVector p K → End M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    Graded N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, GradedSeries.hom, Finset.sum_mul, smul_mul_assoc, wittMonomial] using h.poly _ a k

theorem wittUnipotent_zero : mkU L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), torusConjUnipotent_zero]
set_option linter.unusedSectionVars false in
theorem wittUnipotent_congr {ξ ξ' : WittVector p K} (h : ∀ j < n, ξ.coeff j = ξ'.coeff j) : mkU L D ξ = mkU L D ξ' :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem map_wittUnipotent {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (ξ : WittVector p K) :
    Units.map (homEnd Φ).toMonoidHom (mkU L D ξ) = mkU (fun z => (L z).map h) D ξ := by
  rw [mkU, mkU, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_torusConjUnipotent L D h _ _)
theorem exists_co (hL : ∀ z, (L z).dn = (L 0).dn) : ∃ co co' : (Fin n →₀ ℕ) → End M,
    Graded (L 0) D (fun ξ => (mkU L D ξ).1) co ∧ Graded (L 0) D (fun ξ => (mkU L D ξ)⁻¹.1) co' ∧
    (∀ φ, (∀ z, (L z).CommutesWithLevel₂ φ) → (∀ ξ, Commute φ (mkU L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (co' I)) ∧
    ∀ T, (∀ z, (L z).KeepsSub T) →
      (∀ ξ, Stab (mkU L D ξ).1 T ∧ Stab (mkU L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (co' I) T := by
  obtain ⟨G, π, ser⟩ := exists_series_torusConjUnipotent L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (torusConjUnipotent L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (torusConjUnipotent L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := GradedSeries.exists_ser_prod (G := G) (A := overPlane L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (ser _ j).1
  obtain ⟨c', hc'⟩ := GradedSeries.exists_ser_prod (G := G) (A := overPlane L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (ser _ j).2
  have val : ∀ ξ, (mkU L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [mkU, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (mkU L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [mkU, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, graded_of_ser D π hc val, graded_of_ser D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end AbcFoundations.WittJets
