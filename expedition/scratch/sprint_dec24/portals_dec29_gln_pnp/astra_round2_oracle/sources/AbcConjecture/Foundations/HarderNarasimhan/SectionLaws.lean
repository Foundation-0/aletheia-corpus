module

public import AbcConjecture.Foundations.HarderNarasimhan.Sections
import AbcConjecture.Foundations.HarderNarasimhan.SectionSpans.OneNode
import AbcConjecture.Foundations.HarderNarasimhan.SectionSpans.Spans

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

namespace Data
variable {k : ℕ} (D : Data M k)

private theorem chain_mono (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem Gam_eq_node (e : ℕ) :
    D.Gam e = ⨅ v, SectionSpans.node (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem two_mul_totalRange : 2 * D.RR = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem Gam_eq_jets (e : ℕ) : D.Gam e = ⨅ v, (filtrationLattice (D.z v) (D.R v)).comap (jetMat (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => SectionSpans.node_eq_jets (D.det v) (D.chain_mono v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem Gam_mul : Fam.Mul D.Gam := fun α β e => le_iInf fun v =>
  (PP.Sub.map_mono _ (iInf_le _ v)).trans (SectionSpans.node_mul (D.det v) (D.chain_mono v) α β e)

theorem Gam_comap {α β : K} (h : D.Off (β, -α)) (e : ℕ) : (D.Gam (e + 1)).comap (mulLin α β e) = D.Gam e := by
  rw [Gam_eq_node, Gam_eq_node, FiniteLengthSystem.comap_iInf]
  exact iInf_congr fun v => SectionSpans.node_comap (D.det v) (D.chain_mono v)
    (by simpa [lin, sub_eq_add_neg] using h.2 v) e

private theorem Gam_comap_pt {p : K × K} (hp : D.Off p) (e : ℕ) :
    (D.Gam (e + 1)).comap (mulLin p.2 (-p.1) e) = D.Gam e := by
  have h := D.Gam_comap (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : mulLin p.2 (-p.1) e = (-1 : K) • mulLin (-p.2) p.1 e := by
    ext i j
    simp only [mulLin, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, PP.Sub.comap_smul_of_isUnit isUnit_one.neg, h]

private theorem natDegree_linearFormProduct : D.linearFormProduct.natDegree ≤ 2 * D.RR := by
  rw [two_mul_totalRange]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => HermiteInterpolation.natDegree_rowLinearForm_pow_le _ _ _)

private theorem ker_linearFormProduct (e : ℕ) : PP.Sub.comap (M := M.toPP) (mulBy D.linearFormProduct e (e + 2 * D.RR)) ⊥ = ⊥ :=
  comap_mulBy_bot (BundleJets.prod_ne_zero _ D.det) e _ D.natDegree_linearFormProduct

private theorem hermite_linearFormProduct (e : ℕ) :
    PP.Sub.map (M := M.toPP) (BundleJets.jetsMat D.g (fun v => 2 * D.R v) (e + 2 * D.RR)) ⊤ = ⊤ ∧
      PP.Sub.comap (M := M.toPP) (BundleJets.jetsMat D.g (fun v => 2 * D.R v) (e + 2 * D.RR)) ⊥ =
        PP.Sub.map (mulBy D.linearFormProduct e (e + 2 * D.RR)) ⊤ := by
  rw [two_mul_totalRange]
  exact hermite D.g D.det D.apart (fun v => 2 * D.R v) e

private theorem Gam_eq_comap (e : ℕ) : D.Gam e = (BundleJets.jetsSum (fun v => 2 * D.R v) fun v =>
    filtrationLattice (D.z v) (D.R v)).comap (BundleJets.jetsMat D.g (fun v => 2 * D.R v) e) := by
  rw [BundleJets.comap_jetsSum, Gam_eq_jets]

theorem linearFormProduct_le_Gam (e : ℕ) :
    PP.Sub.map (M := M.toPP) (mulBy D.linearFormProduct e (e + 2 * D.RR)) ⊤ ≤ D.Gam (e + 2 * D.RR) := by
  rw [← (D.hermite_linearFormProduct e).2, Gam_eq_comap]
  exact PP.Sub.comap_mono _ bot_le

private theorem comap_linearFormProduct_Gam (e : ℕ) : (D.Gam (e + 2 * D.RR)).comap (mulBy D.linearFormProduct e (e + 2 * D.RR)) = ⊤ :=
  top_unique (PP.Sub.map_le_iff.1 (D.linearFormProduct_le_Gam e))

private theorem ev_zero (p : K × K) (A : M.Sub (Fin 0)) : A.map (evRow p 0) = ⊥ := by
  rw [PP.Sub.eq_of_isEmpty A ⊥, PP.Sub.map_bot]

theorem length_eval_sections {p : K × K} (hp : D.Off p) (e : ℕ) :
    FiniteLengthSystem.lg (M := M) ((D.Gam e).map (evRow p e)) = D.rho e := by
  rcases e with _ | e
  · rw [ev_zero, FiniteLengthSystem.length_bot₂, rho, sub_self]
  · rw [rho, SaturatedFamilies.length_eq_eval_add hp.1 (D.Gam (e + 1)), D.Gam_comap_pt hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem ev_Gam_mono {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.Gam e).map (evRow p e) :=
  SaturatedFamilies.ev_mono D.Gam_mul hp

private theorem length_Gamma_add (e : ℕ) :
    FiniteLengthSystem.lg (D.Gam (e + 2 * D.RR)) = e * M.mass + ∑ v, ((D.z v).mean + D.R v * M.mass) := by
  obtain ⟨onto, ker⟩ := D.hermite_linearFormProduct e
  rw [BundleJets.length_eq_length_map_add_length_comap (D.ker_linearFormProduct e) ker, comap_linearFormProduct_Gam, Gam_eq_comap, PP.Sub.map_comap, onto,
    top_inf_eq, BundleJets.length_jetsSum, FiniteLengthSystem.length_top_eq, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).mean_eq, filtrationLattice, length_directSumSub, Finset.sum_range]

private theorem rho_large {e : ℕ} (he : 2 * D.RR < e) : D.rho e = M.mass := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.RR := ⟨e - 1 - 2 * D.RR, by omega⟩
  rw [rho, show d + 1 + 2 * D.RR - 1 = d + 2 * D.RR by omega, length_Gamma_add, length_Gamma_add]
  push_cast
  ring

theorem ev_Gam_top {p : K × K} (hp : D.Off p) {e : ℕ} (he : 2 * D.RR < e) : (D.Gam e).map (evRow p e) = ⊤ :=
  BundleJets.eq_of_le_of_length_le le_top ((D.length_eval_sections hp e).trans (D.rho_large he)).ge

theorem length_Gamma_large (e : ℕ) :
    FiniteLengthSystem.lg (D.Gam (e + 2 * D.RR)) = e * M.mass + ∑ v, ((D.z v).mean + D.R v * M.mass) := D.length_Gamma_add e

private theorem idx_anti : Antitone D.idx := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem idx_left (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.idx s = D.idx a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [idx, idx, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem idx_low : 2 * D.RR < D.idx (-D.RR) := by
  rw [idx, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem idx_high : D.idx (D.RR + 1) = 0 := by
  rw [idx, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem isFil_fib (p : K × K) (hp : D.Off p) : IsFil fun a => (D.Gam (D.idx a)).map (evRow p _) := by
  refine IsFil.of_bounded (fun a b h => D.ev_Gam_mono hp.1 (D.idx_anti h)) (fun a => ?_)
    ⟨_, D.ev_Gam_top hp D.idx_low⟩ ⟨D.RR + 1, by rw [idx_high, ev_zero]⟩
  obtain ⟨ε, hε, h⟩ := D.idx_left a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def fib (p : K × K) : M.F := if hp : D.Off p then (D.isFil_fib p hp).fil else 0
theorem fib_step {p : K × K} (hp : D.Off p) (a : ℝ) : (D.fib p).step a = (D.Gam (D.idx a)).map (evRow p _) := by
  simp [fib, hp]

theorem generatedSections_self (e : ℕ) : D.GeneratedSections e e = D.Gam e := SectionSpans.span_self _
theorem generatedSections_le_sections {e e' : ℕ} (h : e ≤ e') : D.GeneratedSections e e' ≤ D.Gam e' := SectionSpans.span_le_of_mul D.Gam_mul h

private theorem eval_generatedSections {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.GeneratedSections e e').map (evRow p e') = (D.Gam e).map (evRow p e) := SectionSpans.ev_span hp h

private theorem generatedSections_mono {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.GeneratedSections e E ≤ D.GeneratedSections e' E :=
  (SectionSpans.span_le_span_span h h').trans (SectionSpans.span_mono (D.generatedSections_le_sections h) E)

variable [Infinite K]

private theorem exists_off {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.Off p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.lin v (pt s) ≠ 0 :=
    eventually_all.2 fun v => SaturatedFamilies.eventually_lin_ne_zero fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (SaturatedFamilies.eventually_lin_ne_zero h)).exists
  exact ⟨pt s, ⟨pt_ne_zero s, hs⟩, hl⟩

private theorem exists_off' : ∃ p, D.Off p := (D.exists_off (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem generatedSections_inf {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.GeneratedSections e (e' + 1) ⊓ (D.Gam e').map (mulLin α β e') = (D.GeneratedSections e e').map (mulLin α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (PP.Sub.map_mono _ (D.generatedSections_le_sections he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.exists_off h
    refine SectionSpans.span_inf_le (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.Gam_mul
      ⟨HermiteInterpolation.natDegree_rowLinearForm_le _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (PP.Sub.comap · _) (mulLin_eq p.2 (-p.1) d).symm).trans (D.Gam_comap_pt hp d)
  · rw [mulLin_eq]
    exact SectionSpans.map_span_le he (by have := BundleJets.natDegree_lin_le α β; omega)

private theorem comap_generatedSections_inf {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.GeneratedSections e (e' + 1)).comap (mulLin α β e') ⊓ D.Gam e' = D.GeneratedSections e e' := by
  have := congrArg (PP.Sub.comap (mulLin α β e')) (D.generatedSections_inf h he)
  rwa [PP.Sub.comap_inf, PP.Sub.comap_map, PP.Sub.comap_map, SaturatedFamilies.ker_mulLin h, sup_bot_eq, sup_bot_eq] at this

private theorem comap_generatedSections {p : K × K} (hp : D.Off p) {e e' : ℕ} (he : e ≤ e') :
    (D.GeneratedSections e (e' + 1)).comap (mulLin p.2 (-p.1) e') = D.GeneratedSections e e' := by
  rw [← D.comap_generatedSections_inf (SaturatedFamilies.lin_ne_zero hp.1) he, left_eq_inf, ← D.Gam_comap_pt hp]
  exact PP.Sub.comap_mono _ (D.generatedSections_le_sections (he.trans e'.le_succ))

theorem length_GammaJ (e j : ℕ) : FiniteLengthSystem.lg (D.GeneratedSections e (e + j)) = FiniteLengthSystem.lg (D.Gam e) + j * D.rho e := by
  obtain ⟨p, hp⟩ := D.exists_off'
  induction j with
  | zero => simpa using congrArg FiniteLengthSystem.lg (D.generatedSections_self e)
  | succ j ih =>
    rw [← add_assoc, SaturatedFamilies.length_eq_eval_add hp.1 (D.GeneratedSections e (e + j + 1)), D.comap_generatedSections hp (Nat.le_add_right e j), ih,
      D.eval_generatedSections hp.1 (by omega), D.length_eval_sections hp]
    push_cast
    ring

private theorem generatedSections_eq_of_lt {e e' : ℕ} (he : 2 * D.RR < e) (h : e ≤ e') : D.GeneratedSections e e' = D.Gam e' := by
  refine BundleJets.eq_of_le_of_length_le (D.generatedSections_le_sections h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [length_GammaJ, D.rho_large he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.RR := ⟨e - 2 * D.RR, by omega⟩
  rw [add_right_comm, length_Gamma_large, length_Gamma_large]
  push_cast
  ring

omit [Infinite K] in
private theorem min_le_add (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.RR + 1) ≤ e' + 2 * D.RR := by omega

theorem hFam_sat (e : ℕ) : (D.hFam e).Sat := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | he'
  · exact PP.Sub.eq_of_isEmpty _ _
  have deg := D.natDegree_linearFormProduct
  have lin := BundleJets.natDegree_lin_le α β
  have comm : mulBy D.linearFormProduct (e' + 1) (e' + 2 * D.RR + 1) * mulLin α β e' =
      mulLin α β (e' + 2 * D.RR) * mulBy D.linearFormProduct e' (e' + 2 * D.RR) := by
    rw [mulLin_eq, mulLin_eq, BundleJets.mulBy_mul_mulBy _ (by omega), BundleJets.mulBy_mul_mulBy _ (by omega),
      mul_comm D.linearFormProduct]
  rw [hFam, hFam, add_right_comm e' 1, PP.Sub.comap_comap, comm, ← PP.Sub.comap_comap,
    ← D.comap_generatedSections_inf h (D.min_le_add e he'), PP.Sub.comap_inf, comap_linearFormProduct_Gam, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem hFam_mono : Monotone D.hFam := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | he'
  · exact (PP.Sub.eq_of_isEmpty _ _).le
  · exact PP.Sub.comap_mono _ (D.generatedSections_mono (min_le_min_right _ h) (D.min_le_add e₂ he'))

set_option linter.unusedSectionVars false in
theorem hFam_zero (e' : ℕ) : D.hFam 0 e' = ⊥ := by
  have bot : D.GeneratedSections 0 (e' + 2 * D.RR) = ⊥ :=
    (congrArg (SectionSpans.span · _) (PP.Sub.eq_of_isEmpty (D.Gam 0) ⊥)).trans (SectionSpans.span_bot _ _)
  rw [hFam, Nat.zero_min, bot, ker_linearFormProduct]

theorem hFam_top {e : ℕ} (he : 2 * D.RR < e) (e' : ℕ) : D.hFam e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | he'
  · exact PP.Sub.eq_of_isEmpty _ _
  · rw [hFam, D.generatedSections_eq_of_lt (by omega) (D.min_le_add e he'), comap_linearFormProduct_Gam]

theorem generatedSections_le_hFam {e e' : ℕ} (h : e ≤ e') : D.GeneratedSections e e' ≤ D.hFam e e' := by
  rcases lt_or_ge (2 * D.RR) e with he | he
  · exact le_top.trans_eq (D.hFam_top he e').symm
  · rw [hFam, min_eq_left (he.trans (Nat.le_succ _))]
    exact PP.Sub.map_le_iff.1 (SectionSpans.map_span_le h (by have := D.natDegree_linearFormProduct; omega))

theorem Gam_le_hFam {e e' : ℕ} (h : e' ≤ e) : D.Gam e' ≤ D.hFam e e' :=
  (D.generatedSections_self e').ge.trans ((D.generatedSections_le_hFam le_rfl).trans (D.hFam_mono h e'))

omit [Infinite K] in
private theorem val_linearFormProduct {p : K × K} (hp : D.Off p) : HermiteInterpolation.val p (2 * D.RR) D.linearFormProduct ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), HermiteInterpolation.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, rowLinearForm (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [HermiteInterpolation.val_eq_sum]
    | insert v s hv ih =>
      rw [Finset.sum_insert hv, Finset.prod_insert hv, HermiteInterpolation.val_mul p (HermiteInterpolation.natDegree_rowLinearForm_pow_le _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => HermiteInterpolation.natDegree_rowLinearForm_pow_le _ _ _)),
        HermiteInterpolation.val_rowLinearForm_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [two_mul_totalRange]
  exact prod _

omit [Infinite K] in
private theorem ev_hFam_le {p : K × K} (hp : D.Off p) (e e' : ℕ) :
    (D.hFam e e').map (evRow p e') ≤ (D.Gam e).map (evRow p e) := by
  rcases eq_or_ne e' 0 with rfl | he'
  · exact (ev_zero p _).trans_le bot_le
  rw [← PP.Sub.map_smul_of_isUnit (D.val_linearFormProduct hp).isUnit, ← SectionSpans.evRow_mul_mulBy p D.natDegree_linearFormProduct rfl,
    ← PP.Sub.map_map]
  refine (PP.Sub.map_mono _ (PP.Sub.map_comap_le _ _)).trans ?_
  rw [D.eval_generatedSections hp.1 (D.min_le_add e he')]
  exact D.ev_Gam_mono hp.1 (min_le_left _ _)

private theorem ev_hFam_self {p : K × K} (hp : D.Off p) (e : ℕ) :
    (D.hFam e e).map (evRow p e) = (D.Gam e).map (evRow p e) :=
  (D.ev_hFam_le hp e e).antisymm (PP.Sub.map_mono _ (D.Gam_le_hFam le_rfl))

def labelWordSubbundle (e : ℕ) : Subbundle₂ M := ⟨D.hFam e, D.hFam_sat e⟩

private theorem fib_off (e : ℕ) {p : K × K} (hp : D.Off p) : (D.labelWordSubbundle e).fib p = (D.Gam e).map (evRow p e) :=
  le_antisymm (iSup_le (D.ev_hFam_le hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.ev_hFam_self hp e).ge)

theorem labelWordSubbundle_rk (e : ℕ) : (D.labelWordSubbundle e).rk = D.rho e := by
  obtain ⟨p, hp⟩ := D.exists_off'
  rw [← Subbundle₂.length_fiber_eq_rank _ hp.1, D.fib_off e hp, D.length_eval_sections hp]

theorem labelWordSubbundle_finDeg (e : ℕ) : (D.labelWordSubbundle e).FinDeg := by
  refine ⟨e * D.rho e - FiniteLengthSystem.lg (D.Gam e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.labelWordSubbundle e).monotone_mul_rank_sub_length (Nat.le_add_left j e)).trans ?_
  have low : FiniteLengthSystem.lg (D.GeneratedSections e (e + j)) ≤ FiniteLengthSystem.lg ((D.labelWordSubbundle e).b (e + j)) :=
    FiniteLengthSystem.length_mono₂ (D.generatedSections_le_hFam (Nat.le_add_right e j))
  rw [length_GammaJ] at low
  simp only [labelWordSubbundle_rk, Nat.cast_add]
  linarith

theorem labelWordSubbundle_fib (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.labelWordSubbundle e).fib p = (D.hFam e e).map (evRow p e) := by
  refine (BundleJets.eq_of_le_of_length_le (le_iSup (α := M.Sub Unit) (fun e' => ((D.labelWordSubbundle e).b e').map (evRow p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exists_off'
  rw [show (⨆ e', _) = (D.labelWordSubbundle e).fib p from rfl, Subbundle₂.length_fiber_eq_rank _ hp, labelWordSubbundle_rk, ← D.length_eval_sections hp', ← D.ev_hFam_self hp']
  rcases e with _ | e
  · rw [ev_zero, ev_zero]
  · exact ((D.labelWordSubbundle _).length_eval₂ hp'.1 e).trans ((D.labelWordSubbundle _).length_eval₂ hp e).symm

theorem labelWordSubbundle_fib_off (e : ℕ) {p : K × K} (hp : D.Off p) : (D.labelWordSubbundle e).fib p = (D.Gam e).map (evRow p e) :=
  D.fib_off e hp

private theorem comap_pow_generatedSections {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.Off (zeroPt g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.GeneratedSections e (e' + q)).comap (mulBy (rowLinearForm g 0 ^ q) e' (e' + q)) = D.GeneratedSections e e' := by
  induction q with
  | zero => exact (congrArg (PP.Sub.comap · _) (BundleJets.mulBy_one e')).trans (PP.Sub.comap_one _)
  | succ q ih =>
    have step := D.comap_generatedSections hoff (he.trans (Nat.le_add_right e' q))
    rw [zeroPt, neg_neg, mulLin_eq] at step
    rw [pow_succ', ← BundleJets.mulBy_mul_mulBy _ (e' := e' + q) (by have := HermiteInterpolation.natDegree_rowLinearForm_pow_le g 0 q; omega),
      ← PP.Sub.comap_comap, ← ih]
    exact congrArg _ step

theorem jet_generatedSections {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.Off (zeroPt g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.GeneratedSections e (e + j)).map (jetMat g q _) = (D.labelWordSubbundle e).jet g q := by
  refine BundleJets.eq_of_le_of_length_le ?_ (le_of_eq ?_)
  · refine (PP.Sub.map_mono _ (D.generatedSections_le_hFam (Nat.le_add_right e j))).trans ?_
    rw [BundleJets.map_jetMat hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.labelWordSubbundle e).b n).comap (formMat g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := BundleJets.length_eq_length_map_add_length_comap (comap_mulBy_bot (pow_ne_zero q (HermiteInterpolation.rowLinearForm_ne_zero hg)) (e + i) q
      (HermiteInterpolation.natDegree_rowLinearForm_pow_le g 0 q)) (SectionSpans.ker_jetMat hg q (e + i)) (D.GeneratedSections e (e + i + q))
    rw [D.comap_pow_generatedSections hoff (Nat.le_add_right e i), add_assoc, length_GammaJ, length_GammaJ, Nat.cast_add] at count
    rw [Subbundle₂.length_jet _ hg, labelWordSubbundle_rk]
    linarith

theorem labelWordSubbundle_le {e : ℕ} {𝔟 : Subbundle₂ M} (h : D.Gam e ≤ 𝔟.b e) : D.labelWordSubbundle e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exists_off'
  have below : ∀ d ≤ e, D.Gam d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.Gam_comap_pt hp, ← 𝔟.sat _ _ d (SaturatedFamilies.lin_ne_zero hp.1)]
    exact PP.Sub.comap_mono _ ih) h hd
  refine Subbundle₂.le_def.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | he'
  · exact (PP.Sub.eq_of_isEmpty _ _).le
  rw [← (BundleJets.satBy_prod 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.RR) (by rw [two_mul_totalRange])]
  exact PP.Sub.comap_mono _ ((SectionSpans.span_mono (below _ (min_le_left _ _)) _).trans
    (SectionSpans.span_le_of_mul 𝔟.sat.mul (D.min_le_add e he')))

set_option linter.unusedSectionVars false in
theorem word_hFam {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, PP.Word 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    PP.Word 𝒰 (Fin e') (D.hFam e e') ∧ PP.Word 𝒰 (Fin e') (D.Gam e') := by
  have word : ∀ n, PP.Word 𝒰 (Fin n) (D.Gam n) := fun n =>
    SectionSpans.word_iInf fun v => (SectionSpans.word_iInf fun j => (h v _).comap _).map _
  exact ⟨(SectionSpans.word_iSup fun i => (word _).map _).comap _, word e'⟩

theorem finite_range_hnCurve_step : (Set.range fun a => D.labelWordSubbundle (D.idx a)).Finite := by
  refine ((Set.finite_Iic (2 * D.RR + 1)).image D.labelWordSubbundle).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.idx a) (2 * D.RR + 1), Set.mem_Iic.2 (min_le_right _ _), Subbundle₂.ext (funext fun e' => ?_)⟩
  simp only [labelWordSubbundle, hFam]
  rw [min_assoc, min_self]
theorem antitone_hnCurve_step : Antitone fun a => D.labelWordSubbundle (D.idx a) := fun _ _ h => D.hFam_mono (D.idx_anti h)
theorem hnCurve_step_left_const (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.labelWordSubbundle (D.idx s) = D.labelWordSubbundle (D.idx a) :=
  (D.idx_left a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem exists_hnCurve_step_eq_top : ∃ a, D.labelWordSubbundle (D.idx a) = Subbundle₂.const ⊤ :=
  ⟨-D.RR, Subbundle₂.ext (funext fun e => (D.hFam_top D.idx_low e).trans (Subbundle₂.const_top e).symm)⟩
theorem exists_hnCurve_step_eq_bot : ∃ a, D.labelWordSubbundle (D.idx a) = Subbundle₂.const ⊥ :=
  ⟨D.RR + 1, Subbundle₂.ext (funext fun e => (D.idx_high ▸ D.hFam_zero e).trans (Subbundle₂.const_bot e).symm)⟩
def hn : Curve M :=
  ⟨fun a => D.labelWordSubbundle (D.idx a), D.finite_range_hnCurve_step, fun _ => D.labelWordSubbundle_finDeg _, D.antitone_hnCurve_step, D.hnCurve_step_left_const, D.exists_hnCurve_step_eq_top, D.exists_hnCurve_step_eq_bot⟩
abbrev h (D : Data M k) (_hM : M.mass = 1) : Curve M := D.hn
end Data
end HarderNarasimhan
end AbcFoundations
