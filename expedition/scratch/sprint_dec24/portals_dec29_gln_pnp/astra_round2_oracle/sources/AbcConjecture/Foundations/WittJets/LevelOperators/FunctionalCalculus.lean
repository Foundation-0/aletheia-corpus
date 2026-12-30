module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Shift
public import AbcConjecture.Foundations.HadamardValuedLattices.Levels
import AbcConjecture.Foundations.WittJets.LevelOperators.CellCalculus.Cells
import AbcConjecture.Foundations.HarderNarasimhan.GradingTails.Tails
import AbcConjecture.Foundations.Preliminaries.Filtrations.GradingInvariants

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] {M M' : FiniteLengthSystem.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure IsSimp {β : Type} (f : X → β) : Prop where
  meas : ∀ k, MeasurableSet (f ⁻¹' {k})
  cnt : (Set.range f).Countable
namespace IsSimp
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem preimage (hf : IsSimp f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  CellCalculus.measurableSet_preimage hf.meas hf.cnt T
theorem const (k : β) : IsSimp fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : IsSimp f) {h : Y → X} (hh : Measurable h) : IsSimp (f ∘ h) :=
  ⟨fun k => hh (hf.meas k), hf.cnt.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : IsSimp f) (φ : β → γ) : IsSimp fun x => φ (f x) :=
  ⟨fun k => hf.preimage (φ ⁻¹' {k}), (hf.cnt.image φ).mono (Set.range_comp φ f).le⟩
private theorem pair (hf : IsSimp f) (hg : IsSimp g) : IsSimp fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.meas k.1).inter (hg.meas k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.cnt.prod hg.cnt).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : IsSimp f) (hg : IsSimp g) (φ : β → γ → δ) : IsSimp fun x => φ (f x) (g x) :=
  (hf.pair hg).map fun k => φ k.1 k.2
theorem of_int {h : X → ℤ} (hh : Measurable h) : IsSimp h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem indicator {E : Set X} (hE : MeasurableSet E) : IsSimp (E.indicator (1 : X → K)) := by
  classical
  have prop : IsSimp fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end IsSimp

section Cell
variable (C : CellAlg X (M.Sub Unit))
private theorem exists_sum {e : Set X → End M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → im (e E) = C.cell E) {f : X → K} (hf : IsSimp f) :
    ∃ u : End M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := FiniteLengthSystem.exists_tsum (fun k => k • e (f ⁻¹' {k}))
    ((CellCalculus.summable_fibres C.ν hf.meas).of_nonneg_of_le (fun _ => FiniteLengthSystem.rk_nonneg _) fun k =>
      (FiniteLengthSystem.length_mono₂ ((PP.Sub.mapEnd_smul_le k _ ⊤).trans (image _ (hf.meas k)).le)).trans
        (C.val_cell _ (hf.meas k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (eq_zero_of_rk_le hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := im_eq_bot.1 ((image _ .empty).trans C.cell_empty)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.meas k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.meas j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (FiniteLengthSystem.rk_mul_le _ _).1
theorem exists_cellCalculus : ∃ F : (X → K) → End M, F 1 = 1 ∧
    (∀ f g, IsSimp f → IsSimp g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, IsSimp f → F (a • f) = a • F f) ∧
    (∀ f, IsSimp f → im (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ IsSimp f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := FiniteLengthSystem.exists_cellIdem C
  choose u hu using fun f (hf : IsSimp f) => exists_sum C inter image hf
  let F : (X → K) → End M := fun f => if hf : IsSimp f then u f hf else 0
  have spec : ∀ {f}, IsSimp f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, IsSimp q → ⨆ k, im (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.meas k)).trans (CellCalculus.iSup_cell_fibre C hq.meas hq.cnt)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => CellCalculus.ext_of_iSup (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have meas := (hf.pair hg).meas
    have fst := fun k => spec hf k.1 _ (meas k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (meas k) fun _ hx => congrArg Prod.snd hx
    refine ⟨CellCalculus.ext_of_iSup (top (hf.pair hg)) fun k => ?_, CellCalculus.ext_of_iSup (top (hf.pair hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (meas k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (meas k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.meas k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.meas k) fun _ hx => congrArg (a * ·) hx
  · have cells := CellCalculus.cell_preimage C hf.meas hf.cnt {0}ᶜ
    rw [im, ← top hf, FiniteLengthSystem.mapEnd_iSup]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← im_mul, spec hf k _ (hf.meas k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, im_eq_bot]
    · rw [CellCalculus.im_smul hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), im, image _ (hf.meas k)]
def cfn (f : X → K) : End M := (exists_cellCalculus C).choose f
variable {C} {f g : X → K}
theorem cellFunction_one : cfn C 1 = 1 := (exists_cellCalculus C).choose_spec.1
theorem cellCalculus_mul (hf : IsSimp f) (hg : IsSimp g) : cfn C (f * g) = cfn C f * cfn C g :=
  ((exists_cellCalculus C).choose_spec.2.1 f g hf hg).1
theorem cellCalculus_add (hf : IsSimp f) (hg : IsSimp g) : cfn C (f + g) = cfn C f + cfn C g :=
  ((exists_cellCalculus C).choose_spec.2.1 f g hf hg).2
theorem cellCalculus_smul (a : K) (hf : IsSimp f) : cfn C (a • f) = a • cfn C f := (exists_cellCalculus C).choose_spec.2.2.1 a f hf
theorem im_cellCalculus (hf : IsSimp f) : im (cfn C f) = C.cell {x | f x ≠ 0} := (exists_cellCalculus C).choose_spec.2.2.2.1 f hf
private theorem of_not (hf : ¬ IsSimp f) : cfn C f = 0 := (exists_cellCalculus C).choose_spec.2.2.2.2 f hf
theorem rank_cellCalculus_sub (hf : IsSimp f) (hg : IsSimp g) : FiniteLengthSystem.rk (cfn C f - cfn C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : IsSimp (f - g) := hf.map₂ hg (· - ·)
  have sub : cfn C f - cfn C g = cfn C (f - g) := by rw [sub_eq_iff_eq_add, ← cellCalculus_add simp hg, sub_add_cancel]
  rw [sub, ← length_im_eq_rank, im_cellCalculus simp, ← FiniteLengthSystem.val_eq_length, C.val_cell {x | (f - g) x ≠ 0} (simp.preimage {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

section Idem
variable {E E' : Set X}
private theorem idem_mul (hE : MeasurableSet E) (hE' : MeasurableSet E') :
    cfn C (E.indicator (1 : X → K)) * cfn C (E'.indicator 1) = cfn C ((E ∩ E').indicator 1) := by
  rw [← cellCalculus_mul (.indicator hE) (.indicator hE'), Set.inter_indicator_one]
private theorem idem_idem (hE : MeasurableSet E) :
    cfn C (E.indicator (1 : X → K)) * cfn C (E.indicator 1) = cfn C (E.indicator 1) := by
  rw [idem_mul hE hE, Set.inter_self]
private theorem one_sub_idem (hE : MeasurableSet E) :
    1 - cfn C (E.indicator (1 : X → K)) = cfn C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← cellCalculus_add (.indicator hE.compl) (.indicator hE), Set.indicator_compl_add_self, cellFunction_one]
private theorem im_idem (hE : MeasurableSet E) : im (cfn C (E.indicator (1 : X → K))) = C.cell E := by
  rw [im_cellCalculus (.indicator hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem cellCalculus_mul_indicator (hf : IsSimp f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    cfn C f * cfn C (E.indicator 1) = k • cfn C (E.indicator 1) := by
  rw [← cellCalculus_mul hf (.indicator hE), ← cellCalculus_smul k (.indicator hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem ext_fibres {β : Type} {q : X → β} (hq : IsSimp q) {u v : End M}
    (h : ∀ k, u * cfn C ((q ⁻¹' {k}).indicator 1) = v * cfn C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  CellCalculus.ext_of_iSup ((iSup_congr fun k => im_idem (hq.meas k)).trans (CellCalculus.iSup_cell_fibre C hq.meas hq.cnt)) h
end Idem

private theorem tendsto_rk_sum (hf : IsSimp f) : Tendsto (fun s : Finset K =>
    FiniteLengthSystem.rk (cfn C f - ∑ k ∈ s, k • cfn C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun s => ?_) (CellCalculus.tendsto_val_cell_compl C hf.meas hf.cnt)
  have meas := (hf.preimage (s : Set K)).compl
  have rest : cfn C f - ∑ k ∈ s, k • cfn C ((f ⁻¹' {k}).indicator 1) =
      cfn C f * cfn C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := ext_fibres hf fun j => by
    have zero : cfn C ((∅ : Set X).indicator (1 : X → K)) = 0 := im_eq_bot.1 ((im_idem .empty).trans C.cell_empty)
    have orth : ∀ k ≠ j, k • cfn C ((f ⁻¹' {k}).indicator 1) * cfn C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, idem_mul (hf.meas k) (hf.meas j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, idem_mul meas (hf.meas j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => orth k, smul_mul_assoc, idem_idem (hf.meas j),
        cellCalculus_mul_indicator hf (hf.meas j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => orth k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [rest, ← im_idem (K := K) meas]
  exact (FiniteLengthSystem.rk_mul_le _ _).2
private theorem mapEnd_cellCalculus_le (hf : IsSimp f) {S T : M.Sub Unit}
    (h : ∀ k, S.mapEnd (cfn C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.mapEnd (cfn C f) ≤ T :=
  CellCalculus.mapEnd_le_of_rk (tendsto_rk_sum hf) fun _ =>
    PP.Sub.mapEnd_sum_le fun k _ => (PP.Sub.mapEnd_smul_le k _ S).trans (h k)
private theorem keepsSub_iff_stab {S : M.Sub Unit} :
    C.KeepsSub S ↔ ∀ E, MeasurableSet E → Stab (cfn C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← im_idem (K := K) hE, ← im_idem (K := K) hE.compl, ← one_sub_idem hE]
    exact (PP.mapEnd_le_iff (idem_idem hE) S).symm
theorem stab_cellCalculus {S : M.Sub Unit} (hS : C.KeepsSub S) (f : X → K) : Stab (cfn C f) S := by
  by_cases hf : IsSimp f
  · exact mapEnd_cellCalculus_le hf fun k => keepsSub_iff_stab.1 hS _ (hf.meas k)
  · exact of_not (C := C) hf ▸ Stab.zero S
theorem keepsSub_of_stab {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (cfn C (E.indicator 1)) S) : C.KeepsSub S :=
  keepsSub_iff_stab.2 h
private theorem commute_cellCalculus {φ : End M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (cfn C f) φ := by
  by_cases hf : IsSimp f
  · refine ext_fibres (C := C) hf fun k => ?_
    have comm : Commute (cfn C ((f ⁻¹' {k}).indicator 1)) φ := CellCalculus.commute_of_stab (idem_idem (hf.meas k))
      (by rw [im_idem (hf.meas k)]; exact h _ (hf.meas k))
      (by rw [one_sub_idem (hf.meas k), im_idem (hf.meas k).compl]; exact h _ (hf.meas k).compl)
    have const := cellCalculus_mul_indicator (C := C) hf (hf.meas k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact of_not (C := C) hf ▸ Commute.zero_left _
private theorem map_cellCalculus (ψ : End M →ₐ[K] End M') {C' : CellAlg Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → im (ψ (cfn C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : IsSimp f) :
    ψ (cfn C f) = cfn C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (cfn C (E.indicator 1)) = cfn C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    PP.idem_unique (by rw [← map_mul, idem_idem hE]) (idem_idem (hh hE)) ((cell E hE).trans (im_idem (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, one_sub_idem hE, map_one, one_sub_idem (hh hE)]
        exact (cell _ hE.compl).trans (im_idem (hh hE).compl).symm)
  refine ext_fibres (C := C') (hf.comp hh) fun k => ?_
  rw [cellCalculus_mul_indicator (hf.comp hh) ((hf.comp hh).meas k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.meas k),
    ← map_mul, cellCalculus_mul_indicator hf (hf.meas k) fun _ hx => hx, _root_.map_smul]
private theorem cellCalculus_eq_comp {C' : CellAlg Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : IsSimp f) : cfn C f = cfn C' (f ∘ h) :=
  map_cellCalculus (AlgHom.id K _) hh (fun E hE => (im_idem hE).trans (cell E hE)) hf
theorem shifts_cellCalculus_of_ring {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (meas : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, Shifts (cfn C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : Shifts (cfn C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le meas
  refine fun a => mapEnd_cellCalculus_le ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine CellCalculus.mapEnd_le_of_rk (squeeze_zero (fun _ => FiniteLengthSystem.rk_nonneg _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [rank_cellCalculus_sub (.indicator (le _ (hf' k))) (.indicator (meas _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
end Cell

@[ext] structure Lvl (M : FiniteLengthSystem.{0} K) where
  up : M.F
  dn : M.F
  opp : Fil.Opp up dn

namespace Lvl
variable (n m : Lvl M)
def neg : Lvl M := ⟨n.dn, n.up, n.opp.symm⟩
abbrev KeepsSub (S : M.Sub Unit) : Prop := Fil.KeepsSub n.up n.dn S
abbrev Keeps (x : M.F) : Prop := Fil.Keeps n.up n.dn x
theorem exists_cells : ∃ C : CellAlg ℝ (M.Sub Unit), C.ν = n.up.law ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.dn.step a) ∧
    ∀ S, C.KeepsSub S ↔ n.KeepsSub S := by
  have comm : Fil.Comm (fun _ : Unit => n.up) fun _ => n.dn :=
    ⟨fun _ => n.opp, fun _ _ => ⟨n.opp.keeps_left, n.opp.keeps_right⟩⟩
  obtain ⟨C₀, coord, keeps⟩ := comm.exists_cells
  let C := C₀.comap (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have dn : ∀ a, C.cell (Set.Iic (-a)) = n.dn.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (Fil.law_unique _ fun a => ?_).symm, fun a => ⟨up a, dn a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.val_cell _ measurableSet_Ici]
  · refine (n.opp.keepsSub_iff S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← dn, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact CellCalculus.cell_subset C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact keeps S (fun _ => h) _ (measurable_pi_apply () hE)
def cells : CellAlg ℝ (M.Sub Unit) := n.exists_cells.choose
private theorem cell_Ici (a : ℝ) : n.cells.cell (Set.Ici a) = n.up.step a := (n.exists_cells.choose_spec.2.1 a).1
private theorem cell_Iic_neg (a : ℝ) : n.cells.cell (Set.Iic (-a)) = n.dn.step a :=
  (n.exists_cells.choose_spec.2.1 a).2
private theorem cell_Iic (a : ℝ) : n.cells.cell (Set.Iic a) = n.dn.step (-a) := by rw [← cell_Iic_neg, neg_neg]
private theorem keepsSub_cells {S : M.Sub Unit} : n.cells.KeepsSub S ↔ n.KeepsSub S := n.exists_cells.choose_spec.2.2 S
private theorem cells_eq {C : CellAlg ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (dn : ∀ a, C.cell (Set.Iic a) = n.dn.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.cells.cell E = C.cell E :=
  CellCalculus.cell_ext (fun a => (n.cell_Ici a).trans (up a).symm) (fun a => (n.cell_Iic a).trans (dn a).symm) hE
def fn (f : ℝ → K) : End M := cfn n.cells f
def CommutesWithLevel₂ (φ : End M) : Prop := ∀ f, Commute (n.fn f) φ
def map {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (n : Lvl M) : Lvl M' :=
  ⟨homFiltration h n.up, homFiltration h n.dn, FiniteLengthSystem.opp_mapFiltration _ _ n.opp⟩
theorem homEnd_fn {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (f : ℝ → K) :
    homEnd Φ (n.fn f) = (n.map h).fn f := by
  by_cases hf : IsSimp f
  · refine map_cellCalculus (homEnd Φ) measurable_id (fun E hE => ?_) hf
    rw [im, ← Φ.app_top, ← app_mapEnd, ← im, im_idem hE]
    exact ((n.map h).cells_eq (C := n.cells.mapHom (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.cell_Ici a)) (fun a => congrArg (Φ.app Unit) (n.cell_Iic a)) hE).symm
  · rw [fn, fn, of_not hf, of_not hf, map_zero]
theorem neg_fn (f : ℝ → K) : n.neg.fn f = n.fn fun a => f (-a) := by
  by_cases hf : IsSimp f
  · refine cellCalculus_eq_comp measurable_neg (fun E hE => n.neg.cells_eq (C := n.cells.comap _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.cells.cell (Set.ext fun b => le_neg)).trans (n.cell_Iic_neg a)
    · exact (congrArg n.cells.cell (Set.ext fun b => neg_le)).trans (n.cell_Ici (-a))
  · have hf' : ¬ IsSimp fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [fn, fn, of_not hf, of_not hf']
theorem im_fn_Ici (a : ℝ) : im (n.fn ((Set.Ici a).indicator 1)) = n.up.step a :=
  (im_idem measurableSet_Ici).trans (n.cell_Ici a)
theorem im_fn_Iic (a : ℝ) : im (n.fn ((Set.Iic (-a)).indicator 1)) = n.dn.step a :=
  (im_idem measurableSet_Iic).trans (n.cell_Iic_neg a)
variable {n m}
theorem stab_fn {S : M.Sub Unit} (h : n.KeepsSub S) (f : ℝ → K) : Stab (n.fn f) S :=
  stab_cellCalculus (n.keepsSub_cells.2 h) f
theorem com_iff_stab_up_step_and_dn_step {φ : End M} : n.CommutesWithLevel₂ φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.dn.step a) :=
  ⟨fun h => ⟨fun a => n.im_fn_Ici a ▸ CellCalculus.stab_im_of_commute (h _),
      fun a => n.im_fn_Iic a ▸ CellCalculus.stab_im_of_commute (h _)⟩,
    fun h => commute_cellCalculus fun _ => CellCalculus.stab_cell n.cells (fun a => (n.cell_Ici a).symm ▸ h.1 a)
      fun a => (n.cell_Iic a).symm ▸ h.2 (-a)⟩
theorem com_fn_of_keeps (h : n.Keeps m.up) (h' : n.Keeps m.dn) (f : ℝ → K) : n.CommutesWithLevel₂ (m.fn f) := by
  obtain ⟨up, dn⟩ := m.opp.keeps_swap n.opp h h'
  exact com_iff_stab_up_step_and_dn_step.2 ⟨fun a => stab_fn (up a) f, fun a => stab_fn (dn a) f⟩
theorem CommutesWithLevel₂.mul {φ ψ : End M} (h : n.CommutesWithLevel₂ φ) (h' : n.CommutesWithLevel₂ ψ) : n.CommutesWithLevel₂ (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem CommutesWithLevel₂.inv {u : (End M)ˣ} (h : n.CommutesWithLevel₂ u.1) : n.CommutesWithLevel₂ u⁻¹.1 := fun f => (h f).units_inv_right
theorem CommutesWithLevel₂.keepsSub {φ : End M} (h : n.CommutesWithLevel₂ φ) {S : M.Sub Unit} (hS : n.KeepsSub S) : n.KeepsSub (S.mapEnd φ) := by
  refine n.keepsSub_cells.1 (keepsSub_of_stab fun E _ => ?_)
  rw [Stab, ← PP.Sub.mapEnd_mul, ← fn, (h _).eq, PP.Sub.mapEnd_mul]
  exact PP.Sub.mapEnd_mono φ (stab_fn hS _)
theorem CommutesWithLevel₂.keeps {u : (End M)ˣ} (h : n.CommutesWithLevel₂ u.1) {x : M.F} (hx : n.Keeps x) : n.Keeps (ofUnit u • x) :=
  fun a => h.keepsSub (hx a)
theorem _root_.AbcFoundations.WittJets.unit_smul_eq {u : (End M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : ofUnit u • x = x :=
  Fil.ext (funext fun a => FiniteLengthSystem.eq_of_le_of_length_le₂ (h a) (length_mapEnd_unit u _).ge)

variable (n)
def _root_.AbcFoundations.WittJets.flr (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem isSimple_floor (p D : ℕ) : IsSimp (flr p D) := .of_int (measurable_id.mul_const _).floor
theorem fn_zpow_mul (p D : ℕ) (s t : Kˣ) : (n.fn fun a => ((s * t : Kˣ) : K) ^ flr p D a) =
    (n.fn fun a => (s : K) ^ flr p D a) * n.fn fun a => (t : K) ^ flr p D a := by
  rw [fn, fn, fn, ← cellCalculus_mul ((isSimple_floor p D).map ((s : K) ^ ·)) ((isSimple_floor p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem fn_zpow_one (p D : ℕ) : (n.fn fun a => ((1 : Kˣ) : K) ^ flr p D a) = 1 :=
  (congrArg n.fn (funext fun _ => one_zpow _)).trans cellFunction_one
def tor (p D : ℕ) : Kˣ →* (End M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.fn fun a => (t : K) ^ flr p D a
    map_one' := n.fn_zpow_one p D
    map_mul' := n.fn_zpow_mul p D }
theorem tor_val (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.fn fun a => (t : K) ^ flr p D a := rfl
def pr (p D : ℕ) (i : ℤ) : End M := n.fn ({a | flr p D a = i}.indicator 1)
private theorem preimage_floor_Ici {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    flr p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, flr, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem im_proj_eq_cell (p D : ℕ) (i : ℤ) : im (n.pr p D i) = n.cells.cell (flr p D ⁻¹' {i}) :=
  im_idem ((isSimple_floor p D).meas i)
private theorem summable_sq_mul_length_im_proj {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteLengthSystem.lg (im (n.pr p D i)) := by
  refine (n.up.summable_cells (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : flr p D ⁻¹' {i} = flr p D ⁻¹' Set.Ici i \ flr p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have meas := (isSimple_floor p D).preimage
  rw [im_proj_eq_cell, ← FiniteLengthSystem.val_eq_length, n.cells.val_cell _ (meas _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (meas _),
    ← n.cells.val_cell _ (meas _), ← n.cells.val_cell _ (meas _), preimage_floor_Ici hp, preimage_floor_Ici hp,
    cell_Ici, cell_Ici, div_eq_mul_inv, div_eq_mul_inv]
theorem exists_intGrading {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : IntGrading M, (∀ i, G.π i = n.pr p D i) ∧
    (∀ φ : ℤ → K, G.fn φ = n.fn fun a => φ (flr p D a)) ∧ (∀ i : ℤ, G.ge i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.lt i = ⨆ b > -(i / (p : ℝ) ^ D), n.dn.step b := by
  have simp := isSimple_floor p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, im (n.pr p D l) = n.cells.cell (flr p D ⁻¹' T) := fun T => by
    simp only [im_proj_eq_cell]
    exact (CellCalculus.cell_preimage n.cells simp.meas simp.cnt T).symm
  let G : IntGrading M :=
    { π := n.pr p D
      idem i := idem_idem (simp.meas i)
      orth i j hij := im_eq_bot.1 <| (congrArg im (idem_mul (simp.meas i) (simp.meas j))).trans <| by
        rw [im_idem ((simp.meas i).inter (simp.meas j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.cells.cell_empty]
      total := (iSup_congr (n.im_proj_eq_cell p D)).trans (CellCalculus.iSup_cell_fibre n.cells simp.meas simp.cnt)
      sq := n.summable_sq_mul_length_im_proj hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.ext_right fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.fn_mul_π]
    exact (cellCalculus_mul_indicator (simp.map φ) (simp.meas i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [preimage_floor_Ici hp, cell_Ici])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, preimage_floor_Ici hp, Set.compl_Ici, CellCalculus.cell_Iio]
    simp only [cell_Iic_neg]
theorem map_tor {Φ : M.toPP.Hom M'.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (homEnd Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.homEnd_fn h _)
end Lvl

structure IsL2 (C : CellAlg X (M.Sub Unit)) (h : X → ℝ) : Prop where
  meas : Measurable h
  mem : MemLp h 2 C.ν
def cellLevel {C : CellAlg X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2 C h) : Lvl M :=
  ⟨C.lev (hh.mem.toLp h), C.lev (-hh.mem.toLp h), C.opp_lev _⟩
section
variable {C : CellAlg X (M.Sub Unit)} {h : X → ℝ} (hh : IsL2 C h)
private theorem cellLevel_up (a : ℝ) : (cellLevel hh).up.step a = C.cell {x | a ≤ h x} :=
  C.lev_step _ hh.meas hh.mem.coeFn_toLp a
private theorem cellLevel_dn (a : ℝ) : (cellLevel hh).dn.step a = C.cell {x | a ≤ -h x} :=
  C.lev_step _ hh.meas.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem cellLevel_fn {f : ℝ → K} (hf : IsSimp f) : (cellLevel hh).fn f = cfn C (f ∘ h) :=
  cellCalculus_eq_comp hh.meas (fun _ => (cellLevel hh).cells_eq (C := C.comap h hh.meas) (fun a => (cellLevel_up hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (cellLevel_dn hh (-a)).symm) hf
theorem cellLevel_eq {n : Lvl M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.dn.step a) : cellLevel hh = n :=
  Lvl.ext (Fil.ext (funext fun a => (cellLevel_up hh a).trans (h₁ a)))
    (Fil.ext (funext fun a => (cellLevel_dn hh a).trans (h₂ a)))
end

end AbcFoundations.WittJets
