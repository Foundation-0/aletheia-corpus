module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings
public import AbcConjecture.Foundations.HadamardValuedLattices.Levels

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.CellCalculus
open AbcFoundations.JetTheory

section Fibres
variable {X β : Type} [MeasurableSpace X] {f : X → β}

omit [MeasurableSpace X] in
theorem preimage_eq_iUnion (f : X → β) (T : Set β) :
    f ⁻¹' T = ⋃ k : ↥(T ∩ Set.range f), f ⁻¹' {k.1} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun h => ⟨⟨f x, h, x, rfl⟩, rfl⟩, fun ⟨k, e⟩ => e ▸ k.2.1⟩

theorem measurableSet_preimage (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    MeasurableSet (f ⁻¹' T) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  rw [preimage_eq_iUnion]
  exact .iUnion fun k => hm k

theorem summable_fibres (ν : Measure X) [IsFiniteMeasure ν] (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) :
    Summable fun k => ν.real (f ⁻¹' {k}) :=
  summable_of_sum_le (c := ν.real Set.univ) (fun _ => measureReal_nonneg) fun s => by
    rw [sum_measureReal_preimage_singleton s fun k _ => hm k]
    exact measureReal_mono (Set.subset_univ _)

variable {L : Type*} [RkLat L] (C : CellAlg X L)

theorem cell_subset {E F : Set X} (hE : MeasurableSet E) (hF : MeasurableSet F) (h : E ⊆ F) :
    C.cell E ≤ C.cell F := C.cell_mono hE hF h.eventuallyLE

theorem cell_iUnion_countable {J : Type} [Countable J] {E : J → Set X} (hE : ∀ j, MeasurableSet (E j)) :
    C.cell (⋃ j, E j) = ⨆ j, C.cell (E j) := by
  rcases isEmpty_or_nonempty J with _ | _
  · rw [Set.iUnion_of_empty, iSup_of_empty, C.cell_empty]
  · obtain ⟨g, hg⟩ := exists_surjective_nat J
    rw [← hg.iUnion_comp, ← hg.iSup_comp]
    exact C.cell_iUnion fun n => hE (g n)

theorem cell_preimage (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) (T : Set β) :
    C.cell (f ⁻¹' T) = ⨆ k ∈ T, C.cell (f ⁻¹' {k}) := by
  have := (hc.mono (Set.inter_subset_right (s := T))).to_subtype
  refine le_antisymm ?_ (iSup₂_le fun k hk => cell_subset C (hm k) (measurableSet_preimage hm hc T)
    (Set.preimage_mono (Set.singleton_subset_iff.2 hk)))
  rw [preimage_eq_iUnion, cell_iUnion_countable C fun k => hm _]
  exact iSup_le fun k => le_iSup₂_of_le k.1 k.2.1 le_rfl

theorem iSup_cell_fibre (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    ⨆ k, C.cell (f ⁻¹' {k}) = ⊤ := by
  simpa [C.cell_univ] using (cell_preimage C hm hc Set.univ).symm

theorem tendsto_val_cell_compl (hm : ∀ k, MeasurableSet (f ⁻¹' {k})) (hc : (Set.range f).Countable) :
    Tendsto (fun s : Finset β => val (C.cell (f ⁻¹' (s : Set β))ᶜ)) atTop (𝓝 0) := by
  classical
  have meas := measurableSet_preimage hm hc
  have mono : Monotone fun s : Finset β => C.cell (f ⁻¹' (s : Set β)) := fun s t h =>
    cell_subset C (meas _) (meas _) (Set.preimage_mono h)
  have top : ⨆ s : Finset β, C.cell (f ⁻¹' (s : Set β)) = C.cell Set.univ := by
    rw [C.cell_univ, ← top_le_iff, ← iSup_cell_fibre C hm hc]
    exact iSup_le fun k => le_iSup_of_le {k} (by rw [Finset.coe_singleton])
  have lim := (RkLat.tendsto_val_iSup mono).const_sub (C.ν.real Set.univ)
  rw [top, C.val_cell _ .univ, sub_self] at lim
  exact lim.congr fun s => by rw [C.val_cell _ (meas _), C.val_cell _ (meas _).compl, measureReal_compl (meas _)]
end Fibres

theorem borel_induction {P : Set ℝ → Prop} (Ici : ∀ a, P (Set.Ici a)) (Iic : ∀ a, P (Set.Iic a))
    (empty : P ∅) (univ : P Set.univ)
    (iUnion : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋃ n, E n))
    (iInter : ∀ E : ℕ → Set ℝ, (∀ n, MeasurableSet (E n)) → (∀ n, P (E n)) → P (⋂ n, E n))
    {E : Set ℝ} (hE : MeasurableSet E) : P E := by
  have gen : Real.measurableSpace = .generateFrom (Set.range Set.Ici) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)
  have both : ∀ E, MeasurableSet[.generateFrom (Set.range Set.Ici)] E → P E ∧ P Eᶜ := fun E hE => by
    induction E, hE using MeasurableSpace.generateFrom_induction with
    | hC E mem _ =>
      obtain ⟨a, rfl⟩ := mem
      obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
      refine ⟨Ici a, ?_⟩
      rw [Set.compl_Ici, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim]
      exact iUnion _ (fun _ => measurableSet_Iic) fun n => Iic _
    | empty => exact ⟨empty, Set.compl_empty ▸ univ⟩
    | compl E _ h => exact ⟨h.2, (compl_compl E).symm ▸ h.1⟩
    | iUnion E hE h =>
      have meas : ∀ n, MeasurableSet (E n) := fun n => gen.ge _ (hE n)
      refine ⟨iUnion E meas fun n => (h n).1, ?_⟩
      rw [Set.compl_iUnion]
      exact iInter _ (fun n => (meas n).compl) fun n => (h n).2
  exact (both E (gen.le _ hE)).1

section Line
variable {L : Type*} [RkLat L]

theorem cell_ext {C C' : CellAlg ℝ L} (Ici : ∀ a, C.cell (Set.Ici a) = C'.cell (Set.Ici a))
    (Iic : ∀ a, C.cell (Set.Iic a) = C'.cell (Set.Iic a)) {E : Set ℝ} (hE : MeasurableSet E) :
    C.cell E = C'.cell E :=
  borel_induction (P := fun E => C.cell E = C'.cell E) Ici Iic (by rw [C.cell_empty, C'.cell_empty])
    (by rw [C.cell_univ, C'.cell_univ])
    (fun E hE h => by rw [C.cell_iUnion hE, C'.cell_iUnion hE, iSup_congr h])
    (fun E hE h => by rw [C.cell_iInter hE, C'.cell_iInter hE, iInf_congr h]) hE

theorem cell_Iio (C : CellAlg ℝ L) (a : ℝ) : C.cell (Set.Iio a) = ⨆ b > -a, C.cell (Set.Iic (-b)) := by
  refine le_antisymm ?_ (iSup₂_le fun b hb => cell_subset C measurableSet_Iic measurableSet_Iio
    (Set.Iic_subset_Iio.2 (neg_lt.1 hb)))
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictMono_tendsto a
  rw [← iUnion_Iic_eq_Iio_of_lt_of_tendsto lt lim, C.cell_iUnion fun _ => measurableSet_Iic]
  exact iSup_le fun n => le_iSup₂_of_le (-u n) (neg_lt_neg (lt n)) (by rw [neg_neg])
end Line

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {e φ : M.toPP.defEnd}

theorem im_smul {a : K} (ha : a ≠ 0) (φ : M.toPP.defEnd) : im (a • φ) = im φ :=
  le_antisymm (PP.Sub.mapEnd_smul_le a φ ⊤)
    ((congrArg im (inv_smul_smul₀ ha φ)).ge.trans (PP.Sub.mapEnd_smul_le a⁻¹ (a • φ) ⊤))

theorem ext_of_iSup {J : Type} {π : J → M.toPP.defEnd} (top : ⨆ j, im (π j) = ⊤) {u v : M.toPP.defEnd}
    (h : ∀ j, u * π j = v * π j) : u = v := by
  rw [← sub_eq_zero, ← im_eq_bot, im, ← top, FiniteLengthSystem.mapEnd_iSup]
  exact iSup_eq_bot.2 fun j => by rw [← im_mul, sub_mul, h, sub_self, im_eq_bot]

theorem mapEnd_le_of_rk {S T : M.Sub Unit} {α : Type*} {l : Filter α} [l.NeBot] {ψ : α → M.toPP.defEnd}
    (lim : Tendsto (fun n => FiniteLengthSystem.rk (φ - ψ n)) l (𝓝 0)) (h : ∀ n, S.mapEnd (ψ n) ≤ T) : S.mapEnd φ ≤ T := by
  refine FiniteLengthSystem.le_of_le_sup_small (T := fun n => im (φ - ψ n)) lim (.of_forall fun n => ?_)
  conv_lhs => rw [← add_sub_cancel (ψ n) φ]
  exact (PP.Sub.mapEnd_add_le _ _ S).trans (sup_le_sup (h n) (mapEnd_le_im _ S))

theorem commute_of_stab (he : e * e = e) (h₁ : Stab φ (im e)) (h₂ : Stab φ (im (1 - e))) : Commute e φ := by
  have image : e * (φ * e) = φ * e := (im_le_iff he).1 ((im_mul φ e).trans_le h₁)
  have kernel : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (im_le_iff (IsIdempotentElem.one_sub he)).1 ((im_mul φ _).trans_le h₂)
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, image, sub_eq_zero] at kernel
  exact kernel

theorem stab_im_of_commute (h : Commute e φ) : Stab φ (im e) := by
  rw [Stab, ← im_mul, ← h.eq]
  exact im_mul_le e φ

theorem stab_cell (C : CellAlg ℝ (M.Sub Unit)) (Ici : ∀ a, Stab φ (C.cell (Set.Ici a)))
    (Iic : ∀ a, Stab φ (C.cell (Set.Iic a))) {E : Set ℝ} (hE : MeasurableSet E) : Stab φ (C.cell E) := by
  refine borel_induction (P := fun E => Stab φ (C.cell E)) Ici Iic ?_ ?_ (fun E hE h => ?_) (fun E hE h => ?_) hE
  · rw [C.cell_empty]
    exact (PP.Sub.mapEnd_bot φ).le
  · rw [C.cell_univ]
    exact le_top
  · rw [C.cell_iUnion hE, Stab, FiniteLengthSystem.mapEnd_iSup]
    exact iSup_mono h
  · rw [C.cell_iInter hE]
    exact le_iInf fun n => (PP.Sub.mapEnd_mono φ (iInf_le _ n)).trans (h n)

end AbcFoundations.WittJets.CellCalculus
