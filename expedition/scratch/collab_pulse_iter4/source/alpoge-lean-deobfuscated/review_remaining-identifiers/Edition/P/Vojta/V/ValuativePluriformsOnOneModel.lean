/- Reading edition
Uses ultrafilter compactness and a model built from subset products to realize finitely
many valuatively regular pluriforms as regular on every chart localization.
-/

module
public import P.Vojta.G.GeneralTypeDegeneracyStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma isRegularOn_mono {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm2 k K n m}
    (hω : IsRegularOn2 k n m S ω) : IsRegularOn2 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private lemma exists_finset_isRegularOn {n m : ℕ} {S : Set K} {ω : PluriForm2 k K n m}
    (hω : IsRegularOn2 k n m S ω) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ IsRegularOn2 k n m (G : Set K) ω := by
  classical
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  refine ⟨Finset.univ.image c ∪
    Finset.univ.image (fun p : Fin t × Fin m × Fin n => z p.1 p.2.1 p.2.2), ?_, t, c, z, ?_, ?_,
    rfl⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
      exact hc a
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy
      exact hz _ _ _
  · intro a
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  · intro a e i
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, e, i), Finset.mem_univ _, rfl⟩)

private lemma exists_finset_isRegularOn_family {n m r : ℕ} {S : Set K}
    {ω : Fin r → PluriForm2 k K n m} (hω : ∀ i, IsRegularOn2 k n m S (ω i)) :
    ∃ G : Finset K, (G : Set K) ⊆ S ∧ ∀ i, IsRegularOn2 k n m (G : Set K) (ω i) := by
  classical
  choose G hGAux3 hG using fun i => exists_finset_isRegularOn (hω i)
  refine ⟨Finset.univ.biUnion G, ?_, fun i => isRegularOn_mono ?_ (hG i)⟩
  · intro y hy
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hy
    exact hGAux3 i hi
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hy⟩

private def ultralimitValuationSubring {ι : Type} (U : Ultrafilter ι) (O : ι → ValuationSubring K) :
    ValuationSubring K where
  carrier := {y | ∀ᶠ j in (U : Filter ι), y ∈ O j}
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun j => (O j).one_mem
  add_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun j => (O j).zero_mem
  neg_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => neg_mem h
  mem_or_inv_mem' := fun y =>
    (Ultrafilter.eventually_or (f := U)).mp
      (Filter.Eventually.of_forall fun j => (O j).mem_or_inv_mem y)

private lemma exists_finite_cover_valuation_subrings (P : Finset K → Prop)
    (hP : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
      ∃ G, P G ∧ (G : Set K) ⊆ O) :
    ∃ F : Finset (Finset K), (∀ G ∈ F, P G) ∧ ∀ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) → ∃ G ∈ F, (G : Set K) ⊆ O := by
  classical
  by_contra hNonzero
  have key : ∀ F : Finset (Finset K), ∃ O : ValuationSubring K,
      (∀ a : k, algebraMap k K a ∈ O) ∧ ∀ G ∈ F, P G → ¬ (G : Set K) ⊆ O := by
    intro F
    by_contra h
    push Not at h
    refine hNonzero ⟨F.filter P, fun G hG => (Finset.mem_filter.mp hG).2, fun O hO => ?_⟩
    obtain ⟨G, hGMem22, hPG, hSubMem8⟩ := h O hO
    exact ⟨G, Finset.mem_filter.mpr ⟨hGMem22, hPG⟩, hSubMem8⟩
  choose O hOSpec7 hO using key
  let U : Ultrafilter (Finset (Finset K)) := Ultrafilter.of Filter.atTop
  let L : ValuationSubring K := ultralimitValuationSubring U O
  obtain ⟨G, hPG, hGSpec⟩ := hP L fun a => Filter.Eventually.of_forall fun F => hOSpec7 F a
  have h1 : ∀ᶠ F in (U : Filter (Finset (Finset K))), (G : Set K) ⊆ O F := by
    have h : ∀ y ∈ G, ∀ᶠ F in (U : Filter (Finset (Finset K))), y ∈ O F := fun y hy => hGSpec hy
    exact ((Filter.eventually_all_finset G).mpr h).mono fun F hF y hy => hF y hy
  have h2 : ∀ᶠ F in (U : Filter (Finset (Finset K))), G ∈ F :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {G}).mono fun F hF => hF (Finset.mem_singleton_self G))
  obtain ⟨F, hOneLeF, hGMemF⟩ := (h1.and h2).exists
  exact hO F G hGMemF hPG hOneLeF

private noncomputable def bitProduct {N : ℕ} (g : Fin N → K) (b : ℕ) : K :=
  ∏ j : Fin N, if b.testBit j then g j else 1

private lemma bitProduct_zero {N : ℕ} (g : Fin N → K) : bitProduct g 0 = 1 := by
  simp [bitProduct]

private lemma bitProduct_two_pow {N : ℕ} (g : Fin N → K) (j : Fin N) :
    bitProduct g (2 ^ (j : ℕ)) = g j := by
  simp [bitProduct, Nat.testBit_two_pow, Fin.val_inj]

private lemma bitProduct_ne_zero {N : ℕ} {g : Fin N → K} (hg : ∀ j, g j ≠ 0) (b : ℕ) :
    bitProduct g b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  split_ifs
  · exact hg j
  · exact one_ne_zero

private lemma bitProduct_toggle_mul {N : ℕ} (g : Fin N → K) (b : ℕ) (j : Fin N) :
    bitProduct g (b ^^^ 2 ^ (j : ℕ)) * (if b.testBit j then g j else 1) =
      bitProduct g b * (if b.testBit j then 1 else g j) := by
  unfold bitProduct
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i : Fin N => if b.testBit i then g i else 1)
      (Finset.mem_univ j)]
  have hProdErase : ∏ i ∈ Finset.univ.erase j, (if (b ^^^ 2 ^ (j : ℕ)).testBit i then g i else 1) =
      ∏ i ∈ Finset.univ.erase j, (if b.testBit i then g i else 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : (j : ℕ) ≠ i := fun h => Finset.ne_of_mem_erase hi (Fin.ext h.symm)
    simp [Nat.testBit_xor, hij]
  rw [hProdErase]
  simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]
  cases b.testBit j <;> simp <;> ring

private lemma lt_two_pow_sub_one_add_one {N b : ℕ} (h : b < 2 ^ N) : b < 2 ^ N - 1 + 1 := by
  have := Nat.one_le_two_pow (n := N)
  omega

private noncomputable def bitProductModel (Y : ImportedModel k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) : ImportedModel k K where
  M := 2 ^ N - 1
  x := fun b => bitProduct g b
  x_zero := bitProduct_zero g
  x_ne := fun b => bitProduct_ne_zero hg b
  coordinatesGenerateField := by
    refine top_le_iff.mp (Y.coordinatesGenerateField ▸ IntermediateField.adjoin.mono _ _ _ ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hY i
    rw [← hj]
    refine ⟨⟨2 ^ (j : ℕ), lt_two_pow_sub_one_add_one (Nat.pow_lt_pow_right (by norm_num) j.2)⟩,
      ?_⟩
    exact bitProduct_two_pow g j

private lemma generator_or_inv_mem_bitProduct_chart (Y : ImportedModel k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1)) (j : Fin N) :
    (if (b : ℕ).testBit j then (g j)⁻¹ else g j) ∈ (bitProductModel Y g hg hY).chart2 b := by
  have hb : (b : ℕ) < 2 ^ N := by have := b.2; have := Nat.one_le_two_pow (n := N); omega
  let b' : Fin (2 ^ N - 1 + 1) := ⟨(b : ℕ) ^^^ 2 ^ (j : ℕ), lt_two_pow_sub_one_add_one
    (Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by norm_num) j.2))⟩
  have hmem : bitProduct g b' / bitProduct g b ∈ (bitProductModel Y g hg hY).chart2 b :=
    Algebra.subset_adjoin ⟨b', rfl⟩
  have hx := bitProduct_toggle_mul g b j
  have h0 := bitProduct_ne_zero hg b
  have hgApply := bitProduct_ne_zero hg b'
  split_ifs at hx ⊢ with hProbLower
  · rw [mul_one] at hx
    rw [← hx, div_mul_cancel_left₀ hgApply] at hmem
    exact hmem
  · rw [mul_one] at hx
    rw [hx, mul_div_cancel_left₀ _ h0] at hmem
    exact hmem

private lemma finset_subset_bitProduct_localRing (Y : ImportedModel k K) {N : ℕ} (g : Fin N → K)
    (hg : ∀ j, g j ≠ 0) (hY : ∀ i, ∃ j, g j = Y.x i) (b : Fin (2 ^ N - 1 + 1))
    (q : PrimeSpectrum ((bitProductModel Y g hg hY).chart2 b)) (O : ValuationSubring K)
    (hq : ∀ a : (bitProductModel Y g hg hY).chart2 b, a ∈ q.asIdeal → (a : K) ∈ O.nonunits)
    (G : Finset K) (hG : ∀ y ∈ G, y ≠ 0 → ∃ j, g j = y) (hSubMem8 : (G : Set K) ⊆ O) :
    (G : Set K) ⊆ (bitProductModel Y g hg hY).localRing2 b q := by
  have hOneNotMem : (1 : (bitProductModel Y g hg hY).chart2 b) ∉ q.asIdeal :=
    (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  intro y hy
  by_cases hy0 : y = 0
  · exact ⟨1, hOneNotMem, by simp [hy0]⟩
  obtain ⟨j, rfl⟩ := hG y (Finset.mem_coe.mp hy) hy0
  have hc := generator_or_inv_mem_bitProduct_chart Y g hg hY b j
  split_ifs at hc with hProbLower
  · refine ⟨⟨(g j)⁻¹, hc⟩, fun hmem => ?_, ?_⟩
    · rcases (ValuationSubring.inv_mem_nonunits_iff (A := O)).mp (hq _ hmem) with h | h
      · exact hg j h
      · exact h (hSubMem8 hy)
    · change (g j)⁻¹ * g j ∈ (bitProductModel Y g hg hY).chart2 b
      rw [inv_mul_cancel₀ (hg j)]
      exact one_mem _
  · exact ⟨1, hOneNotMem, by simpa using hc⟩

theorem model_regular_forms : ModelRegularForms := by
  intro k K _ _ _ n m r ω ⟨Y⟩ hω
  classical
  obtain ⟨F, hFReg, hFCover⟩ := exists_finite_cover_valuation_subrings (k := k)
    (fun G : Finset K => ∀ i, IsRegularOn2 k n m (G : Set K) (ω i)) fun O hO => by
      obtain ⟨G, hSubMem8, hG⟩ := exists_finset_isRegularOn_family fun i => hω i O hO
      exact ⟨G, hG, hSubMem8⟩
  let T : Finset K := (F.biUnion id ∪ Finset.univ.image Y.x).filter (· ≠ 0)
  let g : Fin T.card → K := fun j => (T.equivFin.symm j : K)
  have hg : ∀ j, g j ≠ 0 := fun j => (Finset.mem_filter.mp (T.equivFin.symm j).2).2
  have hT : ∀ y ∈ T, ∃ j, g j = y := fun y hy => ⟨T.equivFin ⟨y, hy⟩, by simp [g]⟩
  have hY : ∀ i, ∃ j, g j = Y.x i := fun i => hT _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), Y.x_ne i⟩)
  refine ⟨bitProductModel Y g hg hY, fun i b q => ?_⟩
  obtain ⟨O, hOImage, hONonunits⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := ((bitProductModel Y g hg hY).chart2 b).toSubring) q.asIdeal q.isPrime.ne_top
  obtain ⟨G, hGMem22, hSubMem8⟩ :=
    hFCover O fun a => hOImage (((bitProductModel Y g hg hY).chart2 b).algebraMap_mem a)
  refine isRegularOn_mono (finset_subset_bitProduct_localRing Y g hg hY b q O
    (fun a ha => hONonunits ⟨a, ha, rfl⟩) G (fun y hy hy0 => hT y (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨G, hGMem22, hy⟩), hy0⟩)) hSubMem8) (hFReg G hGMem22 i)

end ArithmeticCore.V.SchemeSetting2
