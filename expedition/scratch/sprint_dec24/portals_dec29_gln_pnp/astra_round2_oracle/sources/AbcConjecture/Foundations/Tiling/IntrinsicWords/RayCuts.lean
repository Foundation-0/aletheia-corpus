module

public import AbcConjecture.Foundations.Tiling.IntrinsicWords.NormalForm
public import AbcConjecture.Foundations.Tiling.IntrinsicWords.MeetsJoins

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.IntrinsicWords
open PP PP.Sub LengthRealization
variable {C R : Type} {r r' : HeightedRankFunction C R} (ρ : LengthRealization r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem high_option (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (le_high ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => le_high ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (le_high ρ a i)]

theorem low_option (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (low_le ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => low_le ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (low_le ρ b k)]

theorem high_unit (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem low_unit (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem le_of_belowC {u u₀ : C} (h : r.BelowC u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← rel_high_low ρ, ← rel_high_low ρ, high_option, high_option, high_unit, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← high_unit, rel_high_low]; exact ENNReal.coe_ne_top
  rw [← ρ.M.rel_sup_left, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.rel_sup_left, ρ.M.rel_sup_left] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem le_of_belowR {τ t₀ : R} (h : r.BelowR τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← rel_high_low ρ, ← rel_high_low ρ, low_option, low_option, low_unit, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low_unit, rel_high_low]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel_inf_right, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem rel_sup_ne_top (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.rel_sup_left, rel_one]; exact ENNReal.coe_ne_top

private theorem exists_cut : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  exists_isGLB_rel_inf_le ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (rel_sup_ne_top ρ k₀ _)

theorem isGLB_cut : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.cut k₀ γ c b) := by
  have h := (exists_cut ρ k₀ γ c b).imp fun _ => And.left
  rw [cut, dite_eq_left h]
  exact h.choose_spec

theorem cut_le {y : ℝ} (hy : 0 ≤ y) : ρ.cut k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (isGLB_cut ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem le_cut {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.cut k₀ γ c b :=
  (isGLB_cut ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem cut_approx {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, near⟩ := exists_cut ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := near ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(isGLB_cut ρ k₀ γ c b).unique hG]
    exact (ρ.M.rel_mono_left (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem cut_mono {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.cut k₀ γ c b ≤ ρ.cut k₀ γ c' b' :=
  le_cut ρ k₀ γ c' b' fun y hy => (cut_le ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monoU (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem rel_raise (h : r.Shifts) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.one k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.monoU ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.rel_sup_left, ρ.M.rel_sup_left, rel_one, rel_one] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.one k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, TwoSided.one,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem cut_left (h : r.Shifts) : IsGLB {A | ∃ b' < b, A = ρ.cut k₀ γ c b'} (ρ.cut k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ cut_mono ρ k₀ γ le_rfl hb.le, fun G hG => le_cut ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.one k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← rel_raise ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.rel_mono_left ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((cut_le ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : LengthRealization r')

theorem corr_U_sup_K (x : Tag C) :
    RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := RealizationWordCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [cols_ones, rows_isEmpty, pow_unit, low_unit] using h

theorem corr_inf_U_sup_K {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using corr_U_sup_K ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (corr_U_sup_K ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_cut {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut k₀ γ c b) ≤ ε n)
    (hYZ : ∀ n, Y n ⊆ Z n) (hZ : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.cut k₀ γ c b) +
      ρ.M.rel (ρ.cut k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_of_le (Finset.le_inf fun y hy => cut_le ρ k₀ γ c b (hZ n y hy)), add_zero]
  exact (ρ.M.rel_mono_left (inf_mono (hYZ n)) _).trans (hY n)

theorem corr_cut_cut : RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k₀) Unit (ρ.cut k₀ γ c b) (ρ'.cut k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY near using fun n => cut_approx ρ k₀ γ c b (pos n)
  choose Y' hY' near' using fun n => cut_approx ρ' k₀ γ c b (pos n)
  have hZ : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => corr_inf_U_sup_K ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_cut ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero near
      (fun _ => subset_union_left.trans (subset_insert _ _)) hZ)
    (tendsto_cut ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero near'
      (fun _ => subset_union_right.trans (subset_insert _ _)) hZ)
end cut

end AbcFoundations.Tiling.IntrinsicWords
