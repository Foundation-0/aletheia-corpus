module
public import AbcConjecture.Foundations.WittJets.ExactJets.ConditionalIndependence

@[expose] public section
open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.JetFrame
open JetTheory
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : FinitaryGLZModPow p m} {d : ℕ} {a : AA p m}

theorem mem_low : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem eq_sum_of_mem_low (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • eA l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [mem_low.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem fm_eq_sum_frame_coords (h : g.1.symm a ∈ low p m d) :
    fm ι a = fun ω => ∑ l : Fin d, g.1.symm a l * fm ι (JetTheory.fr g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → AA p m), fm ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, fm ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [form]
    | insert l s hl ih => simp only [Finset.sum_insert hl, form_add, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • JetTheory.fr g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, eq_sum_of_mem_low h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [form_smul]

theorem mem_low_of_in (hg : FinitaryGLRing.MemFiniteLevel g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [eq_sum_of_mem_low h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem low_eq_diag (hg : FinitaryGLRing.MemFiniteLevel g d) (hg' : FinitaryGLRing.MemFiniteLevel g⁻¹ d) : low p m d = diag g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_diag fun _ => le_rfl, ← mem_low]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨mem_low_of_in hg', fun h => g.1.apply_symm_apply a ▸ mem_low_of_in hg h⟩

theorem funOf_frame_names (hg : FinitaryGLRing.MemFiniteLevel g d) (hg' : FinitaryGLRing.MemFiniteLevel g⁻¹ d) :
    FunOf (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => fm ι (JetTheory.fr g l) ω) ∧
    FunOf (fun ω (l : Fin d) => fm ι (JetTheory.fr g l) ω) (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (eA l : AA p m) ∈ low p m d := fun l =>
    mem_low.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (block_names_is_coord ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← form_single, show form _ ι (Finsupp.single (l : ℕ) 1) = _ from fm_eq_sum_frame_coords (mem_low_of_in hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact form_dependsOn ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem exists_diag_of_fg {N : Sm p m} (h : N.FG) :
    ∃ (g : FinitaryGLZModPow p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = diag g j :=
  let ⟨d, hd⟩ := fg_iff_le_low.1 h
  let ⟨g, j, _, _, hj, e⟩ := exists_diag hd
  ⟨g, d, j, hj, e⟩

end AbcFoundations.WittJets.JetFrame
