module

public import AbcConjecture.Foundations.Places.PureIndexFunction
public import AbcConjecture.Foundations.Places.ClosedAction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem ValLat.exists_val_lt_of_isLUB {L : Type*} [Lattice L] [ValLat L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hv⟩ := ValLat.exists_isLUB dir ne
    ⟨val x, Set.forall_mem_image.2 fun a ha => ValLat.val_mono (h.1 ha)⟩
  obtain rfl : b = x := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hv.exists_between (sub_lt_self _ hε)
  exact ⟨n, hn, sub_lt_comm.1 lt⟩

namespace Closed
variable {T : Closed}

structure Stable (T : Closed) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.Bounded n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  pw : ∀ n ∈ P, ∀ ϑ, T.pw ϑ n ∈ P
  ne : P.Nonempty

theorem o_mem_L_unit : T.o ∈ T.L Unit := pow_unit T.o ▸ T.o_mem Unit
theorem o_mem_C_unit : T.o ∈ T.C Unit := T.L_le Unit o_mem_L_unit

theorem Bounded.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.Bounded n φ) (le : φ ≤ φ') : T.Bounded n φ' :=
  ⟨(uniformizerPow_anti le o_mem_C_unit).trans h.1, h.2.trans (uniformizerPow_anti (neg_le_neg le) o_mem_C_unit)⟩

theorem toReal_rel_eq_vol_sub {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι)
    (h : S' ≤ S) : (T.rel S S').toReal = T.toNormSys.vol S - T.toNormSys.vol S' := by
  rw [← idx_eq_vol hS hS', idx, T.rel_of_le h, ENNReal.toReal_zero, sub_zero]

theorem shift_pt (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.pw (-s) x.pt.1 := by
  rw [T.power_eq_shift, neg_neg]
  rfl

theorem Act.eq_app_of_isLUB {Γ : Type} [Group Γ] (a : T.Act Γ) (g : Γ) {I ι : Type} [Fintype ι] {f : I → T.Sub ι}
    {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι) (h : IsLUB (Set.range f) n)
    (h' : IsLUB (Set.range fun i => a.app g (f i)) n') : n' = a.app g n := by
  have back : a.app g (a.app g⁻¹ n') = n' := by rw [← a.mul _ _ _ hn', mul_inv_cancel, a.one _ hn']
  refine le_antisymm (h'.2 (Set.forall_mem_range.2 fun i => (a.le_iff g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  rw [← back]
  refine (a.le_iff g hn (a.mem _ _ hn')).2 (h.2 (Set.forall_mem_range.2 fun i => ?_))
  exact (a.le_iff g (hf i) (a.mem _ _ hn')).1 (back.symm ▸ h'.1 ⟨i, rfl⟩)

namespace Stable
variable {P : Set (T.Sub Unit)} (h : T.Stable P)
include h

theorem mem_closure {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.pw (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, h₀, le₀⟩ := ne
  obtain ⟨φ₀, hφ₀⟩ := h.bdd n₀ h₀
  obtain ⟨ψ, ψpos, hψ, hψ₀⟩ : ∃ ψ, 0 < ψ ∧ φ ≤ ψ ∧ φ₀ ≤ ψ :=
    ⟨max (max φ φ₀) 1, lt_max_of_lt_right one_pos, by simp, by simp⟩
  have bdd : ∀ n, n₀ ≤ n → n ≤ x.pt.1 → T.Bounded n ψ := fun n h₁ h₂ =>
    ⟨(uniformizerPow_anti hψ₀ o_mem_C_unit).trans (hφ₀.1.trans h₁), (h₂.trans hφ).trans (uniformizerPow_anti (neg_le_neg hψ) o_mem_C_unit)⟩
  let D : Set (T.L Unit) := {n | n.1 ∈ P ∧ n₀ ≤ n.1 ∧ n.1 ≤ x.pt.1}
  have dir : DirectedOn (· ≤ ·) D := fun a ha b hb =>
    ⟨a ⊔ b, ⟨h.sup _ ha.1 _ hb.1, ha.2.1.trans (le_sup_left : a.1 ≤ a.1 ⊔ b.1), sup_le ha.2.2 hb.2.2⟩,
      le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := by
    refine ⟨fun a ha => ha.2.2, fun b hb => lub b fun n hn le => ?_⟩
    have mem : (⟨n ⊔ n₀, h.mem _ (h.sup _ hn _ h₀)⟩ : T.L Unit) ∈ D := ⟨h.sup _ hn _ h₀, le_sup_right, sup_le le le₀⟩
    exact (le_sup_left : n ≤ n ⊔ n₀).trans (hb mem)
  have neD : D.Nonempty := ⟨⟨n₀, h.mem _ h₀⟩, h₀, le_rfl, le₀⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, ⟨hn, low, up⟩, lt⟩ :=
    ValLat.exists_val_lt_of_isLUB dir neD isLUB (by positivity : 0 < ε ^ 2 / (4 * ψ))
  obtain ⟨x', hx'⟩ := exists_point n.2 (bdd _ low up)
  rw [← hx'] at hn low up
  refine ⟨x', hn, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  refine (dist_sq_le_rel x x' (bdd _ le₀ le_rfl) (bdd _ low up)).trans_lt ?_
  rw [T.rel_of_le up, toReal_rel_eq_vol_sub x.pt.2 x'.pt.2 up, ENNReal.toReal_zero, add_zero,
    ← lt_div_iff₀' (by positivity), hx']
  exact lt

theorem geo_mem_closure {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    geo x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := Chain.isLUB_geo x x' hτ
  have mem : ∀ s : ℝ, (ShiftLat.shift (τ * s) x.pt ⊓ ShiftLat.shift (-(1 - τ) * s) x'.pt).1 ∈ P := fun s =>
    h.inf _ (shift_pt (τ * s) x ▸ h.pw _ hx _) _ (shift_pt (-(1 - τ) * s) x' ▸ h.pw _ hx' _)
  refine h.mem_closure (φ := max φ φ') ?_ ⟨_, mem 0, lub.1 ⟨0, rfl⟩⟩ fun b hb => lub.2 ?_
  · refine @lub.2 ⟨_, uniformizerPow_mem_L _ o_mem_L_unit⟩ ?_
    rintro _ ⟨s, rfl⟩
    rcases le_total s 0 with hs | hs
    · have := x.shift_mono (mul_nonpos_of_nonneg_of_nonpos hτ.1 hs)
      simp only [ShiftLat.shift_zero] at this
      exact (inf_le_left.trans this).trans (hφ.mono (le_max_left _ _)).2
    · have := x'.shift_mono (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sub_nonneg.2 hτ.2)) hs)
      simp only [ShiftLat.shift_zero] at this
      exact (inf_le_right.trans this).trans (hφ'.mono (le_max_right _ _)).2
  · rintro _ ⟨s, rfl⟩
    exact hb _ (mem s) (lub.1 ⟨s, rfl⟩)

theorem cconv_closure : IsClosedConvexNonempty (closure {x : T.X | x.pt.1 ∈ P}) := by
  refine ⟨isClosed_closure, ?_, ?_⟩
  · intro x hx x' hx' τ hτ
    obtain ⟨a, ha, galoisLimitsAndTwists_holds⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨a', ha', lima'⟩ := mem_closure_iff_seq_limit.1 hx'
    exact isClosed_closure.mem_of_tendsto (tendsto_geo galoisLimitsAndTwists_holds lima' tendsto_const_nhds (fun _ => hτ) hτ)
      (.of_forall fun i => h.geo_mem_closure (ha i) (ha' i) hτ)
  · obtain ⟨n, hn⟩ := h.ne
    obtain ⟨φ, hφ⟩ := h.bdd n hn
    obtain ⟨x, hx⟩ := exists_point (h.mem n hn) hφ
    exact ⟨x, subset_closure (hx ▸ hn :)⟩

theorem mem_closure_vol {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P}) (h0 : T.toNormSys.vol x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toNormSys.vol x'.pt.1 = 0} := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 hx
  have rank : ShiftLat.rank (T.L Unit) = 1 := Nat.cast_one
  have vol : Tendsto (fun i => (a i).vol) atTop (𝓝 0) := h0 ▸ (Chain.continuous_vol.tendsto x).comp lim
  refine mem_closure_of_tendsto (f := fun i => (a i).shift (-(a i).vol)) (b := atTop) ?_ (.of_forall fun i => ⟨?_, ?_⟩)
  · refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using vol.abs))
    refine (sq_le_sq₀ dist_nonneg (abs_nonneg _)).1 ?_
    rw [dist_comm, Chain.dist_shift_sq, rank]
    simp
  · exact (shift_pt _ _ ▸ h.pw _ (ha i) _ :)
  · change ((a i).shift (-(a i).vol)).vol = 0
    rw [Chain.vol_shift, rank, mul_one, add_neg_cancel]
end Stable

end Closed
end AbcFoundations
