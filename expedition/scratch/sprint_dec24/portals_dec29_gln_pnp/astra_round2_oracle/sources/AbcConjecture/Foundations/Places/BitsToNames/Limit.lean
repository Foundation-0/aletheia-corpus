module

public import AbcConjecture.Foundations.Places.Alphabets.BitApproximants
import AbcConjecture.Foundations.Places.BitsToNames.NormalLaws
import AbcConjecture.Foundations.Places.JoinSpan.Span
import AbcConjecture.Foundations.Places.WordLimit.Words
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.BitsToIndicesExtension
open HCone LeveledPartitionParty ValLat

variable {I : Finset Name} {x x' : LeveledPartitionParty Name}

theorem pull_zero (k : ℕ) : (zero : LeveledPartitionParty Name).pull k = zero := by
  funext t
  by_cases ht : t ≤ 0
  · simp only [pull, zero, F, ht, ite_true]
  · simp only [pull, zero, F, ht, ite_false, ite_self]
    rfl

theorem chain_pull (hx : x.Chain) (k : ℕ) : (x.pull k).Chain := let ⟨_, h⟩ := hx.1; (pull_isOn k hx h).1

theorem oneChain_self (h : x.IsOn I) : OneChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩

theorem tendsto_norm_pull (hx : x.Chain) : Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendsto_entropyInner_pull hx hx (oneChain_self h)).sqrt
  simpa only [← h.norm_sq, fun k => (pull_isOn k hx h).2.norm_sq.symm, Real.sqrt_sq (LeveledPartitionParty.norm_nonneg _)] using lim

theorem abs_length_colSpan_sub_le {M : FiniteLengthSystem.{0} ℚ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (U V : κ → M.Sub Unit) : |FiniteLengthSystem.lg (colSpan v U) - FiniteLengthSystem.lg (colSpan v V)| ≤ ∑ i, d1 (U i) (V i) := by
  have half : ∀ U V : κ → M.Sub Unit, FiniteLengthSystem.lg (colSpan v U) - FiniteLengthSystem.lg (colSpan v V) ≤ ∑ i, d1 (U i) (V i) :=
    fun U V => (JoinSpan.length_colSpan_sub_le_rel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [d1_eq]; exact le_add_of_nonneg_right (rel_nonneg _ _))
  exact abs_sub_le_iff.2 ⟨half U V, by simpa only [d1_comm] using half V U⟩

variable (m : ModelOn Bit)

def limitFiltration (x : LeveledPartitionParty Name) : m.M.F := limUnder atTop fun k => m.F (x.pull k)

theorem tendsto_limitFiltration (hx : x.Chain) : Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limitFiltration m x)) :=
  haveI := Fil.complete (L := m.M.Sub Unit)
  (m.cauchySeq_pull hx).tendsto_limUnder

theorem limitFiltration_zero : limitFiltration m zero = m.F zero :=
  tendsto_nhds_unique (tendsto_limitFiltration m isLeveledPartitionPartyClass_chain.zero) (by simpa only [pull_zero] using tendsto_const_nhds)

theorem val_step_limitFiltration (hx : x.Chain) (ne : x ≠ zero) (b : ℝ) : val ((limitFiltration m x).step b) = normalTail x.norm b := by
  have pos : x.norm ≠ 0 := fun e => ne (hx.1.norm_eq_zero.1 e)
  refine Fil.val_step_eq_of_tendsto (L := m.M.Sub Unit) m.mass (tendsto_limitFiltration m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (continuousAt_normalTail pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((continuousAt_normalTail pos c).tendsto.comp
    ((tendsto_norm_pull hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.length_step_eq_normalTail isLeveledPartitionPartyClass_chain m.isModel (chain_pull hx k) c).symm

structure Approx (y : ℕ → LeveledPartitionParty Bit) (x : LeveledPartitionParty Name) : Prop where
  chain : x.Chain
  tendsto : Tendsto (fun k => m.F (y k)) atTop (𝓝 (limitFiltration m x))
  zero : x = zero → ∀ k, y k = zero

theorem approx_pull (hx : x.Chain) : Approx m (fun k => x.pull k) x :=
  ⟨hx, tendsto_limitFiltration m hx, fun e k => e ▸ pull_zero k⟩

variable {m} in
theorem Approx.tendsto_d1 {y : ℕ → LeveledPartitionParty Bit} (h : Approx m y x) (b : ℝ) :
    Tendsto (fun k => d1 ((m.F (y k)).step b) ((limitFiltration m x).step b)) atTop (𝓝 0) := by
  by_cases e : x = LeveledPartitionParty.zero
  · simpa only [h.zero e, e, limitFiltration_zero, d1_self] using tendsto_const_nhds
  refine Fil.tendsto_d1_step (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [val_step_limitFiltration m h.chain e]
  exact (continuousAt_normalTail (fun n => e (h.chain.1.norm_eq_zero.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)

theorem exists_approx_move {κ : Type} [Finite κ] {x : κ → LeveledPartitionParty Name} (hx : ∀ i, (x i).Chain)
    {g : Equiv.Perm (Omega Name)} (hg : IsRenaming g) : ∃ h : ℕ → Equiv.Perm (Omega Bit),
      (∀ k, IsRenaming (h k)) ∧ ∀ i, Approx m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := exists_common x fun i => (hx i).1
  obtain ⟨h, ren, lim⟩ := m.exists_move_pull (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => isLeveledPartitionPartyClass_chain.move (hx i) ⟨I, hI⟩
  refine ⟨h, ren, fun i => ⟨chain i, (tendsto_limitFiltration m (chain i)).congr_dist
    (lim _ (hx i) ((on i).mono_set Finset.subset_union_right)), fun e k => ?_⟩⟩
  have : x i = LeveledPartitionParty.zero := by
    rw [← (hx i).1.norm_eq_zero, ← (hx i).1.norm_move ⟨I, hI⟩, (chain i).1.norm_eq_zero, e]
  rw [this, pull_zero, move_zero]

theorem tendsto_length_colSpan {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {x : κ → LeveledPartitionParty Name}
    {y : κ → ℕ → LeveledPartitionParty Bit} (h : ∀ i, Approx m (y i) (x i)) (a : κ → ℝ) :
    Tendsto (fun k => FiniteLengthSystem.lg (colSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FiniteLengthSystem.lg (colSpan v fun i => (limitFiltration m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => abs_length_colSpan_sub_le v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendsto_d1 (a i)

theorem length_colSpan_limitFiltration_move {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → LeveledPartitionParty Name) (a : κ → ℝ)
    (g : Equiv.Perm (Omega Name)) (hx : ∀ i, (x i).Chain) (hg : IsRenaming g) :
    FiniteLengthSystem.lg (colSpan v fun i => (limitFiltration m ((x i).move g)).step (a i)) =
      FiniteLengthSystem.lg (colSpan v fun i => (limitFiltration m (x i)).step (a i)) := by
  obtain ⟨h, ren, approx⟩ := exists_approx_move m hx hg
  exact tendsto_nhds_unique ((tendsto_length_colSpan m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => chain_pull (hx i) k) (ren k))
    (tendsto_length_colSpan m v (fun i => approx_pull m (hx i)) a)

theorem tendsto_word {ι : Type} [Fintype ι] (w : FW ℚ ({x : LeveledPartitionParty Name // x.Chain} × ℝ) ι) :
    Tendsto (fun k => FiniteLengthSystem.lg (M := m.M) (w.eval (leveledPartitionPartyStepAtom LeveledPartitionParty.Chain fun x => m.F (x.pull k)))) atTop
      (𝓝 (FiniteLengthSystem.lg (M := m.M) (w.eval (leveledPartitionPartyStepAtom LeveledPartitionParty.Chain (limitFiltration m))))) := by
  obtain ⟨l, lip⟩ := w.lipschitz.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (abs_val_sub_le (L := m.M.Sub ι) _ _).trans (lip _ _ _)) ?_)
  simpa [leveledPartitionPartyStepAtom] using tendsto_list_sum l fun a _ => (approx_pull m a.1.2).tendsto_d1 a.2

theorem cholesky_entropyInner {N : Type} [Alphabet N] [DecidableEq N] {I : Finset N} {x x' : LeveledPartitionParty N}
    (hc : OneChain I x x') : x.norm ^ 2 = entropyInner I x x ∧ x.norm * (entropyInner I x x' / x.norm) = entropyInner I x x' ∧
      (entropyInner I x x' / x.norm) ^ 2 + √(entropyInner I x' x' - (entropyInner I x x' / x.norm) ^ 2) ^ 2 = entropyInner I x' x' := by
  have root : √(entropyInner I x x) = x.norm := by rw [← hc.1.norm_sq, Real.sqrt_sq x.norm_nonneg]
  exact root ▸ cholesky_factor_two (hc.1.norm_sq ▸ sq_nonneg _) (hc.2.1.norm_sq ▸ sq_nonneg _) (entropyInner_sq_le hc.1 hc.2.1)

theorem tendsto_entropyInner_div (hx : x.Chain) (hx' : x'.Chain) (hc : OneChain I x x') :
    Tendsto (fun k => entropyInner (Name.bits k I) (x.pull k) (x'.pull k) / (x.pull k).norm) atTop
      (𝓝 (entropyInner I x x' / x.norm)) := by
  by_cases e : x.norm = 0
  · have zero : ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(chain_pull hx k).1.norm_eq_zero, hx.1.norm_eq_zero.1 e, pull_zero]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendsto_entropyInner_pull hx hx' hc).div (tendsto_norm_pull hx) e

theorem chainNormal_limitFiltration : ChainNormal LeveledPartitionParty.Chain (limitFiltration m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law : ∀ k, Fil.law2 (m.F (x.pull k)) (m.F (x'.pull k)) = normalPair _ _ _ := fun k =>
    have h := cholesky_entropyInner (pull_oneChain k hx hx' hc)
    Fil.jointLaw_unique _ _ fun a b => (normalPair_quadrant _ _ _ a b).trans (m.normal _ _ _ (chain_pull hx k)
      (chain_pull hx' k) (pull_oneChain k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := cholesky_entropyInner hc
  rw [← normalPair_quadrant, normalPair_congr (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FiniteLengthSystem.val_eq_length, ← Fil.jointLaw_Ici_prod_Ici]
  congr 1
  refine measure_eq_of_tendsto_quadrant (l := atTop) (fun k => Fil.law2 (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendsto_word m ((FW.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [FW.eval, leveledPartitionPartyStepAtom] at word
    simp only [Fil.jointLaw_Ici_prod_Ici]
    exact word
  · have limq := tendsto_entropyInner_div hx hx' hc
    simp only [law]
    exact tendsto_integral_normalPair (tendsto_norm_pull hx) limq
      ((tendsto_entropyInner_pull hx' hx' (oneChain_self hc.2.1)).sub (limq.pow 2)).sqrt hf bound

theorem limitFiltration_add (I I' : Finset Name) (x x' : LeveledPartitionParty Name) (hx : x.Chain) (hx' : x'.Chain) (on : x.IsOn I)
    (on' : x'.IsOn I') (hd : Disjoint I I') : limitFiltration m (x.add x') = limitFiltration m x ⊞₂ limitFiltration m x' := by
  refine tendsto_nhds_unique (tendsto_limitFiltration m (isLeveledPartitionPartyClass_chain.add hx hx' on on' hd))
    (((continuous_box.tendsto _).comp ((tendsto_limitFiltration m hx).prodMk_nhds (tendsto_limitFiltration m hx'))).congr fun k => ?_)
  rw [pull_add]
  exact (m.add _ _ _ _ (chain_pull hx k) (chain_pull hx' k) (pull_isOn k hx on).2 (pull_isOn k hx' on').2
    (disjoint_bits k hd k)).symm

theorem productLaw_limitFiltration : ProductLaw LeveledPartitionParty.Chain (limitFiltration m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exists_formalWord_of_word hS
  obtain ⟨w', rfl, on'⟩ := exists_formalWord_of_word hT
  obtain ⟨v, hv⟩ := w.exists_tens w'
  have step : ∀ k {A : Finset Name} (x : LeveledPartitionParty Name) (a : ℝ), x.Chain → x.IsOn A →
      (m.F (x.pull k)).step a ∈ stepsOn LeveledPartitionParty.Chain m.F (Name.bits k A) :=
    fun k _ x a hx hA => ⟨_, a, chain_pull hx k, (pull_isOn k hx hA).2, rfl⟩
  have lim := tendsto_word m v
  rw [hv m.M.toPP] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendsto_word m w).mul (tendsto_word m w'))
  rw [hv m.M.toPP]
  exact m.prod _ _ (disjoint_bits k hd k) _ _ (on _ _ _ (step k)) (on' _ _ _ (step k))

end AbcFoundations.BitsToIndicesExtension
