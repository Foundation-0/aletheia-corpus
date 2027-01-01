import Continuum.BlockCoding
import UniversalDet.IterationRule

/- Adapted from UniversalDet.IterationResult. Row sizes are compared only from block boundaries. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet 
local notation "Ord" => UniversalDet.Ord

variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {D W : Z} {C : Coding D T}
  {b c j δ τ : Ord} {q : P} {φ : P → P} {g : Set P} {u : Set P → Set.Iio τ → P}

def Boundary (i : Ord) := ∃ j : Ord, i = 3 * j

structure Bundle (C : Coding D T) where
  atCut : ∀ j, j < T.endPt → ∀ g, g ∈ T.worlds → PrefixWorld C j g
  nested : ∀ i j, i ≤ j → ∀ hj : j < T.endPt, ∀ hi : i < T.endPt, ∀ g,
    ∀ hg : g ∈ T.worlds, (atCut i hi g hg).row.W ⊆ (atCut j hj g hg).row.W
  increasing : ∀ i j, Boundary i →  i ≤ j → ∀ hj : j < T.endPt, ∀ hi : i < T.endPt, ∀ g,
    ∀ hg : g ∈ T.worlds, (atCut i hi g hg).row.κ ≤ (atCut j hj g hg).row.κ

theorem quotient_condition (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Bundle C) (edge : Boundary b) (truth : T.DecidesNe) (hb : b < T.endPt)
    (B : PrefixData C b) (V : ValueTable C b u) (names : T.NamedList b q u)
    (short : ∀ g, ∀ hg : g ∈ T.worlds, T.proj b q ∈ g →
      τ < (worlds.atCut b hb g hg).row.κ)
    (desc : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i l, i ≤ l → T.sepLE b g (u g l) (u g i)) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      ∀ g ∈ T.worlds, T.proj b q ∈ g → m ∈ T.quotient b g ∧
        ∀ i, T.sepLE b g m (u g i) := by
  obtain ⟨G,hG,gate⟩ := projected_guards B V d a q
  apply list_bound C A d (fun _ hi => splice_ground d a hi) truth hb.le names desc
    (decisionTable B V A d a q) (merge_ground d a hb.le hG gate)
    (fun i hi g hg => (worlds.atCut i hi g hg).row)
  intro k hbk hk g hg hq
  let w := worlds.atCut k hk g hg
  have hτ := (short g hg hq).trans_le (worlds.increasing b k edge hbk hk hb g hg)
  apply list_indexed w.row.model w.row.inside
    (domainsAt a A w.row.model w.extendsGround w.generic hk) hτ
  obtain ⟨f,hf,hfun,hits⟩ := decidedListIn A a hb V names (worlds.atCut b hb g hg) hg hq
  exact ⟨f,worlds.nested b k hbk hk hb g hg hf,hfun,hits⟩

/-- Master with the trivial prefix through the jump. The only column
needed is an enumeration of the old prefix poset strictly below the
new closure cardinal, available in the model at c. -/
theorem master_condition (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (a : Alphabet C) (worlds : Bundle C) (edge : Boundary c) (hδ : δ ≤ b) (hbc : b < c) (hc : c < T.endPt)
    (top : ∀ j < T.endPt, T.read q j = ∅)
    (emptyTail : ∀ p i k, i ≤ k → k < T.endPt → T.read (T.proj i p) k = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (tbl : MasterTable C b c φ)
    (base : ∀ z ∈ tbl.base, ∃ s : P, C.code (T.proj b s) = z)
    (col : ∀ g, ∀ hg : g ∈ T.worlds,
      Column (worlds.atCut c hc g hg).row.W (worlds.atCut c hc g hg).row.κ tbl.base) :
    ∃ m, T.proj c m = T.proj c q ∧
      ∀ g ∈ T.worlds, m ∈ g → ∀ s, T.proj b s ∈ g → φ s ∈ g := by
  have hb := hbc.trans hc
  obtain ⟨G,hG,gate⟩ := image_code A d a hb tbl
  apply jump_master C A d hδ hbc hc.le top emptyTail mon jump tbl
    (merge_ground d a hb.le hG gate) (fun i hi g hg => (worlds.atCut i hi g hg).row)
  intro k hck hk g hg _
  let w := worlds.atCut k hk g hg
  apply image_indexed w.row.model w.row.inside
    (domainsAt a A w.row.model w.extendsGround w.generic hk) tbl
    (w.extendsGround tbl.base_mem) (w.extendsGround tbl.mem) _ w.generic.internal _ base
  · obtain ⟨α,hα,f,hf,hfun,hcov⟩ := col g hg
    exact ⟨α,hα.trans_le (worlds.increasing c k edge hck hk hc g hg),f,
      worlds.nested c k hck hk hc g hg hf,hfun,hcov⟩
  · intro s
    rw [w.generic.gate]
    exact and_iff_right (proj_earlier A emptyTail (hbc.le.trans hck) hk.le s)

end
end CanonicalContinuum.Flat.Shift
