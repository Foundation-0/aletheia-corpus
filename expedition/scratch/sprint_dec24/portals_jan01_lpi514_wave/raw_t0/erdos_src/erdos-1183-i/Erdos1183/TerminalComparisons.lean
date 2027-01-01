import Erdos1183.TerminalLocalQuery
import Erdos1183.TerminalLists
import Erdos1183.TerminalTransverse

/-! A bounded list of joint tests plus one family of arbitrary-step
two-row tests supplies the entire full-letter comparison. -/

namespace Erdos1183.Terminal.Run
open Finset Giant Growth Word
open scoped Classical
noncomputable section

variable {γ : Type*} {W : ℤ → γ} {v p u : RunRow}
variable {S U : Finset ℕ} {R : Recipe} {P : Plan} {σ : Scope}
variable {M K V n i : ℕ}

def Eligible (P : Plan) (v p u : RunRow) :=
  P.Allowed p.step ∧ P.Allowed u.step ∧
  0 < p.gaps ∧ 0 < u.gaps ∧ p.gaps ≤ v.gaps ∧ u.gaps ≤ v.gaps

def Paired (P : Plan) (v p u : RunRow) (M : ℕ) (W : ℤ → γ) (S : Finset ℕ) :=
  PairCount W S M [v,p,u] p u P.deficit (P.threshold v.gaps) (P.wins M v.gaps) ∧
  JointWins S W v p u M (P.wins M v.gaps) P.rare P.deficit (P.threshold v.gaps)

def Across (P : Plan) (v p : RunRow) (M : ℕ) (S : Finset ℕ) :=
  (success S M [v,p]).card ≤ P.wins M v.gaps

structure Comparisons (P : Plan) (v : RunRow) (M : ℕ) (W : ℤ → γ) (S : Finset ℕ) : Prop where
  paired : ∀ p u : RunRow, Eligible P v p u → Paired P v p u M W S
  across : ∀ p : RunRow, P.ratio*P.d ≤ p.step ∧ p.gaps = 2*P.b → Across P v p M S

def BandComparisons (R : Recipe) (i : ℕ) (S : Finset ℕ) (W : ℤ → γ) :=
  ∀ v, (R.plan i).Main v → ∀ M, R.floor i ≤ M → M < R.limit i →
    Comparisons (R.plan i) v M W S

theorem Paired.vacant (P : Plan) (W : ℤ → γ)
    (h : ∀ j, j ∉ success S M [v,p,u]) : Paired P v p u M W S := by
  have he : success S M [v,p,u] = ∅ := eq_empty_iff_forall_notMem.mpr h
  exact ⟨⟨fun j hj => (h j hj).elim,by simp [he]⟩,Or.inl (by simp [he])⟩

theorem Across.vacant (P : Plan) (h : ∀ j, j ∉ success S M [v,p]) :
    Across P v p M S := by
  have he : success S M [v,p] = ∅ := eq_empty_iff_forall_notMem.mpr h
  simp [Across,he]

theorem Comparisons.vacant (P : Plan) (W : ℤ → γ)
    (h : ∀ j ≤ M, ¬ v.sites j ⊆ S) : Comparisons P v M W S := by
  refine ⟨fun _ _ _ => Paired.vacant P W ?_,fun _ _ => Across.vacant P ?_⟩ <;>
    exact fun j hj => h _ (mem_success.mp hj).1 ((mem_success.mp hj).2 _ (by simp))

theorem eligible (hb : 0 < R.b) (hv : (R.plan i).Main v)
    (hp : (R.plan i).Allowed p.step) (hu : (R.plan i).Allowed u.step)
    (ht : (R.plan i).r v.gaps ≤ p.gaps+(R.plan i).m v.gaps)
    (hs : (R.plan i).r v.gaps ≤ u.gaps+(R.plan i).m v.gaps)
    (ha : p.gaps ≤ v.gaps) (hc : u.gaps ≤ v.gaps) : Eligible (R.plan i) v p u := by
  have hh : 2*R.b ≤ v.gaps := hv.2.1
  change v.gaps-v.gaps/20 ≤ p.gaps+4*v.gaps/5 at ht
  change v.gaps-v.gaps/20 ≤ u.gaps+4*v.gaps/5 at hs
  exact ⟨hp,hu,by omega,by omega,ha,hc⟩

theorem BandComparisons.full (h : BandComparisons R i S W)
    (a : R.Valid) (hi : i ∈ R.bands) (hk : 0 < K) (hb : 0 < R.b)
    (hg : R.GridTests i K V W S) :
    (R.plan i).FullTests (a.scope hi) S W := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun d hd => hg.cap d hd 1 d (hk.trans_le (le_max_left _ _)) (one_mul _)
  · intro v hv M hm hl p u hp hu ht hs ha hc _
    exact ((h v hv M hm hl).paired p u (eligible hb hv hp hu ht hs ha hc)).2
  · intro v hv M hm hl b e he
    exact Or.inl ((h v hv M hm hl).across ⟨b,e,_⟩ ⟨he,rfl⟩)
  · intro v hv M hm hl p u hp hu ht hs ha hc _
    exact ((h v hv M hm hl).paired p u (eligible hb hv hp hu ht hs ha hc)).1
  intro v hv M hm hl b e he
  exact Or.inl ((h v hv M hm hl).across ⟨b,e,_⟩ ⟨he,rfl⟩)

end
end Erdos1183.Terminal.Run
