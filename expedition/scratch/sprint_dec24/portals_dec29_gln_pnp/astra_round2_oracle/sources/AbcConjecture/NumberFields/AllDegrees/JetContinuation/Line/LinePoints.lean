import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.DigitsStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem smul_apply_zero {v : WittVec p} {l : ℕ} (c : Witt p) (h : v l = 0) : (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem congr_smul {v v' : WittVec p} {n : ℕ} (c : Witt p) (h : v.Congr n v') : (c • v).Congr n (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact Dvd.dvd.mul_left (h l) c

private theorem far_zero (v : WittVec p) : v (v.support.sup id + 1) = 0 := by
  by_contra h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))

theorem linePointsOf_of (digits : WittDigits) (zero : NearZeroEq) (cancel : LineCancel) (overLim : OverLimit)
    (words : WordsOfDigits) (ptc : PtCongr) (base : LineBase) (move : LineMove) (torus : LineTorus)
    (swb : SwapBase) (swc : SwapCommute) (swt : SwapTorus) (reach : UnimodularReach) : LinePointsOf := by
  intro lim ew fc p _ m Ω κ X _ ⟨O⟩
  have uniq : ∀ v j y y', GoodLine O v j y → GoodLine O v j y' → y = y' := fun v j y y' hy hy' =>
    zero _ y y' (cancel p m Ω κ X y y' (m + 1 - j) 0 (Nat.sub_le _ _) hy.1 hy'.1
      (by rw [hy.2, hy'.2]; exact Near.refl _ le_rfl))
  let line : WittVec p → ℕ → Ω.F := fun v j => @Classical.epsilon Ω.F ⟨0⟩ (GoodLine O v j)
  have line_eq : ∀ {v j y}, GoodLine O v j y → line v j = y := fun {v j y} hy =>
    uniq v j _ y (@Classical.epsilon_spec Ω.F (GoodLine O v j) ⟨y, hy⟩) hy
  have ptEq : ∀ v v' j, v 0 = 0 → v' 0 = 0 → v.Congr (m + 1) v' →
      O.pt ((p : Witt p) ^ (m + 1 - j) • v) = O.pt ((p : Witt p) ^ (m + 1 - j) • v') := fun v v' j h0 h0' hc =>
    ptc lim (words digits) p m Ω κ X O _ _ (smul_apply_zero _ h0) (smul_apply_zero _ h0') (congr_smul _ hc)
  let C : ℕ → Set (WittVec p) := fun i => {v | v 0 = 0 → v i = 0 → ∀ j ≤ m + 1, ∃ y, GoodLine O v j y ∧
    ∀ s : FinitaryGLZModPow p m, IsSwap s i → X.a s • y = y}
  have memC : ∀ i (v : WittVec p), v.Unimodular → v 0 = 0 → v i = 0 → v ∈ C i := by
    intro i v hu h0 hi
    have F0 : (0 : ℕ) ∈ ({0, i} : Finset ℕ) := by simp
    have Fi : i ∈ ({0, i} : Finset ℕ) := by simp
    refine reach ew fc p m {0, i} (C i) ?_ ?_ ?_ ?_ v hu ?_
    · intro a ha hF _ _ j hj
      exact ⟨X.ζ (ln a j), base lim p m Ω κ X O a j (hF 0 F0) ha hj,
        fun s hs => swb p m Ω κ X s i a j (hF 0 F0) (hF i Fi) hs⟩
    · intro v v' hv hvF hv'F hc _ _ j hj
      obtain ⟨y, hy, hs⟩ := hv (hvF 0 F0) (hvF i Fi) j hj
      exact ⟨y, ⟨hy.1, by rw [hy.2, ptEq v v' j (hvF 0 F0) (hv'F 0 F0) hc]⟩, hs⟩
    · intro g v hv hvF hg _ _ j hj
      obtain ⟨y, hy, hs⟩ := hv (hvF 0 F0) (hvF i Fi) j hj
      refine ⟨X.a g • y, move p m Ω κ X O g v j y (hvF 0 F0) (hg 0 F0).1 (hg 0 F0).2 hy, fun s hs' => ?_⟩
      rw [← mul_smul, ← map_mul, swc p m g s i hs' (hg 0 F0).1 (hg i Fi).1 (hg 0 F0).2 (hg i Fi).2, map_mul,
        mul_smul, hs s hs']
    · intro a t v hv hvF ha _ _ j hj
      obtain ⟨y, hy, hs⟩ := hv (hvF 0 F0) (hvF i Fi) j hj
      have ha0 : a ≠ 0 := fun e => ha (e ▸ F0)
      have hai : a ≠ i := fun e => ha (e ▸ Fi)
      obtain ⟨y', hy', ht⟩ := torus lim cancel overLim p m Ω κ X O a t v j y ha0 (hvF 0 F0) hj hy
      exact ⟨y', hy', fun s hs' => swt lim p m Ω κ X s i a t y y' hs' ha0 hai (hs s hs') ht⟩
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact h0
      · rw [Finset.mem_singleton.1 hf]; exact hi
  have good : ∀ v j, v 0 = 0 → v.Unimodular → j ≤ m + 1 → GoodLine O v j (line v j) := by
    intro v j h0 hu hj
    obtain ⟨y, hy, -⟩ := memC _ v hu h0 (far_zero v) h0 (far_zero v) j hj
    rw [line_eq hy]
    exact hy
  refine ⟨{
    toOrbitPoints := O
    line := line
    congr := ?_
    int := ?_
    line_move := ?_
    line_torus := ?_
    swap := ?_
    lives := ?_
    modular := ?_ }⟩
  · intro v v' j h0 h0' hu hj hc
    have hg := good v j h0 hu hj
    exact (line_eq (y := line v j) ⟨hg.1, by rw [hg.2, ptEq v v' j h0 h0' hc]⟩).symm
  · intro a j h0 ha hj
    exact line_eq (base lim p m Ω κ X O a j h0 ha hj)
  · intro g v j h0 hu hj hg0 hgh
    exact (line_eq (move p m Ω κ X O g v j _ h0 hg0 hgh (good v j h0 hu hj))).symm
  · intro a t v j ha h0 hu hj
    obtain ⟨y', hy', ht⟩ := torus lim cancel overLim p m Ω κ X O a t v j _ ha h0 hj (good v j h0 hu hj)
    rw [line_eq hy']
    exact ht
  · intro g i v j h0 hi hu hj hg
    obtain ⟨y, hy, hs⟩ := memC i v hu h0 hi h0 hi j hj
    rw [line_eq hy]
    exact hs g hg
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).1
  · intro v j h0 hu hj
    exact (good v j h0 hu hj).2

end AbcNumberFields.DegreeFree.Continued.Line
