module

public import Mathlib

@[expose] public section

namespace AbcFoundations.Farkas

variable {V : Type*} [AddCommGroup V]

def NoGain (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem NoGain.exists_maximal {S : AddSubmonoid (V × ℝ)} (hS : NoGain S) :
    ∃ M, S ≤ M ∧ Maximal NoGain M := by
  refine zorn_le_nonempty₀ {M | NoGain M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, htN⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t htN

theorem exists_gain_of_notMem {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoGain M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hgain : ¬ NoGain (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [NoGain, not_forall, not_le] at hgain
  obtain ⟨ε, hmem, hε⟩ := hgain
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem mem_or_neg_mem {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoGain M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := exists_gain_of_notMem hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := exists_gain_of_notMem hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem NoGain.add_nonpos {M : AddSubmonoid (V × ℝ)} (hM : NoGain M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : NoGain M) (hall : ∀ v, ∃ t, (v, t) ∈ M)
include hM hall

theorem le_top_of_mem {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := hall (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.add_nonpos hu ht']⟩ h

omit hM in
theorem top_add_top_le {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have hv : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (hall v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (hall w) fun t' ht' => by linarith [hv t' ht']
  linarith

theorem top_superadditive (v w : V) : top M v + top M w ≤ top M (v + w) :=
  top_add_top_le hall fun _ _ h h' => le_top_of_mem hM hall (M.add_mem h h')

end Top

theorem top_neg {M : AddSubmonoid (V × ℝ)} (hM : Maximal NoGain M) (hall : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := top_add_top_le hall fun _ _ h h' => hM.prop.add_nonpos h h'
  have hge : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases mem_or_neg_mem hM (v, t) with h | h
    · exact absurd (le_top_of_mem hM.prop hall h) (not_le.2 ht)
    · linarith [le_top_of_mem hM.prop hall (v := -v) (t := -t) h]
  linarith

theorem NoGain.exists_additive {S : AddSubmonoid (V × ℝ)} (hS : NoGain S) (hall : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.exists_maximal
  have hallM : ∀ v, ∃ t, (v, t) ∈ M := fun v => (hall v).imp fun t ht => hSM ht
  have hadd : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := top_superadditive hM.prop hallM v w
    have h₂ := top_superadditive hM.prop hallM (-v) (-w)
    rw [← neg_add, top_neg hM hallM, top_neg hM hallM, top_neg hM hallM] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) hadd, fun v t h => le_top_of_mem hM.prop hallM (hSM h)⟩

end AbcFoundations.Farkas
