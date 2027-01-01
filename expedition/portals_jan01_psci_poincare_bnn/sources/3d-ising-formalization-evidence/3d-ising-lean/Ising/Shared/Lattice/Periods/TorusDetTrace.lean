import Ising.Shared.Lattice.Periods.CubicPhiWalks

/-!
# Traces of powers of the adjacency matrix of the torus `(ℤ/L)³`

For `L ≥ 3` let `A_L` be the adjacency matrix of the torus `(ℤ/L)³` (`torusDetAdj L R`, with
entry `1` at `(a, b)` iff `s(a, b) ∈ infraEdges L`). The six neighbours `a ± e_i` of a site are
then distinct (`torusDetStep_injective`), so

* `torusDetAdj_apply`: `A_L a b = #{s | b = a + step s}`,
* `torusDetAdj_pow_apply`: `(A_L ^ m) a b` is the number of words of length `m` in the six
  steps of total displacement `b - a` on the torus,
* `torusDet_words_zero_eq`: for `m < L` a word of length `m` is closed on the torus iff it is
  closed on `ℤ³` (its displacement is `≡ 0` modulo `L` with coordinates of absolute value
  `≤ m < L`),
* `torusDet_trace_pow`: `tr (A_L ^ m) = L³ · u_m` for `m < L`, with `u_m = cubicReturn m`.
-/

namespace Ising3D

/-- The step of the torus `(ℤ/L)³` labelled by `s`: the reduction modulo `L` of the lattice
step `cubicReturnStep s`, i.e. `(i, true) ↦ e_i` and `(i, false) ↦ -e_i`. -/
def torusDetStep (L : ℕ) (s : Fin 3 × Bool) : InfraSite L := infraEmbed L (cubicReturnStep s)

/-- The adjacency matrix of the torus `(ℤ/L)³` over the ring `R`: the entry at `(a, b)` is `1`
if `s(a, b)` is a bond of the torus and `0` otherwise. -/
def torusDetAdj (L : ℕ) [NeZero L] (R : Type*) [CommRing R] :
    Matrix (InfraSite L) (InfraSite L) R :=
  Matrix.of fun a b ↦ if s(a, b) ∈ infraEdges L then 1 else 0

/-- The positive step in direction `i` is the unit vector `e_i`. -/
theorem torusDetStep_true (L : ℕ) (i : Fin 3) : torusDetStep L (i, true) = infraUnit L i := by
  simp [torusDetStep, cubicReturnStep, infraEmbed_unitVec]

/-- The negative step in direction `i` is `-e_i`. -/
theorem torusDetStep_false (L : ℕ) (i : Fin 3) :
    torusDetStep L (i, false) = -infraUnit L i := by
  have h : infraEmbed L (-unitVec i) = -infraEmbed L (unitVec i) := by
    rw [← zero_sub, infraEmbed_sub, infraEmbed_zero, zero_sub]
  simp [torusDetStep, cubicReturnStep, h, infraEmbed_unitVec]

/-- For `L ≥ 3` the six steps `±e_i` of the torus are pairwise distinct. -/
theorem torusDetStep_injective {L : ℕ} (hL : 3 ≤ L) : Function.Injective (torusDetStep L) := by
  have h1 : (1 : ZMod L) ≠ 0 := infra_one_ne_zero (by omega)
  have h2 : (1 : ZMod L) + 1 ≠ 0 := infra_two_ne_zero hL
  have hpp : ∀ i j : Fin 3, infraUnit L i = infraUnit L j → i = j := by
    intro i j h
    by_contra hne
    have h3 := congrFun h i
    rw [infraUnit_apply_self, infraUnit_apply_ne L hne] at h3
    exact h1 h3
  have hpm : ∀ i j : Fin 3, infraUnit L i ≠ -infraUnit L j := by
    intro i j h
    have h3 := congrFun h i
    rw [Pi.neg_apply, infraUnit_apply_self] at h3
    by_cases hij : i = j
    · subst hij
      rw [infraUnit_apply_self] at h3
      exact h2 (by linear_combination h3)
    · rw [infraUnit_apply_ne L hij, neg_zero] at h3
      exact h1 h3
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c <;>
    simp only [torusDetStep_true, torusDetStep_false, neg_inj] at h
  · rw [hpp i j h]
  · exact absurd h.symm (hpm j i)
  · exact absurd h (hpm i j)
  · rw [hpp i j h]

/-- For `L ≥ 3` the adjacency matrix counts the steps from `a` to `b`:
`A_L a b = #{s | b = a + step s}`. -/
theorem torusDetAdj_apply {L : ℕ} [NeZero L] (hL : 3 ≤ L) (R : Type*) [CommRing R]
    (a b : InfraSite L) :
    torusDetAdj L R a b = ∑ s, if b = a + torusDetStep L s then (1 : R) else 0 := by
  rw [torusDetAdj, Matrix.of_apply]
  have hone : ∀ s₀, b = a + torusDetStep L s₀ →
      (∑ s, if b = a + torusDetStep L s then (1 : R) else 0) = 1 := by
    intro s₀ hs₀
    rw [Finset.sum_eq_single s₀]
    · simp only [hs₀, ↓reduceIte]
    · intro s _ hs
      have hne : ¬ b = a + torusDetStep L s := fun hb ↦
        hs (torusDetStep_injective hL (add_left_cancel (hb.symm.trans hs₀)))
      simp only [hne, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ s₀) h
  by_cases h : s(a, b) ∈ infraEdges L
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi | hi⟩ := infraEdges_mk_mem_iff.1 h
    · exact (hone (i, true) (by rw [torusDetStep_true, hi])).symm
    · refine (hone (i, false) ?_).symm
      rw [torusDetStep_false, hi]
      abel
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun s _ ↦ ?_).symm
    have hne : ¬ b = a + torusDetStep L s := by
      intro hb
      apply h
      rw [infraEdges_mk_mem_iff]
      obtain ⟨i, c⟩ := s
      cases c
      · refine ⟨i, Or.inr ?_⟩
        rw [hb, torusDetStep_false]
        abel
      · exact ⟨i, Or.inl (by rw [hb, torusDetStep_true])⟩
    simp only [hne, ↓reduceIte]

/-- **Powers of the adjacency matrix count walks**: for `L ≥ 3`, the entry `(A_L ^ m) a b` is
the number of words of length `m` in the six steps whose total displacement on the torus is
`b - a`. -/
theorem torusDetAdj_pow_apply {L : ℕ} [NeZero L] (hL : 3 ≤ L) (R : Type*) [CommRing R]
    (m : ℕ) (a b : InfraSite L) :
    (torusDetAdj L R ^ m) a b = (cubicReturnWords (torusDetStep L) m (b - a) : R) := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_apply, cubicReturnWords_zero]
    by_cases h : a = b
    · subst h
      simp
    · have h' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm h)
      simp [h, h']
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, cubicReturnWords_succ]
    simp only [torusDetAdj_apply hL, ih, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 2
    abel

/-- The reduction modulo `L` commutes with finite sums. -/
theorem torusDet_embed_sum (L : ℕ) {ι : Type*} (t : Finset ι) (f : ι → Site) :
    infraEmbed L (∑ j ∈ t, f j) = ∑ j ∈ t, infraEmbed L (f j) :=
  map_sum (AddMonoidHom.mk' (infraEmbed L) (infraEmbed_add L)) f t

/-- A lattice vector whose coordinates have absolute value less than `L` reduces to zero
modulo `L` iff it is zero. -/
theorem torusDet_embed_eq_zero_iff {L : ℕ} {x : Site} (hx : ∀ i, |x i| < (L : ℤ)) :
    infraEmbed L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have h1 : ((x i : ℤ) : ZMod L) = 0 := congrFun h i
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.eq_zero_of_abs_lt_dvd h1 (hx i)
  · rintro rfl
    exact infraEmbed_zero L

/-- **Short closed walks on the torus do not wind**: for `m < L`, a word of length `m` in the
six steps is closed on the torus `(ℤ/L)³` iff it is closed on `ℤ³`. -/
theorem torusDet_words_zero_eq {L m : ℕ} (hm : m < L) :
    cubicReturnWords (torusDetStep L) m 0 = cubicReturn m := by
  rw [cubicReturnWords, cubicReturn]
  congr 1
  refine Finset.filter_congr fun w _ ↦ ?_
  simp only [torusDetStep]
  rw [← torusDet_embed_sum, torusDet_embed_eq_zero_iff]
  intro i
  exact lt_of_le_of_lt (cubicReturn_sum_abs_le w i) (by exact_mod_cast hm)

/-- The torus `(ℤ/L)³` has `L³` sites. -/
theorem torusDet_card_site (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  simp [ZMod.card]

/-- **Traces of powers of the adjacency matrix of the torus**: for `L ≥ 3` and `m < L`,
`tr (A_L ^ m) = L³ · u_m`, where `u_m` is the number of closed walks of length `m` on `ℤ³`
from the origin. -/
theorem torusDet_trace_pow {L : ℕ} [NeZero L] (hL : 3 ≤ L) (R : Type*) [CommRing R] {m : ℕ}
    (hm : m < L) : (torusDetAdj L R ^ m).trace = ((L ^ 3 * cubicReturn m : ℕ) : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, torusDetAdj_pow_apply hL, sub_self]
  rw [torusDet_words_zero_eq hm, Finset.sum_const, Finset.card_univ, torusDet_card_site,
    nsmul_eq_mul, Nat.cast_mul]

end Ising3D
