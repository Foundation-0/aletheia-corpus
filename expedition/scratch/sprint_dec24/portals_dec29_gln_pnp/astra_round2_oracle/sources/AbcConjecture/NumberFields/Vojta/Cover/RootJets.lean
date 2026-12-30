module
public import AbcConjecture.NumberFields.Vojta.Cover.JetSpans
public import Mathlib

@[expose] public section

namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_iterate_verschiebung_of_lt (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem coeff_iterate_verschiebung_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem coeff_zero_iterate_frobenius [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def lowPart (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def highPart (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem lowPart_add_highPart (a : WittVector p S) (j : ℕ) : lowPart a j + highPart a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [lowPart, highPart, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [lowPart, highPart, WittVector.coeff_mk]; split_ifs <;> simp

theorem highPart_eq (a : WittVector p S) (j : ℕ) :
    highPart a j = (⇑WittVector.verschiebung)^[j] ((highPart a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [highPart, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      lowPart y j + (⇑WittVector.verschiebung)^[j] ((highPart y j).shift j + e) := by
    rw [iterate_map_add, ← highPart_eq, ← add_assoc, lowPart_add_highPart]
  rw [hsum, WittVector.coeff_add_of_disjoint, coeff_iterate_verschiebung_self, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [lowPart, highPart, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (coeff_iterate_verschiebung_of_lt _ hi)
    · exact Or.inl (by simp [lowPart, WittVector.coeff_mk, hi])

theorem coeff_zero_eval_congr (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem coeff_eval_lowPart [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (lowPart θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hδ0 : (highPart θ j).coeff 0 = 0 := by simp [highPart, WittVector.coeff_mk, hj]
  have hd : ((highPart θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, highPart, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (lowPart θ j) (highPart θ j)
  have key : g.eval θ = g.eval (lowPart θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (lowPart θ j) + k * highPart θ j) *
        (highPart θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← highPart_eq]
    conv_lhs => rw [← lowPart_add_highPart θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (lowPart θ j) + k * highPart θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hδ0, mul_zero, add_zero]
    exact coeff_zero_eval_congr _ (by simp [lowPart, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius, hd, hw]

end Witt

def rootBound (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * rootBound G c j

theorem rootBound_mono (G c : ℕ) : Monotone (rootBound G c) :=
  monotone_nat_of_le_succ fun j => by
    show rootBound G c j ≤ 2 * c + (G + 1) * rootBound G c j
    nlinarith [Nat.zero_le (rootBound G c j), Nat.zero_le G]

theorem rootJets_of (hs : SpanLaws) : RootJets := by
  intro G c n
  refine ⟨rootBound G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg hroot hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, mulS, -, int, addneg, mulI, -⟩ := hs p K n η S x
  have inMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → InSpan p K n x a z → InSpan p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have zeroIn : ∀ a : ℕ, InSpan p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have powIn : ∀ {a : ℕ} {z : WittVector p S}, InSpan p K n x a z → ∀ m : ℕ,
      InSpan p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powJ : ∀ {a : ℝ} {y : S}, y ∈ jetSpan p K n x a → ∀ m : ℕ, y ^ m ∈ jetSpan p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact mulS _ _ _ _ ih hy
  have sumIn : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, InSpan p K n x C (f k)) →
      InSpan p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (InSpan p K n x C) (fun a b ha hb => (addneg C a b ha hb).1) (zeroIn C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ jetSpan p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powJ h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ jetSpan p K n x (rootBound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show rootBound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hθ' : InSpan p K n x (rootBound G c i) (lowPart θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [lowPart, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [lowPart, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hev : InSpan p K n x (c + G * rootBound G c i : ℕ) (g.eval (lowPart θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine sumIn _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact inMono (by gcongr) (mulI _ _ _ _ (hg k) (powIn hθ' k))
      have hid := coeff_eval_lowPart (j := i + 1) g θ (by omega)
      rw [hroot] at hid
      simp only [WittVector.zero_coeff] at hid
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hθj : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (lowPart θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hid.symm - θ.coeff (i + 1) * hD
      rw [hθj]
      refine Submodule.neg_mem _ ?_
      have hm := mulS _ _ _ _ (hu0 (i + 1) hj) (hev (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * rootBound G c i) ≤ rootBound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * rootBound G c i
        nlinarith [Nat.zero_le (rootBound G c i)]
      calc _ = ((c + (c + G * rootBound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c hj.le) (main j hj)

theorem rootJets : RootJets := rootJets_of spanLaws

end AbcNumberFields.V.Cover
