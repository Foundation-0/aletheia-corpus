module
public import AbcConjecture.Preliminaries.WittJets.Carry

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Fil S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

namespace RFil

def vt (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] (i : ℕ) (x : S) : WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)

theorem coeff_wittSingle (i : ℕ) (x : S) (j : ℕ) : (vt p i x).coeff j = if j = i then x else 0 := by
  unfold vt
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, if_neg h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, if_pos rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, j = (k + 1) + i := ⟨j - i - 1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, if_neg (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k + 1) (Nat.succ_pos k)

theorem coeff_sum_wittSingle (a : WittVector p S) (k j : ℕ) :
    (∑ i ∈ Finset.range k, vt p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd : ∀ n, (∑ i ∈ Finset.range k, vt p i (a.coeff i)).coeff n = 0 ∨
        (vt p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, coeff_wittSingle]
      by_cases hn : n < k
      · right; rw [if_neg (by omega)]
      · left; rw [if_neg hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, coeff_wittSingle]
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos h, if_neg (by omega), if_pos (by omega), add_zero]
    · subst h; rw [if_neg (by omega), if_pos rfl, if_pos (by omega), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]

theorem truncate_sum (a : WittVector p S) (m : ℕ) : WittVector.truncate (m + 1) a =
    WittVector.truncate (m + 1) (∑ i ∈ Finset.range (m + 1), vt p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff_sum_wittSingle, if_pos i.isLt]

theorem frob_teich [CharP S p] (l : ℕ) (u : S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u ^ p ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]

theorem wittSingle_mul [CharP S p] (i l : ℕ) (u w : S) :
    vt p i u * vt p l w = vt p (i + l) (u ^ p ^ l * w ^ p ^ i) := by
  unfold vt
  rw [WittVector.iterate_verschiebung_mul, frob_teich, frob_teich, map_mul]

theorem inR_wittSingle {i : ℕ} {x : S} (hx : x ∈ Φ.F ((γ + i) * (p : ℤ) ^ i)) : InR Φ γ m (vt p i x) := by
  intro j _
  rw [coeff_wittSingle]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _

theorem inR_congr (ha : InR Φ γ m a)
    (h : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b) : InR Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj

def Z (n : ℕ) (x : WittVector p S) : Prop := ∀ j < n, x.coeff j = 0

theorem Z.mul [CharP S p] {i l : ℕ} {x y : WittVector p S} (hx : Z i x) (hy : Z l y) :
    Z (i + l) (x * y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have ey := WittVector.eq_iterate_verschiebung hy
  rw [ex, ey, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

theorem pow_Z [CharP S p] (h : a.coeff 0 = 1) (k : ℕ) : Z (k + 1) (a ^ p ^ k - 1) := by
  have hc : ∀ r : ℕ, WittVector.constantCoeff (a ^ r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    show WittVector.constantCoeff (a ^ p ^ 0 - 1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    have hg : Z 1 (∑ r ∈ Finset.range p, (a ^ p ^ k) ^ r) := by
      intro j hj
      obtain rfl : j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := Z.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this

end RFil

theorem ComponentsInFiltration.toR (hm : Monotone Φ.F) (ha : ComponentsInFiltration Φ γ m a) : InR Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) ^ j := by positivity
    linarith) (ha j hj)
theorem InR.toI (hm : Monotone Φ.F) (ha : InR Φ γ m a) : ComponentsInFiltration Φ (γ + m) m a := fun j hj =>
  hm (mul_le_mul_of_nonneg_right (by
    have : (j : ℤ) ≤ m := by exact_mod_cast hj
    linarith) (by positivity)) (ha j hj)
theorem InR.add (hm : Monotone Φ.F) (ha : InR Φ γ m a) (hb : InR Φ γ m b) : InR Φ γ m (a + b) := by
  intro j hj
  have key : ∀ {c : WittVector p S}, InR Φ γ m c → ComponentsInFiltration Φ (γ + j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have : (i : ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (ComponentsInFiltration.add (key ha) (key hb)) j le_rfl
theorem InR.sum (hm : Monotone Φ.F) {ι : Type*} {t : Finset ι} {c : ι → WittVector p S}
    (h : ∀ i ∈ t, InR Φ γ m (c i)) : InR Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact InR.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
theorem InR.mul [CharP S p] (hm : Monotone Φ.F) (ha : InR Φ γ m a) (hb : InR Φ δ m b) :
    InR Φ (γ + δ) m (a * b) := by
  refine RFil.inR_congr (a := (∑ i ∈ Finset.range (m + 1), RFil.vt p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m + 1), RFil.vt p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine InR.sum hm fun i hi => InR.sum hm fun l hl => ?_
    rw [RFil.wittSingle_mul]
    apply RFil.inR_wittSingle
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p ^ l)
    have h2 := Φ.pow (hb l hl') (p ^ i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← RFil.truncate_sum, ← RFil.truncate_sum]
theorem InR.pow [CharP S p] (hm : Monotone Φ.F) (ha : InR Φ 0 m a) (r : ℕ) : InR Φ 0 m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact ComponentsInFiltration.toR hm ComponentsInFiltration.one
  | succ r ih => rw [pow_succ]; simpa using InR.mul hm ih ha
theorem InR.act [CharP S p] (hm : Monotone Φ.F) {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, InR Φ γ m (z i)) (i : Fin n) :
    InR Φ γ m (act B z i) := by
  simp only [WittJetsTheory.act, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact InR.sum hm fun j _ => by simpa using InR.mul hm ((ComponentsInFiltration.cst hk (B i j)).toR hm) (hz j)
theorem pow_truncate [CharP S p] (h : a.coeff 0 = 1) :
    WittVector.truncate (m + 1) (a ^ p ^ m) = 1 := by
  have hz := RFil.pow_Z h m
  have : WittVector.truncate (m + 1) (a ^ p ^ m - 1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this

end WittJetsTheory
