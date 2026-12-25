import Conjectures.RandomCayleyIndependence.ForbiddenSumsCode
import Conjectures.RandomCayleyIndependence.ForbiddenSumsDesign
import Conjectures.RandomCayleyIndependence.ForbiddenSumsDecode
import Conjectures.RandomCayleyIndependence.ForbiddenSumsHybrid

/-!
# Forbidden sums: seed merging and reconstruction

For a seeded family of linear maps built from a weak design and a code with small agreement,
a predictor of one coordinate with advantage `2h` bounds the size of the domain by
`2 p^(r-1) / h^3` (Trevisan-style reconstruction, `FORBIDDEN-SUMS.md` Section 1).
-/
open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

section merge

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {ℓ : ℕ}

/-- Replace the bits of a seed on the range of a row by `v`. -/
noncomputable def mrg (f : Fin ℓ → Idx) (yo : Idx → Bool) (v : Fin ℓ → Bool) : Idx → Bool :=
  Function.extend f v yo

lemma mrg_apply (f : Fin ℓ → Idx) (hf : Function.Injective f) (yo : Idx → Bool)
    (v : Fin ℓ → Bool) (b : Fin ℓ) : mrg f yo v (f b) = v b :=
  hf.extend_apply v yo b

lemma mrg_apply_of_not (f : Fin ℓ → Idx) (yo : Idx → Bool) (v : Fin ℓ → Bool) (k : Idx)
    (hk : ¬ ∃ b, f b = k) : mrg f yo v k = yo k :=
  Function.extend_apply' v yo k hk

/-- Seeds whose bits on the range of `f` vanish. -/
noncomputable def zeroOn (f : Fin ℓ → Idx) : Finset (Idx → Bool) :=
  univ.filter fun yo => ∀ b, yo (f b) = false

lemma mrg_left (f : Fin ℓ → Idx) (hf : Function.Injective f) (y : Idx → Bool) :
    mrg f (mrg f y (fun _ => false)) (fun b => y (f b)) = y := by
  funext k
  by_cases hk : ∃ b, f b = k
  · obtain ⟨b, rfl⟩ := hk
    simp [mrg_apply f hf]
  · simp [mrg_apply_of_not f _ _ k hk]

lemma sum_seed_eq (f : Fin ℓ → Idx) (hf : Function.Injective f) {β : Type*} [AddCommMonoid β]
    (F : (Idx → Bool) → β) :
    ∑ y, F y = ∑ yo ∈ zeroOn f, ∑ v : Fin ℓ → Bool, F (mrg f yo v) := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun y _ => (mrg f y (fun _ => false), fun b => y (f b)))
    (fun q _ => mrg f q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro y _
    simp only [zeroOn, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
    intro b
    exact mrg_apply f hf _ _ b
  · intro q _
    exact Finset.mem_univ _
  · intro y _
    exact mrg_left f hf y
  · intro q hq
    simp only [zeroOn, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      and_true] at hq
    ext1
    · funext k
      by_cases hk : ∃ b, f b = k
      · obtain ⟨b, rfl⟩ := hk
        simp [mrg_apply f hf, hq b]
      · simp [mrg_apply_of_not f _ _ k hk]
    · funext b
      simp [mrg_apply f hf]
  · intro y _
    simp only [mrg_left f hf]

lemma card_seed_eq (f : Fin ℓ → Idx) (hf : Function.Injective f) :
    Fintype.card (Idx → Bool) = (zeroOn f).card * 2 ^ ℓ := by
  have := sum_seed_eq f hf (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at this
  simpa [Fintype.card_fun] using this

end merge

section reconstruct

variable {p : ℕ} [Fact p.Prime] {d r ℓ : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

/-- The seeded linear map. -/
def outMap (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx) (y : Idx → Bool)
    (x : Fin d → ZMod p) : Fin r → ZMod p :=
  fun i => a (fun b => y (e i b)) ⬝ᵥ x

/-- Coordinates of row `i` meeting row `j`. -/
def overlapSet (e : Fin r → Fin ℓ → Idx) (i j : Fin r) : Finset (Fin ℓ) :=
  univ.filter fun b => ∃ b', e i b = e j b'

lemma outMap_dep (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx)
    (i j : Fin r) (hi : Function.Injective (e i)) (yo : Idx → Bool) (x : Fin d → ZMod p)
    (v v' : Fin ℓ → Bool) (hv : ∀ b ∈ overlapSet e i j, v b = v' b) :
    outMap a e (mrg (e i) yo v) x j = outMap a e (mrg (e i) yo v') x j := by
  unfold outMap
  congr 2
  funext b
  by_cases hb : ∃ b', e i b' = e j b
  · obtain ⟨b', hb'⟩ := hb
    rw [← hb', mrg_apply _ hi, mrg_apply _ hi]
    exact hv b' (by simp only [overlapSet, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨b, hb'⟩)
  · rw [mrg_apply_of_not _ _ _ _ hb, mrg_apply_of_not _ _ _ _ hb]

/-- Good seeds for the reconstruction: a seed `yo` vanishing on the row. -/
lemma exists_fixed_seed (e : Fin r → Fin ℓ → Idx) (i : Fin r) (hinj : Function.Injective (e i))
    (F : (Idx → Bool) → ℝ) (c : ℝ)
    (hF : c * Fintype.card (Idx → Bool) ≤ ∑ y, F y) :
    ∃ yo ∈ zeroOn (e i), c * 2 ^ ℓ ≤ ∑ v : Fin ℓ → Bool, F (mrg (e i) yo v) := by
  classical
  have h1 := sum_seed_eq (e i) hinj F
  have h2 := card_seed_eq (e i) hinj
  have hne : (zeroOn (e i)).Nonempty :=
    ⟨fun _ => false, by simp [zeroOn]⟩
  have : ∑ yo ∈ zeroOn (e i), c * 2 ^ ℓ ≤
      ∑ yo ∈ zeroOn (e i), ∑ v : Fin ℓ → Bool, F (mrg (e i) yo v) := by
    rw [← h1, Finset.sum_const, nsmul_eq_mul]
    calc ((zeroOn (e i)).card : ℝ) * (c * 2 ^ ℓ) = c * ((zeroOn (e i)).card * 2 ^ ℓ) := by ring
      _ = c * Fintype.card (Idx → Bool) := by
        rw [h2]; push_cast; ring
      _ ≤ _ := hF
  obtain ⟨yo, hyo, h⟩ := Finset.exists_le_of_sum_le hne this
  exact ⟨yo, hyo, h⟩

lemma tables (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx)
    (hdes : IsDesign e) (i : Fin r) (yo : Idx → Bool) :
    ∃ (Tau : Finset (Fin r → (Fin ℓ → Bool) → ZMod p))
      (τ : (Fin d → ZMod p) → Fin r → (Fin ℓ → Bool) → ZMod p),
      Tau.card ≤ p ^ (r - 1) ∧ (∀ x, τ x ∈ Tau) ∧
        ∀ x v (k : Fin r), k < i → τ x k v = outMap a e (mrg (e i) yo v) x k := by
  classical
  have hinj := hdes.1 i
  let Tj : Fin r → Finset ((Fin ℓ → Bool) → ZMod p) := fun j =>
    univ.image (fun φ : (↥(overlapSet e i j) → Bool) → ZMod p =>
      fun v : Fin ℓ → Bool => φ (fun b => v b.1))
  have hTj : ∀ j, (Tj j).card ≤ p ^ (2 ^ (overlapSet e i j).card) := by
    intro j
    calc (Tj j).card ≤ (univ : Finset ((↥(overlapSet e i j) → Bool) → ZMod p)).card :=
          Finset.card_image_le
      _ = p ^ (2 ^ (overlapSet e i j).card) := by
        simp [ZMod.card]
  let τ : (Fin d → ZMod p) → Fin r → (Fin ℓ → Bool) → ZMod p := fun x j v =>
    if j < i then outMap a e (mrg (e i) yo v) x j else 0
  refine ⟨Fintype.piFinset fun j => if j < i then Tj j else {0}, τ, ?_, ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    calc ∏ j, (if j < i then Tj j else {0} : Finset ((Fin ℓ → Bool) → ZMod p)).card
        ≤ ∏ j : Fin r, (if j < i then p ^ (2 ^ (overlapSet e i j).card) else 1) := by
          refine Finset.prod_le_prod fun j _ => ?_
          by_cases hj : j < i
          · simp only [hj, ↓reduceIte]; exact hTj j
          · simp [hj]
      _ = ∏ j ∈ univ.filter (fun j : Fin r => j < i), p ^ (2 ^ (overlapSet e i j).card) := by
          rw [Finset.prod_filter]
      _ = p ^ ∑ j ∈ univ.filter (fun j : Fin r => j < i), 2 ^ (overlapSet e i j).card := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ p ^ (r - 1) := by
          refine Nat.pow_le_pow_right (Fact.out : p.Prime).pos ?_
          exact hdes.2 i
  · intro x
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j < i
    · simp only [hj, ↓reduceIte]
      rw [Finset.mem_image]
      refine ⟨fun w => outMap a e (mrg (e i) yo (fun b => if h : b ∈ overlapSet e i j then w ⟨b, h⟩ else false)) x j, Finset.mem_univ _, ?_⟩
      funext v
      simp only [τ, hj, ↓reduceIte]
      symm
      apply outMap_dep a e i j hinj yo x
      intro b hb
      simp [hb]
    · simp only [hj, ↓reduceIte, Finset.mem_singleton, τ]
      rfl
  · intro x v k hk
    simp [τ, hk]

/-- **Reconstruction.** A predictor of one output coordinate from the earlier coordinates and
the seed, with advantage `2h`, forces the set `U` to be small. -/
theorem reconstruct (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx)
    (hdes : IsDesign e) (η h : ℝ) (hh : 0 < h) (hh1 : h ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ h ^ 2 / 2)
    (hcode : ∀ m : Fin d → ZMod p, m ≠ 0 →
      ((univ.filter fun u => a u ⬝ᵥ m = 0).card : ℝ)
        ≤ (1 / p + η) * Fintype.card (Fin ℓ → Bool))
    (U : Finset (Fin d → ZMod p)) (i : Fin r)
    (g : (Idx → Bool) → (Fin r → ZMod p) → ZMod p)
    (hsucc : (1 / (p : ℝ) + 2 * h) * Fintype.card (Idx → Bool) * U.card ≤
      ∑ y, ((U.filter fun x =>
        outMap a e y x i = g y (trunc i.val (outMap a e y x))).card : ℝ)) :
    (U.card : ℝ) * h ^ 3 ≤ 2 * (p : ℝ) ^ (r - 1) := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hinj := hdes.1 i
  obtain ⟨yo, -, hyoS⟩ := exists_fixed_seed e i hinj
    (fun y => ((U.filter fun x =>
        outMap a e y x i = g y (trunc i.val (outMap a e y x))).card : ℝ))
    ((1 / (p : ℝ) + 2 * h) * U.card) (by
      calc _ = (1 / (p : ℝ) + 2 * h) * Fintype.card (Idx → Bool) * U.card := by ring
        _ ≤ _ := hsucc)
  obtain ⟨Tau, τ, hTau, hτTau, hτ⟩ := tables a e hdes i yo
  set yv : (Fin ℓ → Bool) → (Idx → Bool) := fun v => mrg (e i) yo v with hyv
  have hz : ∀ v x, outMap a e (yv v) x i = a v ⬝ᵥ x := by
    intro v x
    simp only [outMap, hyv]
    congr 2
    funext b
    exact mrg_apply _ hinj _ _ b
  set pre : (Fin r → (Fin ℓ → Bool) → ZMod p) → (Fin ℓ → Bool) → (Fin r → ZMod p) :=
    fun τ' v k => if k.val < i.val then τ' k v else 0 with hpre
  set W : (Fin r → (Fin ℓ → Bool) → ZMod p) → (Fin ℓ → Bool) → ZMod p :=
    fun τ' v => g (yv v) (pre τ' v) with hW
  have hpre' : ∀ x v, trunc i.val (outMap a e (yv v) x) = pre (τ x) v := by
    intro x v
    funext k
    simp only [trunc, hpre]
    by_cases hk : k.val < i.val
    · simp only [hk, ↓reduceIte]
      exact (hτ x v k hk).symm
    · simp [hk]
  set N : ℝ := (Fintype.card (Fin ℓ → Bool) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos
  have hNeq : N = 2 ^ ℓ := by simp [hN]
  set agr : (Fin d → ZMod p) → ℝ := fun x =>
    ((univ.filter fun v : Fin ℓ → Bool => a v ⬝ᵥ x = W (τ x) v).card : ℝ) with hagr
  have hsum : (1 / (p : ℝ) + 2 * h) * U.card * N ≤ ∑ x ∈ U, agr x := by
    rw [hNeq]
    refine hyoS.trans (le_of_eq ?_)
    simp only [hagr, Finset.card_filter]
    push_cast
    refine Eq.trans Finset.sum_comm ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [hyv] at hz hpre'
    rw [hz, hpre']
  set Good : Finset (Fin d → ZMod p) := U.filter fun x => (1 / (p : ℝ) + h) * N < agr x with hGood
  have hagr_le : ∀ x, agr x ≤ N := by
    intro x
    simp only [hagr]
    rw [hN]
    have := Finset.card_filter_le (univ : Finset (Fin ℓ → Bool))
      (fun v : Fin ℓ → Bool => a v ⬝ᵥ x = W (τ x) v)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  have hGoodU : (U.card : ℝ) * h ≤ Good.card := by
    have h1 : ∑ x ∈ U, agr x ≤ Good.card * N + (U.card - Good.card) * ((1 / (p : ℝ) + h) * N) := by
      rw [← Finset.sum_filter_add_sum_filter_not U (fun x => (1 / (p : ℝ) + h) * N < agr x)]
      have e1 : ∑ x ∈ U.filter (fun x => (1 / (p : ℝ) + h) * N < agr x), agr x ≤ Good.card * N := by
        calc _ ≤ ∑ x ∈ U.filter (fun x => (1 / (p : ℝ) + h) * N < agr x), N :=
              Finset.sum_le_sum fun x _ => hagr_le x
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have e2 : ∑ x ∈ U.filter (fun x => ¬ (1 / (p : ℝ) + h) * N < agr x), agr x
          ≤ (U.card - Good.card) * ((1 / (p : ℝ) + h) * N) := by
        calc _ ≤ ∑ x ∈ U.filter (fun x => ¬ (1 / (p : ℝ) + h) * N < agr x),
              (1 / (p : ℝ) + h) * N :=
              Finset.sum_le_sum fun x hx => not_lt.1 (Finset.mem_filter.1 hx).2
          _ = _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            have h6 : Good.card + (U.filter (fun x => ¬ (1 / (p : ℝ) + h) * N < agr x)).card
                = U.card := by
              rw [hGood]; exact Finset.card_filter_add_card_filter_not _
            have h3 : (U.filter (fun x => ¬ (1 / (p : ℝ) + h) * N < agr x)).card
                = U.card - Good.card := by omega
            rw [h3, Nat.cast_sub (by rw [hGood]; exact Finset.card_filter_le _ _)]
      linarith
    have hGc : (Good.card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h4 : (1 / (p : ℝ) + 2 * h) * U.card * N ≤
        Good.card * N + (U.card - Good.card) * ((1 / (p : ℝ) + h) * N) := hsum.trans h1
    have h5 : (U.card : ℝ) * h * N ≤ Good.card * N := by
      have hq : 0 ≤ 1 / (p : ℝ) := by positivity
      nlinarith [mul_nonneg (mul_nonneg (add_nonneg hq hh.le) (Nat.cast_nonneg Good.card))
        hNpos.le]
    exact le_of_mul_le_mul_right h5 hNpos
  have hfib : ∀ τ' ∈ Tau, ((Good.filter fun x => τ x = τ').card : ℝ) * h ^ 2 ≤ 2 := by
    intro τ' _
    have := list_decode (X := Fin d → ZMod p) (ι := Fin ℓ → Bool) p
      (fun x v => a v ⬝ᵥ x) η h hh hh1 hη0 hη ?_ (W τ') (Good.filter fun x => τ x = τ') ?_
    · nlinarith [sq_nonneg h]
    · intro x x' hxx
      have hm : x - x' ≠ 0 := sub_ne_zero.2 hxx
      have := hcode (x - x') hm
      have e : (univ.filter fun u : Fin ℓ → Bool => a u ⬝ᵥ x = a u ⬝ᵥ x')
          = univ.filter fun u => a u ⬝ᵥ (x - x') = 0 := by
        ext u; simp [dotProduct_sub, sub_eq_zero]
      simpa [e, hNeq] using this
    · intro x hx
      rw [Finset.mem_filter, hGood, Finset.mem_filter] at hx
      have := hx.1.2
      rw [hagr] at this
      simp only at this
      rw [hx.2] at this
      exact this
  have hGoodTau : (Good.card : ℝ) * h ^ 2 ≤ 2 * p ^ (r - 1) := by
    have hc := Finset.card_eq_sum_card_fiberwise (s := Good) (t := Tau) (f := τ)
      (fun x hx => hτTau x)
    calc (Good.card : ℝ) * h ^ 2 = ∑ τ' ∈ Tau, ((Good.filter fun x => τ x = τ').card : ℝ) * h ^ 2 := by
          rw [hc]; push_cast; rw [Finset.sum_mul]
      _ ≤ ∑ τ' ∈ Tau, (2 : ℝ) := Finset.sum_le_sum fun τ' ht => hfib τ' ht
      _ = 2 * Tau.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * p ^ (r - 1) := by
          have : (Tau.card : ℝ) ≤ (p : ℝ) ^ (r - 1) := by exact_mod_cast hTau
          linarith
  calc (U.card : ℝ) * h ^ 3 = ((U.card : ℝ) * h) * h ^ 2 := by ring
    _ ≤ Good.card * h ^ 2 := by gcongr
    _ ≤ _ := hGoodTau

end reconstruct


end RandomCayleyIndependence.ForbiddenSums
