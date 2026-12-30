import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.OneRowModulusStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Continued
open AbcFoundations.JetTheory (Kb)

namespace OneRowModulusFrom

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_zero_eq_of_dvd {x y : Witt p} {n : ℕ} (hn : 0 < n) (h : (p : Witt p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem isFrame_of_dvd {A σ : Type} {w w' : Matrix σ A (Witt p)} (hw : IsFrame w) {n : ℕ} (hn : 0 < n)
    (h : ∀ α l, (p : Witt p) ^ n ∣ w α l - w' α l) : IsFrame w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_zero_eq_of_dvd hn (h α l)
  unfold IsFrame
  rw [← e]
  exact hw

theorem isFrame_singleRow {A : Type} {r : A → Witt p} (a : A) (ha : r a = 1) : IsFrame (singleRow r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [singleRow, ha] at this

theorem exists_leafSum (hdig : WittDigits) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ) (r : A → Witt p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → Kb p),
      (∀ a, (p : Witt p) ^ n ∣ r a - leafSum k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a, f a := by
  choose T hT using fun a => hdig p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : leafSum (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ)) (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : Witt p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [leafSum, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : Witt p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A → Witt p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]

theorem dist_boxSum_le {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (JetTheory.finsetBoxSum s u) (JetTheory.finsetBoxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold JetTheory.finsetBoxSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_mean_le {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (JetTheory.finsetBoxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (JetTheory.finsetBoxSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (dist_boxSum_le _ _ _).trans ?_
  simp only [HCone.dist_smul]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem le_of_forall_sq_mul {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤ B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}

theorem point_fresh_only (hT : IsTorusRule ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (V : B → NameSampleSpace → ZMod (p ^ n)) (hZV : Unif fun ω α => Sum.elim Z V α ω)
    (g : B → Witt p) (hg : IsFrame (singleRow g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (singleRow (Sum.elim 0 g)) a = ξ V (singleRow g) a := by
  have hV : Unif fun ω b => V b ω := hZV.reindex (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have eV : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have ew : singleRow g * M.map (Int.cast : ℤ → Witt p) = singleRow (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, singleRow, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (singleRow g) a hZV (by simp only [eV]; exact hV) hg
  simp only [eV, ew] at h
  exact h.symm

omit [NeZero p] in
theorem singleRow_leaf_eq {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) (t : Kb p) :
    singleRow (Sum.elim (Pi.single k ((p : Witt p) ^ c * WittVector.teichmuller p t)) (Pi.single b 1)) =
      leafRow b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [singleRow, leafRow, Pi.single_apply]

theorem dist_freshTerm_le (hT : IsTorusRule ζ ξ) {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → NameSampleSpace → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → NameSampleSpace → ZMod (p ^ n)) (hZV : Unif fun ω α => Sum.elim Z V α ω)
    (hZ'V : Unif fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → Kb p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (leafRow (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (leafRow (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (freshTerm ξ Z V k c t j i) (freshTerm ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := isFrame_singleRow
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : Witt p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold freshTerm
  beta_reduce
  rw [point_fresh_only hT Z V hZV _ hg, point_fresh_only hT Z' V hZ'V _ hg]
  refine (dist_box _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (dist_boxSum_le _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [singleRow_leaf_eq]
  exact hD q

end Rule

end OneRowModulusFrom

theorem oneRowModulusFrom : OneRowModulusFrom := by
  intro hlim hdig hmean hleaf p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j hZ hZ' hv
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, hkt, hsum⟩ := OneRowModulusFrom.exists_leafSum hdig n (v ())
  have hcong : ∀ α q, (p : Witt p) ^ n ∣ v α q - singleRow (leafSum k c t) α q := fun _ q => hkt q
  have hv' : IsFrame (singleRow (leafSum k c t)) := OneRowModulusFrom.isFrame_of_dvd hv hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [singleRow, leafSum]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ hZ hv hcong, hT.congr Z' v _ _ hZ' hv hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(JetTheory.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(JetTheory.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(JetTheory.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine OneRowModulusFrom.le_of_forall_sq_mul (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hZV, hZ'V, htor⟩ := hT.fresh (B := Fin (N + 1) × Fin L) Z Z' hZ hZ'
  have h1 := hmean p W n ζ ξ κ hfr Z N L V k c t j hZV hv'
  have h2 := hmean p W n ζ ξ κ hfr Z' N L V k c t j hZ'V hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := OneRowModulusFrom.dist_mean_le (freshTerm ξ Z V k c t j) (freshTerm ξ Z' V k c t j) fun i =>
    OneRowModulusFrom.dist_freshTerm_le hT Z Z' V hZV hZ'V hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(JetTheory.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        hleaf hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hZV hZ'V htor (i, q) (k q) (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid) (le_of_eq (dist_comm _ _)))

end AbcNumberFields.DegreeFree.Continued.Frames
