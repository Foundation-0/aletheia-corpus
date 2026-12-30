import PCurvature.Frobenius.LaurentSeries
import PCurvature.Frobenius.Basic

namespace PCurvatureTheory.Frob.Stable
open Polynomial Matrix
open scoped PowerSeries LaurentSeries

variable {k ι κ : Type} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] {f g : k⸨X⸩} {c : ℚ} {m b p : ℕ}

theorem le_order (h : Ord c f) (hf : f ≠ 0) : c ≤ f.order := not_lt.1 fun l => hf (by simpa using h _ l)

theorem ord_cancel (hp : p ≠ 0) (hf : f ≠ 0) (h : Ord (f.order + p * c) (f * stretch p g)) : Ord c g := by
  have : Ord (p * c) (stretch p g) := by
    by_cases z : stretch p g = 0
    · exact z ▸ .zero
    · exact (Ord.order _).mono (by simpa [HahnSeries.order_mul hf z] using le_order h (mul_ne_zero hf z))
  intro n hn
  rw [← coeff_stretch_mul hp]
  exact this _ (by push_cast; gcongr)

theorem ord_det {M : Matrix ι ι k⸨X⸩} {c : ι → ℚ} (h : ∀ i j, Ord (c j) (M i j)) : Ord (∑ j, c j) M.det := by
  rw [det_apply]
  refine .sum fun σ _ => ?_
  have := Ord.prod (s := .univ) fun j _ => h (σ j) j
  rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e, this, this.neg]

theorem ord_adjugate {M : Matrix ι ι k⸨X⸩} {c : ι → ℚ} (h : ∀ i j, Ord (c j) (M i j)) (i j) : Ord (∑ j, c j - c i) (M.adjugate i j) := by
  rw [← transpose_apply M.adjugate j i, adjugate_transpose, adjugate_apply, updateRow_transpose, det_transpose]
  refine (ord_det (c := fun l => c l - if l = i then c l else 0) fun a l => ?_).mono (by simp)
  by_cases e : l = i <;> by_cases e' : a = j <;> simp [e, e', h, Ord.one, Ord.zero]

theorem loc_frob [CharP k p] (hp : p ≠ 0) (s : Option k) (P : k[X]) : loc s (expand k p P) = stretch p (loc (s.map (· ^ p)) P) := by
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero k hp⟩
  have : CharP k⸨X⸩ p := charP_of_injective_ringHom HahnSeries.C_injective p
  have : (loc s).comp (expand k p : k[X] →+* k[X]) = (stretch p).comp (loc (s.map (· ^ p))) :=
    Polynomial.ringHom_ext (by simp [hp]) (by cases s <;> simp [loc_none_X, loc_some_X, hp, add_pow_char])
  exact congr($this P)

theorem exists_factor {s : κ → k} (hs : Pairwise fun a a' => IsUnit (s a - s a')) (ν : Option κ → ℚ) :
    ∃ Z : k[X], Z ≠ 0 ∧ ∀ P, (∀ a, Ord (ν a) (loc (a.map s) P)) → ∃ u, P = Z * u ∧ (u ≠ 0 → u.natDegree + ∑ a, ν a ≤ 0) := by
  have z (a) (_ : a ∈ Finset.univ) : (X - C (s a)) ^ ⌈ν (some a)⌉₊ ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have hZ := Finset.prod_ne_zero_iff.2 z
  refine ⟨_, hZ, fun P h => ?_⟩
  obtain ⟨u, e⟩ : ∏ a, (X - C (s a)) ^ ⌈ν (some a)⌉₊ ∣ P :=
    Fintype.prod_dvd_of_coprime (fun a a' n => (isCoprime_X_sub_C_of_isUnit_sub (hs n)).pow) fun a =>
      X_sub_C_pow_dvd_iff.2 <| X_pow_dvd_iff.2 fun n l => (coeff_loc_some _ _ _).symm.trans (h (some a) n (by simpa using Nat.lt_ceil.1 l))
  refine ⟨u, e, fun hu => ?_⟩
  have : ν none ≤ -P.natDegree := not_lt.1 fun l => mul_ne_zero hZ hu <| e.symm.trans <| by
    simpa [coeff_loc_none] using h none (-P.natDegree) (by simpa using l)
  rw [e, natDegree_mul hZ hu, natDegree_prod _ _ z] at this
  simp [Fintype.sum_option] at this ⊢
  linarith [Finset.sum_le_sum (s := .univ) fun a _ => Nat.le_ceil (ν (some a))]

variable {T T' : Framed k ι κ m b} {G : Matrix ι ι k[X]}

theorem loc_cartier [CharP k p] (hp : p ≠ 0) (h : Cartier p T T' G) (a : Option κ) (P : k[X]) :
    loc (a.map T.pt) (expand k p P) = stretch p (loc (a.map T'.pt) P) := by
  cases a <;> simp [loc_frob hp, h.pt]

theorem exists_orders (h : Cartier p T T' G) : ∃ β : Option κ → ℚ, ∑ a, β a = -(b * (Fintype.card κ + 1)) ∧
    ∀ a i j, Ord (β a - p * (T'.e a j / m)) ((G.map (loc (a.map T.pt)) * (T'.H a).map (stretch p)) i j) := by
  obtain ⟨c, n, hc, -, e⟩ := T.factor
  have hq : T.q ≠ 0 := fun z => by simpa [z] using T.unit
  have deg : T.q.natDegree = ∑ a, n a := by
    rw [e, natDegree_C_mul hc.ne_zero, natDegree_prod _ _ fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _)]; simp
  let ν (a : Option κ) : ℚ := a.elim (-T.q.natDegree) fun a => n a
  have (a : Option κ) : Ord (ν a) (loc (a.map T.pt) T.q) := by
    rcases a with _ | a
    · exact ord_loc_none.2 le_rfl
    · obtain ⟨u, e⟩ : (X - C (T.pt a)) ^ n a ∣ T.q := e ▸ (Finset.dvd_prod_of_mem (fun a => (X - C (T.pt a)) ^ n a) (Finset.mem_univ a)).mul_left _
      rw [e, map_mul, map_pow, Option.map_some, loc_X_sub_C]
      exact (((Ord.single 1 1).pow _).mul (.loc_some _ u)).mono (by simp [ν])
  refine ⟨fun a => ((2 * b + 1) * p : ℕ) * ν a - b, ?_, fun a i j => ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp [Fintype.sum_option, ν, deg, mul_comm]
  · have := ((this a).pow ((2 * b + 1) * p)).mul (h.ord a i j)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ((map_ne_zero_iff _ (loc_injective _)).2 hq), one_pow, one_mul] at this
    exact this.mono (le_of_eq (by ring))

theorem eq_zero_of_irred {S : Sys k ι} {D W : ℕ} (irr : IrredBelow S D W) (hG : G ≠ 0) (h : S.q • G.map derivative = S.A * G)
    {u : ι → k[X]} (deg : ∀ i, (u i).natDegree ≤ D) (hu : u ᵥ* G = 0) : u = 0 := by
  obtain ⟨n, hn, hn'⟩ : ∃ n, (∀ i j, X ^ n ∣ G i j) ∧ ¬∀ i j, X ^ (n + 1) ∣ G i j := by
    by_contra! c
    have (n : ℕ) : ∀ i j, X ^ n ∣ G i j := n.rec (by simp) c
    exact hG (by ext i j n; exact X_pow_dvd_iff.1 (this (n + 1) i j) n n.lt_succ_self)
  obtain ⟨Y, rfl⟩ : ∃ Y, G = (X ^ n : k[X]) • Y := by choose Y e using hn; exact ⟨.of Y, Matrix.ext e⟩
  obtain ⟨i, j, hY⟩ : ∃ i j, (Y i j).coeff 0 ≠ 0 := by
    contrapose! hn'; exact fun i j => pow_succ (X : k[X]) n ▸ mul_dvd_mul_left _ (X_dvd_iff.2 (hn' i j))
  have e (i j : ι) : S.q * ((n : k[X]) * Y i j + X * derivative (Y i j)) = X * (S.A * Y) i j := by
    have d : X * derivative (X ^ n : k[X]) = (n : k[X]) * X ^ n := by cases n <;> simp; ring
    have := congr($h i j)
    simp only [Matrix.mul_smul, Matrix.smul_apply, map_apply, smul_eq_mul, derivative_mul] at this
    apply mul_left_cancel₀ (pow_ne_zero n X_ne_zero)
    linear_combination X * this - S.q * Y i j * d
  have z : (n : k) = 0 := by simpa [hY, S.unit.ne_zero] using congr(coeff $(e i j) 0)
  simp only [← C_eq_natCast, z, map_zero, zero_mul, zero_add, mul_left_comm S.q, mul_right_inj' (X_ne_zero (R := k))] at e
  rw [vecMul_smul, smul_eq_zero_iff_right (pow_ne_zero n X_ne_zero)] at hu
  let φ : k[X] →+* k⟦X⟧ := coeToPowerSeries.ringHom
  have := irr (.of fun a b => if a = j then u b else 0) (Y.map φ) (fun a b => by by_cases e : a = j <;> simp [e, deg])
    (fun a b => by
      have := congr(φ $(e a b))
      simp only [mul_apply, map_sum, map_mul] at this
      simp only [φ, coeToPowerSeries.ringHom_apply] at this
      simp [φ, mul_apply, PowerSeries.derivative_coe, this])
    (by
      change _ ∣ (Matrix.map _ φ * Y.map φ).trace
      rw [← Matrix.map_mul, show of _ * Y = 0 from Matrix.ext fun a b => ?_]
      · simp
      · simpa [mul_apply, vecMul, dotProduct] using fun _ : a = j => congrFun hu b)
  exact funext fun l => by simpa [mul_apply, φ, hY] using congr($this i l)

end PCurvatureTheory.Frob.Stable
