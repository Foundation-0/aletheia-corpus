import PCurvature.Basic.FundamentalMatrix
import PCurvature.Frobenius.Kronecker.ResidueField
import PCurvature.Frobenius.Kronecker.TensorSpectrum
import PCurvature.Frobenius.RelativeFrobenius
import PCurvature.StepanovMethod.Defs

namespace PCurvatureTheory.Frob
open Polynomial Filter Kron
open scoped PowerSeries
variable {F ι Γ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

namespace Kron
variable {p n : ℕ} [Fact p.Prime] {T : Sys ℤ_[p] ι} {Φ : Crystal T} {α z : ℂ_[p]}

theorem mem_spectrum_rel : z ∈ spectrum ℂ_[p] (Φ.rel n α) ↔
    ∃ a ∈ spectrum ℂ_[p] (Φ.frob n α), ∃ b ∈ spectrum ℂ_[p] (Φ.frob n 0), a / b = z := by
  simp only [Crystal.rel, mem_spectrum_kronecker, Matrix.spectrum_transpose, mem_spectrum_inv (Φ.isUnit_frob (inside_zero T.unit) n)]
  exact exists_congr fun a => and_congr_right' (by rw [inv_surjective.exists]; simp [div_eq_mul_inv])

theorem trace_rel : (Φ.rel n α).trace = Φ.trace n α := by simp [Crystal.rel, Crystal.trace, Matrix.trace_kronecker]

theorem div_mem_away {A B : Matrix ι ι ℂ_[p]} (u : IsUnit B) (d : ∃ m > 0, A.det ^ m = B.det ^ m)
    (hA : ∀ a ∈ spectrum ℂ_[p] A, ∀ b ∈ spectrum ℂ_[p] A, a / b ∈ away ℂ_[p] p)
    (hB : ∀ a ∈ spectrum ℂ_[p] B, ∀ b ∈ spectrum ℂ_[p] B, a / b ∈ away ℂ_[p] p)
    {a b} (ha : a ∈ spectrum ℂ_[p] A) (hb : b ∈ spectrum ℂ_[p] B) : a / b ∈ away ℂ_[p] p := by
  obtain ⟨m, hm, d⟩ := d
  have := nonempty_of_spectrum ha
  have u := (u.map Matrix.detMonoidHom).ne_zero
  refine away_of_pow (mul_pos (Fintype.card_pos (α := ι)) hm) ?_
  have := pow_mem (mul_mem (det_div_mem (away ℂ_[p] p).toSubmonoid hA ha).1 (det_div_mem _ hB hb).2) m
  rwa [mul_pow, div_pow, div_pow, d, div_mul_div_cancel₀ (pow_ne_zero m (show B.det ≠ 0 from u)), ← pow_mul, ← pow_mul, ← div_pow] at this

end Kron

variable (ι Γ) in
theorem exists_order [Finite Γ] : ∃ N > 0, ∀ (p : ℕ) [Fact p.Prime] (T : Γ → Sys ℤ_[p] ι) (Φ : ∀ σ, Crystal (T σ)), (∀ σ τ, (T σ).q = (T τ).q) →
    (∀ σ, ∀ n > 0, ∀ α ∈ (T σ).points n, ∃ m > 0, ((Φ σ).frob n α).det ^ m = ((Φ σ).frob n 0).det ^ m) →
    (∀ σ, ∀ n > 0, ∀ α ∈ (T σ).points n, ∀ a ∈ spectrum ℂ_[p] ((Φ σ).frob n α), ∀ b ∈ spectrum ℂ_[p] ((Φ σ).frob n α),
      ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * (a / b))) →
    (∀ σ σ' (j : ℂ_[p] ≃+* ℂ), (∀ n > 0, ∀ α ∈ (T σ).points n, j ((Φ σ').trace n α) = star (j ((Φ σ).trace n α))) →
      ∀ n > 0, ∀ α ∈ (T σ).points n, ∀ a ∈ spectrum ℂ_[p] ((Φ σ).frob n α), ∀ b ∈ spectrum ℂ_[p] ((Φ σ).frob n 0), ‖j a‖ ≤ ‖j b‖) →
    (∀ τ σ, ∃ σ', (Φ σ).Conj (Φ σ') τ) →
    ∀ σ, ∀ n > 0, ∀ α ∈ (T σ).points n, ∀ a ∈ spectrum ℂ_[p] ((Φ σ).frob n α), ∀ b ∈ spectrum ℂ_[p] ((Φ σ).frob n 0), a ^ N = b ^ N := by
  classical
  have := Fintype.ofFinite Γ
  refine ⟨(2 * (Fintype.card Γ * Fintype.card (ι × ι))).factorial, Nat.factorial_pos _, fun p _ T Φ hq det units pure conj σ n hn α hα a ha b hb => ?_⟩
  have aw (n) (hn : n > 0) (α) (hα : α ∈ (T σ).points n) (z) (hz : z ∈ spectrum ℂ_[p] ((Φ σ).rel n α)) : z ∈ away ℂ_[p] p := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_spectrum_rel.1 hz
    simp only [← mem_away] at units
    exact div_mem_away ((Φ σ).isUnit_frob (inside_zero (T σ).unit) n) (det σ n hn α hα) (units σ n hn α hα)
      (units σ n hn 0 ((T σ).zero_mem_points n)) ha hb
  choose c hc using fun τ => conj τ σ
  replace hc τ n hn α hα z hz := hc τ n hn α hα z (isAlgebraic_of_away (aw n hn α hα z hz))
  have hz := mem_spectrum_rel.2 ⟨a, ha, b, hb, rfl⟩
  have root (τ) : τ (a / b) ∈ ((Φ (c τ)).rel n α).charpoly.roots := by
    rw [← Multiset.count_pos, count_roots, hc τ n hn α hα _ hz, rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.1 hz
  refine eq_of_div_eq_one ((div_pow ..).symm.trans (pow_eq_one (aw n hn α hα _ hz) (fun τ => ?_) (fun j => ?_)
    (s := Finset.univ.biUnion fun σ => ((Φ σ).rel n α).charpoly.roots.toFinset)
    (fun τ => Finset.mem_biUnion.2 ⟨c τ, Finset.mem_univ _, Multiset.mem_toFinset.2 (root τ)⟩)
    (Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by simp)))))
  · obtain ⟨a', ha, b', hb, e⟩ := mem_spectrum_rel.1 (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots (root τ)))
    rw [← e, norm_div, (Φ _).norm_spectrum (hq σ _ ▸ Sys.inside hn hα) ha, (Φ _).norm_spectrum (inside_zero (T _).unit) hb, div_one]
  · rw [map_div₀, norm_div]
    refine div_le_one_of_le₀ (pure σ (c (j.trans (starRingAut.trans j.symm))) j (fun n hn α hα => ?_) n hn α hα a ha b hb) (norm_nonneg _)
    rw [← trace_rel, ← trace_rel, trace_eq_map _ (hc _ n hn α hα)]
    exact j.apply_symm_apply _

open PadicInt in
theorem exists_reduction {p m b N : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] {S : Sys F ι} {T : Framed ℤ_[p] ι κ m b} {e : F →+* ℚ_[p]}
    (he : T.toSys.map (algebraMap ℤ_[p] ℚ_[p]) = S.map e) (Φ : Crystal T.toSys) {G} (hG : Cartier p (T.map toZMod) (T.map toZMod) G)
    (hg : Reduces p toZMod T Φ.g G)
    (h : ∀ n > 0, ∀ α ∈ T.points n, ∀ a ∈ spectrum ℂ_[p] (Φ.frob n α), ∀ b ∈ spectrum ℂ_[p] (Φ.frob n 0), a ^ N = b ^ N) :
    ∃ R : S.Reduction ((b + 1) * (2 * b + 1)) p, R.Torsion N := by
  have hY : Φ.Y.map (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])) = S.fund.map (PowerSeries.map e) := by
    rw [← Sys.fund_map, ← he]
    exact (Φ.solves.map _).eq_fund (congr(($Φ.initial).map (algebraMap ℤ_[p] ℚ_[p])).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  let g₀ := Φ.g.map PowerSeries.constantCoeff
  let R : S.Reduction ((b + 1) * (2 * b + 1)) p :=
    { f := e, Y := Φ.Y, d := T.q.map toZMod ^ ((2 * b + 1) * p), G, φ := g₀.map toZMod
      coe_Y n i j := by simpa using congr(PowerSeries.coeff n ($hY i j))
      d_ne := pow_ne_zero _ (T.map toZMod).q_ne_zero
      unit := (IsUnit.of_mul_eq_one _ Φ.mul_inverse₂).map (toZMod.comp PowerSeries.constantCoeff).mapMatrix
      degree_d := (natDegree_pow_le_of_le _ (T.map toZMod).degree_q).trans (by nlinarith)
      degree_G := hG.degree
      eq := by
        ext1 i j
        have := congr(PowerSeries.map toZMod ($Φ.horizontal i j))
        simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, PowerSeries.map_C, PowerSeries.map_expand] at this
        simp [Matrix.mul_apply, ← hg _ _, mul_assoc, ← Finset.mul_sum, this, g₀] }
  refine ⟨R, orderOf R.φ, R.unit.isOfFinOrder.orderOf_pos, ?_⟩
  filter_upwards [((T.q.map toZMod).rootSet_finite (AlgebraicClosure (ZMod p))).eventually_cofinite_notMem] with y hy n hn d fix z hz
  obtain ⟨x, fix, hx⟩ := exists_lift (Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt) fix
  have I := graph_inside hx (q := T.q) fun h => hy (mem_rootSet.2 ⟨(T.map toZMod).q_ne_zero, h⟩)
  have near (n) : ∀ i j, (Φ.frob n x i j, R.frobenius n y i j) ∈ graph p := by
    induction n with
    | zero => intro i j; by_cases c : i = j <;> simp [Crystal.frob, Sys.Reduction.frobenius, c, Prod.mk_one_one, Prod.mk_zero_zero]
    | succ n ih =>
      intro i j
      simp only [Crystal.frob, Sys.Reduction.frobenius, List.prod_range_succ, Matrix.mul_apply, prod_mk_sum]
      refine sum_mem fun k _ => ?_
      rw [← Prod.mk_mul_mk]
      have v := graph_value (x := x ^ p ^ n) (y := y ^ p ^ n) (pow_mem hx (p ^ n)) (I.pow n) (Φ.overconvergent k j) (hg k j)
      exact mul_mem (ih i k) v
  obtain ⟨a, ha, ra⟩ := exists_eigenvalue (near n) hz
  have := nonempty_of_spectrum ha
  have one : (g₀ ^ n).map toZMod = 1 := (map_pow toZMod.mapMatrix g₀ n).trans (orderOf_dvd_iff_pow_eq_one.1 d)
  have zero : Φ.frob n 0 = (g₀ ^ n).map (algebraMap _ _) := (Φ.frob_at_zero n).trans (map_pow (algebraMap ℤ_[p] ℂ_[p]).mapMatrix g₀ n).symm
  obtain ⟨c, hc, rc⟩ := exists_eigenvalue (A := Φ.frob n 0) (B := ((g₀ ^ n).map toZMod).map (algebraMap _ _)) (y := 1)
    (fun i j => zero ▸ graph_int _) (by simp [one, Matrix.charpoly_one])
  refine (graph_unique (x := a ^ N) (pow_mem ra N) ?_).trans (one_pow N)
  exact h n hn x ⟨fix, I.norm⟩ a ha c hc ▸ pow_mem rc N

end PCurvatureTheory.Frob
