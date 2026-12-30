import GaussianModel.Arakelov.Places.AbsoluteValueScaling

noncomputable section

namespace PCurvatureTheory.Hull.Single

open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes Arakelov.Places
open GaussianVarieties.Pascal (num galOf)
open Maass.Reduction.ValuationRanks.Valuations (pol ord SameValues)

variable [Ground] {s : Option Nat.Primes} {v : L.Place} {ρ : Qbar}

def Tiny (o : Over s v) (ρ : Qbar) : Prop := (powers o).r 11 (num matrices (ρ ^ τ.N ·)) ≤ 0

theorem finite_conjugates (ρ) : (Set.range (gal · ρ)).Finite := ((minpoly ℚ ρ).rootSet_finite Qbar).subset <| Set.range_subset_iff.2 fun z =>
  Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ρ), gal_eq z ▸ minpoly.aeval_algHom ℚ (galOf z).toAlgHom ρ⟩

theorem exists_markers (s) (ne : ρ ≠ 0) : ∃ (δ : ℝ) (y : ℕ → L.Map Unit Unit), (∀ n, Kbar.HasMap (y n)) ∧ ∀ᵐ v, ∀ o : Over s v, ∀ᶠ n in atTop, ∀ z, modulus z = 1 →
    (Tiny o (gal z ρ) → pol (val v) ((act z).onMap (y n)) < δ) ∧ (Tiny o (gal z ρ)⁻¹ → δ < pol (val v) ((act z).onMap (y n))) := by
  obtain ⟨δ, R, m⟩ := (((finite_conjugates ρ).eventually_all.2 fun σ m => resembles_reference (ρ := σ) s (by obtain ⟨z, rfl⟩ := m; simpa)).and (Ioc_mem_nhdsGT one_pos)).exists
  choose y mem h using fun n : ℕ => exists_marker (ε := 2⁻¹ ^ n) ρ ⟨m.1.le, m.2⟩ (by positivity) Set.countable_empty
  have one : (Width.N τ).scale = 1 := by simp
  choose ω size 𝔉 u _ _ poles poles' near using fun n => h n (.N τ) (by simp)
  have lim : ∀ᵐ v, Tendsto (ω · v) atTop (𝓝 0) := (ae_tendsto_zero (fun n => (size n).2.1.aemeasurable.ennreal_ofReal) fun n => by
    obtain ⟨z, i, l⟩ := size n; grw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall z), l]).mono fun v h =>
      ((ENNReal.tendsto_toReal (by simp)).comp h).congr fun n => ENNReal.toReal_ofReal ((size n).1 v)
  have p : 0 < δ / 9 := by linarith [m.1]
  refine ⟨δ / 2, y, mem, ?_⟩
  filter_upwards [lim, ae_all_iff.2 fun n => (poles n).r_le (s := s) one_pos, ae_all_iff.2 fun n => (poles' n).r_le (s := s) one_pos] with v lim a b o
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) two_inv_lt_one).eventually_le_const p, lim.eventually_le_const (mul_pos p o)] with n l l' z e
  replace l' : ω n v * (Width.N τ).scale / 1 / ord (spot s) v ≤ δ / 9 := by rwa [one, mul_one, div_one, div_le_iff₀ o]
  replace a := (a n o).trans l'; replace b := (b n o).trans l'
  replace R := R _ ⟨z, rfl⟩ o (𝔉 n) (by simp)
  have d := (near n z (e.trans one.symm)).trans l
  dsimp only at R
  generalize u n = u, reference .. = r, (act z).onMap (y n) = y at a b R d
  have lip {x y : L.Map Unit Unit} (d : dist x.graph y.graph ≤ δ / 9) : (powers o).r 0 x ≤ (powers o).r 0 y + δ / 9 := by
    rw [Lin.Map.dist_graph] at d; linarith [(powers o).r_le_add_rk 0 x y, rk_nonneg (x - y).range]
  rw [← (powers o).r_at_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · linarith [r_mul (c := 0) o (r_mul o a (R.le 11 (by rw [one, mul_one]; exact h)) le_rfl) b (by norm_num), lip ((dist_comm ..).trans_le d)]
  have := r_mul (c := (6 - 11) * (Width.N τ).scale) o (r_mul o b (lip d) le_rfl) a (by norm_num)
  simp only [mul_assoc, Units.inv_mul, mul_one, Units.inv_mul_cancel_left] at this
  linarith [(R.ge 11 (by rw [one, mul_one]; exact h)).trans (add_le_add this le_rfl)]

theorem exists_good (s) : ∃ S ∈ ae (volume : Measure L.Place), ∀ v ∈ S, ∀ v' ∈ S, ∀ (o : Over s v) (o' : Over s v') z, modulus z = 1 → SameValues v v' (act z) →
    ∀ ρ ≠ 0, Tiny o ρ⁻¹ → ¬Tiny o' (gal z ρ) := by
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  choose δ y mem h using fun ρ : {ρ : Qbar // ρ ≠ 0} => exists_markers s ρ.2
  refine ⟨_, ae_all_iff.2 h, fun v a v' b o o' z e same ρ ne huge tiny => ?_⟩
  obtain ⟨n, a, b⟩ := ((a ⟨ρ, ne⟩ o).and (b ⟨ρ, ne⟩ o')).exists
  linarith [(a 1 (by simp)).2 (by simpa using huge), (b z e).1 tiny, same.pol_eq (mem ⟨ρ, ne⟩ n), (fixes_one v).same.pol_eq (mem ⟨ρ, ne⟩ n)]

end PCurvatureTheory.Hull.Single
