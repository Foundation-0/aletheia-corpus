import GaussianModel.Arakelov.Places.AbsoluteValueScaling

noncomputable section

namespace PCurvatureTheory.Hull.Single

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes Arakelov.Places
open Maass.Reduction.ValuationRanks.Valuations (SameValues Powers autOver)

variable [Ground] {s : Option Nat.Primes} {v v' : L.Place} {o : Over s v} {o' : Over s v'} {σ : PartialFieldEmb Kbar L}

theorem multiplies (h : Measures o) (same : SameValues v v' σ)
    (both : ∀ E₀ : ℕ, ∃ E ≥ (E₀ : ℝ), ∃ δ, ∀ q : ℚ, 0 < (q : ℝ) → ∃ y, Kbar.HasMap y ∧ Pure o δ E q y ∧ Pure o' δ E q (σ.onMap y)) :
    (powers o).Multiplies (powers o') σ 1 := by
  obtain ⟨t, t0, mul⟩ : ∃ t > 0, (powers o).Multiplies (powers o') σ t := by
    obtain ⟨E, big, δ, k⟩ := both 11
    push_cast at big
    obtain ⟨u, m, lies⟩ := h.hasScale (lt_add_one (E + 10))
    have eq {y} (k : Kbar.HasMap y) : (powers o').r 0 (σ.onMap y * σ.onMap u.1) = (powers o).r 0 (y * u.1) := by
      simpa only [Maass.Reduction.ValuationRanks.Valuations.Powers.r_at_zero, PHom.onMap_comp _ k m] using! same.pol_eq (k.comp m)
    refine h.hasScale.exists_multiplies same m lies (by linarith) ?_ ?_ <;> by_contra! bad
    · obtain ⟨y, m', p, q⟩ := k 1 (by simp)
      have inv {u : (L.Map Unit Unit)ˣ} (m : u ∈ autOver Kbar.toClass) : σ.onMap u.1 * σ.onMap u⁻¹.1 = 1 :=
        (PHom.onMap_comp _ m (inv_mem m)).symm.trans ((congrArg _ u.mul_inv).trans (PHom.onMap_one _))
      obtain ⟨w, e⟩ : ∃ w : (L.Map Unit Unit)ˣ, w.1 = σ.onMap u.1 := ⟨⟨_, _, inv m, inv (inv_mem m)⟩, rfl⟩
      have a := (eq m').trans_le (r_mul o (le_refl ((powers o).r ((-E - 10) * (1 : ℚ)) y)) lies.1 (by simp))
      rw [← e] at a bad
      have b := r_mul o' a (le_refl ((powers o').r ((10 - E) * (1 : ℚ)) w⁻¹.1)) (zero_add _).ge
      have c := (powers o').r_add_inv_le w (-((10 - E) * (1 : ℚ)))
      rw [Units.mul_inv_cancel_right] at b; rw [neg_neg] at c
      specialize bad (-((10 - E) * (1 : ℚ))) (by push_cast; linarith)
      exact (q.2.trans_le b).not_ge (add_le_of_le_of_nonpos (by simpa using p.1.le) (nonpos_of_add_le_right (c.trans bad)))
    obtain ⟨r, l⟩ := exists_rat_gt (E + 11); obtain ⟨y, m', p, q⟩ := k r (by linarith)
    have a := (eq m').ge.trans (r_mul o' (le_refl ((powers o').r ((-E - 10) * r) _)) (bad _) (add_neg_cancel _).ge)
    have b := r_mul o a lies.2 (show (10 - E) * r ≤ _ by nlinarith)
    rw [Units.mul_inv_cancel_right] at b; linarith [p.2, q.1]
  suffices t = 1 from this ▸ mul
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨n, l⟩ := exists_nat_gt ((11 * t + 10) / ε); obtain ⟨E, big, δ, k⟩ := both n; obtain ⟨y, m, p, q⟩ := k 1 (by simp)
  have a := ((powers o').monotone_r _).reflect_lt (q.1.trans (p.2.trans_le (mul m (lt_add_one _)).1))
  have b := ((powers o').monotone_r _).reflect_lt ((mul m (sub_one_lt _)).2.trans_lt (p.1.trans q.2))
  have E0 : 0 < E := (l.trans_le big).trans' (by positivity)
  replace l := (div_lt_iff₀ pos).1 (l.trans_le big); push_cast at a b
  exact abs_sub_le_iff.2 ⟨le_of_mul_le_mul_left (by linarith) E0, le_of_mul_le_mul_left (by linarith) E0⟩

theorem exists_isometric (s) : ∃ S ∈ ae (volume : Measure L.Place), ∀ v ∈ S, ∀ v' ∈ S, ∀ (o : Over s v) (o' : Over s v') z, modulus z = 1 → SameValues v v' (act z) →
    (powers o).Multiplies (powers o') (act z) 1 := by
  choose ρ E big l using fun n : ℕ => exists_large s n
  have m n := (nonempty_markers s (l n).ne Set.countable_empty).some
  choose M _ scale using fun q : {q : ℚ // 0 < (q : ℝ)} => exists_width q.2
  refine ⟨_, (ae_measures s).and (ae_all_iff.2 fun n => ae_all_iff.2 fun q => (m n).late (M q) (scale q ▸ q.2)), fun v h v' h' o o' z e same =>
    multiplies (h.1 o) same fun n => ⟨_, big n, (m n).δ / 2, fun q pos => ?_⟩⟩
  have p := div_pos (m n).pos three_pos
  obtain ⟨k, a, b⟩ := ((h.2 n ⟨q, pos⟩ o _ p).and (h'.2 n ⟨q, pos⟩ o' _ p)).exists
  have mod : modulus (time (Real.log q)) = (M ⟨q, pos⟩).scale := (Real.exp_log pos).trans (scale ⟨q, pos⟩).symm
  replace a := (a _ mod (by simp)).large (l n)
  replace b := (b (z * time (Real.log q)) (by rw [_root_.map_mul, mod, e, one_mul]) (by simp)).large (l n)
  simp only [scale, ← onMap_act _ _ ((m n).mem k)] at a b
  exact ⟨_, hasMap_act (time (Real.log q)) ((m n).mem k), ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end PCurvatureTheory.Hull.Single
