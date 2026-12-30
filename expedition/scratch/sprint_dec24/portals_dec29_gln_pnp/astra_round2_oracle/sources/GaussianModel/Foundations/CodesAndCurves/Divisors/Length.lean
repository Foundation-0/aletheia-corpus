import GaussianModel.Foundations.CodesAndCurves.Divisors.TwistedDegree

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {I : L.Sheaf Unit} {F : L.Sheaf ι} (f : Mat ι κ)

theorem sheaf_graph (x : Bdl X) : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair 1 f) := by
  have e {L : Lin} (X : L.Sub ι) : X.map (.pair (1 : Mat ι ι) f) = X.comap .fst ⊓ Lin.Sub.ker (f.comp .fst - .snd) :=
    le_antisymm (map_le_iff.2 fun x h => by simpa) fun x h => ⟨_, h.1, by simp_all [funext_iff, sub_eq_zero]⟩
  rw [e, e, sheaf_inf (by in_class) (by in_class), sheaf_ker, sheaf_comap _ x]

theorem height_graph (F : L.Sheaf ι) : height (F.map (.pair (1 : Mat ι ι) f)) = height F := height_map_eq fun x _ h => by simp_all [funext_iff]

variable [Places L] {K U : L.Place → ℝ}

theorem le_lenTo_smul (s : Sheaf.Apart I F) (full : sat I = ⊤) : ∀ᵐ v : L.Place, ∀ a ≥ 0, ∀ b ≥ 0,
    lenTo F v b + Nat.card ι * a ≤ lenTo (I • F) v (a + b) + Nat.card ι * (locLen I v + lenTo I v a) := by
  filter_upwards [ae_law_finite I] with v ⟨h, k⟩ a p b q
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (by simpa [full] using h))] at k
  have := lenTo_nonneg I v a
  have := lenTo_nonneg (I • F) v (a + b)
  have := locLen_nonneg I v
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by simp) (by positivity), ENNReal.ofReal_add (by simp) (by positivity),
    ENNReal.ofReal_mul (by simp), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_add this (by simp), ofReal_lenTo _ _ p, ofReal_lenTo _ _ q,
    ofReal_lenTo _ _ (add_nonneg p q), law_smul s, Measure.lintegral_conv (by fun_prop), ENNReal.ofReal_add p q, ← k]
  have l (x y : ℝ≥0∞) : .ofReal b - y + .ofReal a ≤ .ofReal a + .ofReal b - (x + y) + (x + (.ofReal a - x)) := by
    rw [add_tsub_eq_max, ← tsub_add_eq_max, ← add_assoc, ← ENNReal.add_sub_add_eq_sub_left (ENNReal.ofReal_ne_top (r := a))]
    exact add_le_add_left (tsub_le_tsub_add_tsub.trans (add_le_add_right add_tsub_add_le_tsub_right _)) _
  have m := lintegral_mono (μ := law I v) fun x => lintegral_mono (μ := law F v) (l x)
  simp only [lintegral_add_right _ measurable_const, lintegral_const, law_univ] at m
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_mul_const _ measurable_id', lintegral_mul_const _ (by fun_prop)] at m
  simpa [mul_comm, mul_add] using m

theorem le_lenMod_smul (s : Sheaf.Apart I F) (full : sat I = ⊤) (i : Integrable K) (j : Integrable U) (p : 0 ≤ K) (q : 0 ≤ U) :
    lenMod U F - Nat.card ι * (height I - (∫ v, K v) + lenMod K I) ≤ lenMod (K + U) (I • F) := by
  have a := ((integrable_locLen I).add (integrable_lenTo I i)).const_mul (Nat.card ι)
  have b := i.const_mul (Nat.card ι)
  have := integral_mono_ae ((integrable_lenTo F j).add b) ((integrable_lenTo (I • F) (i.add j)).add a)
    ((le_lenTo_smul s full).mono fun v h => h _ (p v) _ (q v))
  rw [integral_add' (integrable_lenTo F j) b, integral_add' (integrable_lenTo _ (i.add j)) a, integral_const_mul, integral_const_mul,
    integral_add' (integrable_locLen I) (integrable_lenTo I i), integral_locLen] at this
  unfold lenMod; linarith [mul_nonneg (Nat.card ι).cast_nonneg (hiddenDegree_nonneg I)]

theorem twistDeg_graph (u : Good U) (p : 0 ≤ U) (x : Bdl X) :
    twistDeg (Sum.elim (fun _ => 0) fun _ => -U) (X.map (.pair (1 : Mat ι ι) f)) = -ht X - lenMod U ((sheaf X).map f) := by
  obtain ⟨K, I, I', q, a, b⟩ : ∃ (K : ℕ → L.Place → ℝ) (I I' : _), 0 ≤ K ∧ Near atTop I K ∧ Near atTop I' fun n => K n + U := by
    obtain ⟨K, ⟨I, a⟩, I', b⟩ := u.neg
    have c := (a.sup_inf .top).2
    refine ⟨_, _, _, fun _ => le_sup_right, c, b.perturb (fun n => (c.1 n).add u.integrable) (sub_zero (0 : ℝ) ▸ (a.4.sub c.4).congr fun n => ?_)⟩
    rw [inf_top_eq, sub_sub_sub_cancel_left, ← integral_sub (c.1 n) (a.1 n)]; congr; ext; simp; grind
  choose g s using fun n => exists_apart (sheaf X) (I n)
  replace s n := (s n).symm
  have s₁ n : Sheaf.Apart (move (g n) (I n)) ((sheaf X).map f) := .symm ((ApartFrom _).map (s n).symm)
  choose g' s' using fun n => exists_apart (move (g n) (I n) • (sheaf X).map f) (I' n)
  replace a := a.move g
  replace b := b.move g'
  let F n := move (g n) (I n) • (sheaf X).map f
  have t : Tendsto (fun n => lenMod (K n + U) (F n)) atTop (𝓝 (lenMod U ((sheaf X).map f))) := by
    refine Tendsto.squeeze ?_ ?_ (fun n => le_lenMod_smul (s₁ n) (a.2 n) (a.1 n) u.integrable (q n) p) fun n => lenMod_smul_le (s₁ n) (a.1 n) u.integrable
    · simpa using ((a.4.add a.3).const_mul (Nat.card κ : ℝ)).const_sub (lenMod U ((sheaf X).map f))
    · simpa using (a.3.const_mul (Nat.card κ : ℝ)).add_const (lenMod U ((sheaf X).map f))
  have t' := t.congr_dist (f₂ := fun n => len (F n) ((move (g' n) (I' n)).pow κ)) <| squeeze_zero (by simp) (fun n => by
    have := Vanishing.abs_height_inf_le (s' n).symm (b.1 n) (.of_forall (add_nonneg (q n) p))
    rw [waste, b.2] at this
    rw [dist_comm, Real.dist_eq, len_eq, sub_sub]; simpa only [rk_top, Nat.card_unique, Nat.cast_one, one_mul] using this)
    (bdd_le_mul_tendsto_zero (.of_forall fun n => rk_nonneg (sat (F n))) (.of_forall fun n => rk_le_card _)
      (((b.4.add b.3).add b.3).mono_right (by simp)))
  refine (Frame.eq (I := fun n => Sum.elim (fun _ => move (g n) (I n)) fun _ => move (g' n) (I' n))
    ⟨⟨_, a⟩, Sum.rec (fun _ => a.of_eq (by simp)) fun _ => b.of_eq (by simp)⟩ (Bdl.map x) ((t'.const_sub (-ht X)).sub
      (a.4.const_mul (rk X))) fun n => ?_).trans (by simp)
  have e (I I' : L.Sheaf Unit) : (sheaf X).map (.pair (1 : Mat ι ι) f) ⊓ box (Sum.elim (fun _ => I) fun _ => I') =
      (sheaf X ⊓ I.pow ι ⊓ (I'.pow κ).comap f).map (.pair 1 f) := by
    rw [← map_inf_comap]; congr 1; ext; simp [and_assoc]
  rw [boxDeg, sheaf_graph f x, e, height_graph, rk_map_eq fun x _ h => by simp [funext_iff] at h; exact funext h.1, ← smul_sheaf (s n)]
  simp only [F]
  rw [smul_map f (s n), len_map, len_eq, height_smul (s n), a.2]; simp [x]; ring

end GaussianFoundations.Parts
