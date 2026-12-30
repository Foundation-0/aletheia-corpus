import PCurvature.Hull.Boxes.Body.Gauge
import PCurvature.Hull.Boxes.Body.Equations
import PCurvature.Hull.Boxes.Trunc

noncomputable section
namespace PCurvatureTheory.Hull.Boxes.Body
open Filter NumberField Real NNReal

variable {F : Type} [Field F] [NumberField F] {m σ α I J : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [Fintype J] {ι : F →+* ℂ} {b : ℝ}
  {ν : I → ∀ M, Seminorm ℂ ((σ → Fin M) → ℂ)}

theorem act_const (s : Stage F α) (p : FreeRing α) (x) : s.act (σ := σ) ι (FreeRing.map .const p) x = coef ι s p • x := by
  have : (s.act (σ := σ) ι).comp (FreeRing.map .const) = (algebraMap ℂ _).comp (coef ι s) := FreeRing.hom_ext fun a => LinearMap.ext fun x => by
    ext k
    rw [RingHom.comp_apply, Stage.act_apply, FreeRing.map_of, Word.eval, FreeRing.lift_of, Letter.eval, Matrix.smul_one_eq_diagonal]
    simp [coef, Stage.env]
  exact congr($this p x)

theorem act_trunc (s : Stage F α) (c : σ → Cut) (x k) : s.act ι (trunc c) x k = if ∀ l, (k l : ℕ) < (c l).eval s.N s.M then x k else 0 := by
  simp [Stage.act_apply, eval_trunc, Stage.env, Matrix.mulVec_diagonal]

theorem exists_soft [Nonempty σ] (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) (hν : ∀ i, Gauge ι α b (ν i)) (a : I → J → FreeRing α)
    (d : J → σ → ℝ≥0) (o : m → J) (w : ℕ) (C : ℝ) (t : I → ℝ) {η : ℝ} (hη : 0 < η) : ∃ R : Recipe F m σ Cut α, ∀ᶠ s in late F α b,
    let deg (f : J → (σ → Fin s.M) → ℂ) := ∀ j k, f j k ≠ 0 → ∀ l, (k l : ℕ) ≤ (d j l : ℝ) * s.N
    let out (f : J → (σ → Fin s.M) → ℂ) := resize s.M (resize (w * s.N) fun k => f (o k.1) k.2)
    (∀ f, deg f → (∀ j, ‖f j‖ ≤ exp (C * s.N)) → (∀ i, ν i s.M (∑ j, coef ι s (a i j) • f j) ≤ exp (t i * s.N)) → out f ∈ R.body ι s.env s.M) ∧
    ∀ y ∈ R.body ι s.env s.M, ∃ f, deg f ∧ (∀ i, ν i s.M (∑ j, coef ι s (a i j) • f j) ≤ exp ((t i + η) * s.N)) ∧ y = out f := by
  choose G hG using fun i => (hν i).word (show -(t i + η) < -t i by linarith)
  obtain ⟨U, hU⟩ := (gauge_norm (σ := σ) (α := α) hι hb).word (lt_add_one C)
  classical
  let T j : Word F σ Cut α := trunc (.degree <| d j ·) * U
  let test : Matrix I J (Word F σ Cut α) := .of fun i j => G i * FreeRing.map .const (a i j) * T j
  let O : Matrix m J (Word F σ Cut α) := .of fun μ j => if j = o μ then trunc (fun _ => .width w) * T j else 0
  use {I, J, test, out := O}
  filter_upwards [eventually_all.2 hG, hU] with s hG hU deg out
  let f (x : Jet J σ s.M ℂ) j := s.act ι (T j) fun k => x (j, k)
  have hf x j k : f x j k = if ∀ l, (k l : ℕ) ≤ (d j l : ℝ) * s.N then s.act ι U (fun k => x (j, k)) k else 0 := by
    simp only [f, T, map_mul, Module.End.mul_apply, act_trunc, Cut.eval, Nat.lt_succ_iff,
      fun l => Nat.le_floor_iff (n := k l) (show 0 ≤ (d j l : ℝ) * s.N by positivity)]
  have hT x : ‖((s.env.mat s.M test).map ι).mulVec x‖ ≤ 1 ↔ ∀ i, ‖s.act ι (G i) (∑ j, coef ι s (a i j) • f x j)‖ ≤ 1 := by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, Prod.forall, s.mat_mulVec, test, Matrix.of_apply, map_mul, Module.End.mul_apply, act_const,
      map_sum, Finset.sum_apply, f]
  have hO x : ((s.env.mat s.M O).map ι).mulVec x = out (f x) := by
    ext ⟨μ, k⟩
    rw [s.mat_mulVec, Fintype.sum_eq_single (o μ) fun j h => by simp [O, h]]
    simp only [O, Matrix.of_apply, ↓reduceIte, map_mul (s.act ι) (trunc _), Module.End.mul_apply, act_trunc]
    simp only [out, resize_apply, Fin.is_lt, implies_true, ↓reduceDIte]
    rfl
  constructor
  · intro g hd hC ht
    have inj : Function.Injective (s.act ι U) := (injective_iff_map_eq_zero _).2 fun x h => norm_le_zero_iff.1 <|
      nonpos_of_mul_nonpos_right ((hU x).1.trans (by simp [h])) (exp_pos _)
    choose x hx using fun j => LinearMap.surjective_of_injective inj (g j)
    have e : f (fun k : J × (σ → Fin s.M) => x k.1 k.2) = g := by
      ext j k
      refine (hf (fun k : J × (σ → Fin s.M) => x k.1 k.2) j k).trans ?_
      rw [hx, ite_eq_left_iff, eq_comm]
      exact not_imp_comm.1 (hd j k)
    refine ⟨fun k : J × _ => x k.1 k.2, ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => (norm_le_pi_norm _ _).trans ?_, (hT _).2 fun i => ?_⟩,
      (hO _).trans (by rw [e])⟩
    · exact (mul_le_iff_le_one_right (exp_pos _)).1 ((hU _).1.trans (hx k.1 ▸ hC k.1))
    · grw [e, (hG i _).2, ht, ← exp_add]
      simp
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨f x, fun j k h => (ite_ne_right_iff.1 (hf x j k ▸ h)).1, fun i => ?_, hO x⟩
    have := (hG i _).1.trans ((hT x).1 hx.2 i)
    rwa [neg_mul, exp_neg, inv_mul_le_one₀ (exp_pos _)] at this

theorem exists_mend (hν : ∀ i, Gauge ι α b (ν i)) (a : I → J → FreeRing α) (P : I → Prop) (C : ℝ) : ∃ C' : ℝ, ∀ᶠ s in late F α b,
    let row i (f : J → (σ → Fin s.M) → ℂ) := ν i s.M (∑ j, coef ι s (a i j) • f j)
    ∀ f, (∀ i, P i → row i f ≤ exp (C' * s.N)) → ∃ g : J → (σ → Fin s.M) → ℂ, (∀ j k, f j k = 0 → g j k = 0) ∧ (∀ j k, ‖f j k - g j k‖ ≤ exp (C * s.N)) ∧
      (∀ i, P i → row i g = 0) ∧ ∀ i, row i g ≤ row i f + exp (C * s.N) := by
  classical
  choose C₁ h₁ using fun i => (hν i).le_norm
  choose C₂ h₂ using fun i => (hν i).norm_le
  obtain ⟨D, h0, hD⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (eventually_ge_atTop (C₁ i)).and (eventually_ge_atTop (C₂ i)))).exists
  use C - 2 * D - 5
  filter_upwards [eventually_all.2 h₁, eventually_all.2 h₂, body_lemma7 ι fun i : Subtype P => a i, boxes_lemma9 (Fintype.card J) 0 one_pos,
    eventually_all.2 fun i => eventually_all.2 fun j => body_lemma3 (b := b) ι (a i j) one_pos] with s h₁ h₂ hs hJ ha row f hf
  have key k := hs (f · k) (exp (D * s.N) * exp ((C - 2 * D - 5) * s.N)) (by positivity) fun i => by
    grw [← hf i i.2, ← (hD i).2]
    simpa using (norm_le_pi_norm _ k).trans (h₂ i (∑ j, coef ι s (a i j) • f j))
  choose g he hz hg using key
  have near j k : ‖f j k - g k j‖ ≤ exp ((C - D - 2) * s.N) := (hg k j).trans_eq (by simp only [← exp_add]; ring_nf)
  refine ⟨fun j k => g k j, fun j k => hz k j, fun j k => (near j k).trans (by gcongr; linarith), fun i hi => ?_, fun i => ?_⟩
  · exact (congrArg (ν i s.M) (funext fun k => by simpa using he k ⟨i, hi⟩)).trans (map_zero (ν i s.M))
  · refine (le_map_add_map_sub' (ν i s.M) _ (∑ j, coef ι s (a i j) • f j)).trans (add_le_add le_rfl ?_)
    have : ‖∑ j, coef ι s (a i j) • (f j - (g · j))‖ ≤ ∑ _j : J, exp (1 * s.N) * exp ((C - D - 2) * s.N) := norm_sum_le_of_le _ fun j _ => by
      grw [norm_smul, ha, (pi_norm_le_iff_of_nonneg (x := f j - (g · j)) (exp_nonneg _)).2 (near j)]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_zero, mul_one] at this hJ
    grw [h₁, this, hJ, (hD i).1]
    simp only [← exp_add]
    ring_nf; rfl

end PCurvatureTheory.Hull.Boxes.Body
