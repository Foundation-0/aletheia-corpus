import PCurvature.Hull.Use.Boxes

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Real NNReal Polynomial Pointwise

variable {T I J m m' σ Λ : Type} {𝓢 : Scale T} [Fintype m] [Fintype m'] [Fintype σ] [Fintype Λ] [Fintype I] [Fintype J]

section
variable {S S' : T → Set (m → MvPolynomial σ ℂ)}

section
omit [Fintype m] [Fintype m'] [Fintype σ]

theorem IsBox.boxed (h : IsBox 𝓢 S) : Boxed 𝓢 S := ⟨S, h, .of_subset fun _ => le_rfl, .of_subset fun _ => le_rfl⟩

theorem Boxed.congr (h : Boxed 𝓢 S) (le : Within 𝓢 S S') (ge : Within 𝓢 S' S) : Boxed 𝓢 S' :=
  h.imp fun _ h => ⟨h.1, ge.trans h.2.1, h.2.2.trans le⟩

theorem Boxed.comp (h : Boxed 𝓢 S) (e : m' → m) : Boxed 𝓢 fun t => (· ∘ e) '' S t :=
  have ⟨_, h, a, b⟩ := h
  ⟨_, h.comp e, a.map fun _ => .funLeft ℂ (MvPolynomial σ ℂ) e, b.map fun _ => .funLeft ℂ (MvPolynomial σ ℂ) e⟩

theorem Boxed.smul (h : Boxed 𝓢 S) (c : ℝ) : Boxed 𝓢 fun t => (exp (c * 𝓢.N t) : ℂ) • S t := by
  obtain ⟨B, h, a, b⟩ := h
  let f (t : T) : (m → MvPolynomial σ ℂ) →ₗ[ℂ] m → MvPolynomial σ ℂ := (exp (c * 𝓢.N t) : ℂ) • LinearMap.id
  have e (t : T) (S) : f t '' S = (exp (c * 𝓢.N t) : ℂ) • S := rfl
  exact ⟨_, h.smul c, by simpa only [e] using a.map f, by simpa only [e] using b.map f⟩

theorem Boxed.pi {S : Λ → T → Set (m → MvPolynomial σ ℂ)} (h : ∀ l, Boxed 𝓢 (S l)) :
    Boxed 𝓢 fun t => {f : Λ × m → MvPolynomial σ ℂ | ∀ l, (fun μ => f (l, μ)) ∈ conv (S l t)} := by
  choose B h a b using h
  have mono {S B : Λ → T → Set (m → MvPolynomial σ ℂ)} (h : ∀ l, Within 𝓢 (S l) (B l)) :
      Within (V := Λ × m → MvPolynomial σ ℂ) 𝓢 (fun t => {f | ∀ l, (fun μ => f (l, μ)) ∈ conv (S l t)}) fun t => {f | ∀ l, (fun μ => f (l, μ)) ∈ conv (B l t)} := by
    refine .of_shrink fun ε hε => ?_
    have (l : Λ) := (h l).shrink hε
    filter_upwards [eventually_all.2 this] with t h f hf l using h l (fun μ => f (l, μ)) (hf l)
  have (l : Λ) : IsBox 𝓢 fun t => conv (B l t) := (h l).congr (h l).convex
  have := IsBox.pi this
  exact ⟨_, this, mono a, mono b⟩

end

theorem Boxed.image (h : Boxed 𝓢 S) (A : T → m' → m → ℂ) (hA : ∀ i j, (A · i j) ∈ 𝓢.coeffs) :
    Boxed 𝓢 fun t => (fun f i => ∑ j, A t i j • f j) '' S t := by
  obtain ⟨B, h, a, b⟩ := h
  let f (t) : (m → MvPolynomial σ ℂ) →ₗ[ℂ] m' → MvPolynomial σ ℂ := .pi fun i => ∑ j, A t i j • .proj j
  have e (t) : ⇑(f t) = fun f i => ∑ j, A t i j • f j := by funext g i; simp [f]
  exact ⟨_, h.image A hA, by simpa only [e] using a.map f, by simpa only [e] using b.map f⟩

theorem Boxed.inter (h : Boxed 𝓢 S) (h' : Boxed 𝓢 S') : Boxed 𝓢 fun t => conv (S t) ∩ conv (S' t) := by
  obtain ⟨B, h, a, b⟩ := h
  obtain ⟨B', h', a', b'⟩ := h'
  refine ⟨_, (h.congr h.convex).inter (h'.congr h'.convex), .of_shrink fun ε hε => ?_, .of_shrink fun ε hε => ?_⟩
  · filter_upwards [a.shrink hε, a'.shrink hε] with t h h' f hf using ⟨h f hf.1, h' f hf.2⟩
  · filter_upwards [b.shrink hε, b'.shrink hε] with t h h' f hf using ⟨h f hf.1, h' f hf.2⟩

theorem Boxed.iUnion {S : Λ → T → Set (m → MvPolynomial σ ℂ)} (h : ∀ l, Boxed 𝓢 (S l)) : Boxed 𝓢 fun t => ⋃ l, S l t := by
  classical
  refine ((pi h).image (fun _ (μ : m) k => if k.2 = μ then 1 else 0) fun i j => ?_).congr (.of_const (∑ _ : Λ, 1) ?_) (.of_subset fun t f hf => ?_)
  · split_ifs; exacts [one_mem _, zero_mem _]
  · rintro t _ ⟨f, hf, rfl⟩
    convert Combo.sum .univ fun l _ => Combo.subset (hf l) (Set.subset_iUnion (S · t) l) using 1
    funext μ; simp [Fintype.sum_prod_type]
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
  refine ⟨fun k => if k.1 = l then f k.2 else 0, fun k => ?_, by funext μ; simp only [ite_smul, one_smul, zero_smul]; simp [Fintype.sum_prod_type]⟩
  dsimp only
  split_ifs with e
  exacts [.mem (e ▸ hl), Combo.zero.mono zero_le_one]

theorem Boxed.union (h : Boxed 𝓢 S) (h' : Boxed 𝓢 S') : Boxed 𝓢 fun t => S t ∪ S' t := by
  simpa only [Set.union_eq_iUnion] using iUnion (𝓢 := 𝓢) (S := fun (b : Bool) t => cond b (S t) (S' t)) (by simp [h, h'])

theorem Boxed.add (h : Boxed 𝓢 S) (h' : Boxed 𝓢 S') : Boxed 𝓢 fun t => conv (S t) + conv (S' t) := by
  refine (h.union h').congr (.of_subset ?_) (.of_const (1 + 1) ?_)
  · rintro t f (h | h)
    exacts [⟨f, .mem h, 0, Combo.zero.mono zero_le_one, add_zero f⟩, ⟨0, Combo.zero.mono zero_le_one, f, .mem h, zero_add f⟩]
  · rintro t _ ⟨f, hf, g, hg, rfl⟩
    exact (Combo.subset hf Set.subset_union_left).add (Combo.subset hg Set.subset_union_right)

end

namespace Use
variable [DecidableEq σ] {W : ℕ}

def index (k : σ → Fin W) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => k s

theorem eq_sum {f : MvPolynomial σ ℂ} (h : ∀ s, f.degreeOf s < W) : f = ∑ k : σ → Fin W, f.coeff (index k) • ∏ s, MvPolynomial.X s ^ (k s : ℕ) := by
  refine f.as_sum.trans (Finset.sum_bij_ne_zero (fun k hk _ s => ⟨k s, (MvPolynomial.monomial_le_degreeOf s hk).trans_lt (h s)⟩) (by simp)
    (fun _ _ _ _ _ _ e => Finsupp.ext fun s => congrArg Fin.val (congrFun e s)) (fun k _ ne => ?_) fun k _ _ => ?_)
  · have := left_ne_zero_of_smul ne
    exact ⟨index k, by simpa, by simpa, rfl⟩
  · simp [index, MvPolynomial.monomial_eq, MvPolynomial.smul_eq_C_mul]

end Use

namespace Box
variable (B : Box m σ)
omit [Fintype m]

def tuples (A : B.I → B.J → ℂ) (N : ℕ) : Set (B.J → MvPolynomial σ ℂ) :=
  {f | f ∈ degs B.degree N ∧ (∀ j k, ‖(f j).coeff k‖ ≤ (B.size : ℝ) ^ N) ∧
    ∀ i z, (∀ s, dist (z s) (B.centre i s) ≤ B.radius i s) → ‖∑ j, A i j * (f j).eval z‖ ≤ (B.bound i : ℝ) ^ N}

theorem body_eq_jet (A W N) : B.body A W N = jet W '' ((· ∘ B.out) '' B.tuples A N) := by
  refine Set.ext fun x => ⟨fun ⟨f, deg, size, le, e⟩ => ⟨_, ⟨f, ⟨deg, size, le⟩, rfl⟩, funext fun k => (e k.1 k.2).symm⟩, ?_⟩
  rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨f, hf.1, hf.2.1, hf.2.2, fun _ _ => rfl⟩

omit [Fintype σ] in
theorem smul_mem_tuples {A N f} (h : f ∈ B.tuples A N) {c : ℂ} (hc : ‖c‖ ≤ 1) : c • f ∈ B.tuples A N := by
  have one (z : ℂ) : ‖c * z‖ ≤ ‖z‖ := by grw [norm_mul, hc, one_mul]
  refine ⟨mem_degs.2 fun j s k lt => by simp [mem_degs.1 h.1 j s k lt], fun j k => by simpa using (one _).trans (h.2.1 j k), fun i z hz => ?_⟩
  simpa only [Pi.smul_apply, MvPolynomial.smul_eval, Finset.mul_sum, mul_left_comm] using (one _).trans (h.2.2 i z hz)

open Use in
theorem boxed (A : T → B.I → B.J → ℂ) (hA : ∀ i j, (A · i j) ∈ 𝓢.coeffs) : Boxed 𝓢 fun t => B.tuples (A t) (𝓢.N t) := by
  classical
  obtain ⟨K, hK, mem⟩ : ∃ K, Cut 𝓢 K ∧ ∀ t (f : B.J → MvPolynomial σ ℂ), f ∈ K t ↔
      (∀ j z, (∀ s, dist (z s) (0 : ℂ) ≤ 1) → ‖(f j).eval z‖ ≤ (B.size : ℝ) ^ 𝓢.N t) ∧
      ∀ i z, (∀ s, dist (z s) (B.centre i s) ≤ B.radius i s) → ‖∑ j, A t i j * (f j).eval z‖ ≤ (B.bound i : ℝ) ^ 𝓢.N t := by
    have a (j : B.J) := Cut.le (form (σ := σ) (𝓢 := 𝓢) (m := Unit) 1 fun _ => j) (fun _ => 0) (fun _ => one_pos) B.size
    have b (i : B.I) := Cut.le (form (σ := σ) (𝓢 := 𝓢) (fun j => ⟨(A · i j), hA i j⟩) id) (B.centre i) (B.radius_pos i) (B.bound i)
    exact ⟨_, (Cut.all a).inter (Cut.all b), by simp⟩
  have sub (t) : degs B.degree (𝓢.N t) ∩ K t ⊆ B.tuples (A t) (𝓢.N t) :=
    fun f h => ⟨h.1, fun j => Use.norm_coeff_le (((mem t f).1 h.2).1 j), ((mem t f).1 h.2).2⟩
  have : IsBox 𝓢 fun t => degs B.degree (𝓢.N t) ∩ K t := by
    refine ⟨B.J, inferInstance, id, B.degree, K, hK, ⟨B.size, .of_forall fun t f h j k => ((sub t h).2.1 j k).trans ?_⟩, by simp⟩
    rw [mul_comm, exp_nat_mul]; gcongr; linarith [add_one_le_exp (B.size : ℝ)]
  refine this.boxed.congr (.of_subset sub) (.of_shrink fun ε hε => ?_)
  obtain ⟨w, hw⟩ := (eventually_all.2 fun j => eventually_all.2 fun s => tendsto_natCast_atTop_atTop.eventually_gt_atTop (B.degree j s : ℝ)).exists
  filter_upwards [𝓢.tendsto.eventually (poly_le_exp (w ^ Fintype.card σ) (Fintype.card σ) hε), 𝓢.tendsto.eventually_gt_atTop 0] with t le pos f hf
  have h := B.smul_mem_tuples hf (c := exp (-(ε * 𝓢.N t))) (by rw [Complex.norm_of_nonneg (exp_nonneg _), exp_le_one_iff, neg_nonpos]; positivity)
  refine ⟨h.1, (mem ..).2 ⟨fun j z hz => ?_, h.2.2⟩⟩
  rw [Pi.smul_apply, MvPolynomial.smul_eval, norm_mul, Complex.norm_of_nonneg (exp_nonneg _), exp_neg, inv_mul_le_iff₀ (exp_pos _),
    Use.eq_sum (f := f j) (W := w * 𝓢.N t) fun s => Nat.cast_lt.1 ((hf.1 j s).trans_lt (by push_cast; gcongr; exact hw j s)), map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => (B.size : ℝ) ^ 𝓢.N t) fun k _ => ?_).trans (by grw [← le]; simp [mul_pow])
  rw [MvPolynomial.smul_eval, norm_mul, map_prod, norm_prod]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (by simp) fun s _ => by
    simpa using pow_le_one₀ (n := k s) dist_nonneg (hz s))).trans (hf.2.1 j _)

end Box

def Use.toMv : (m → ℂ[X]) ≃ₗ[ℂ] m → MvPolynomial Unit ℂ := .piCongrRight fun _ => (MvPolynomial.uniqueAlgEquiv ℂ Unit).symm.toLinearEquiv

omit [Fintype m] in
theorem Use.toMv_apply (f : m → ℂ[X]) (μ) : toMv f μ = toMvPolynomial () (f μ) := rfl

theorem Use.coeff_toMv (f : ℂ[X]) (k) : (toMvPolynomial () f).coeff k = f.coeff (k ()) := by
  induction f using Polynomial.induction_on' with
  | add _ _ a b => simp [a, b]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial, MvPolynomial.coeff_X_pow, Finsupp.unique_ext_iff, eq_comm]

open Use

def box₁ (A : I → J → ℂ) (D C : ℝ) (c : I → ℂ) (r b : I → ℝ) (N : ℕ) : Set (J → ℂ[X]) :=
  {f | (∀ j, (f j).natDegree ≤ D * N) ∧ (∀ j k, ‖(f j).coeff k‖ ≤ exp (C * N)) ∧
    ∀ i z, dist z (c i) ≤ r i → ‖∑ j, A i j * (f j).eval z‖ ≤ exp (b i * N)}

namespace Boxed₁
variable {S S' : T → Set (m → ℂ[X])}

omit [Fintype m] in
theorem congr (h : Boxed₁ 𝓢 S) (le : Within 𝓢 S S') (ge : Within 𝓢 S' S) : Boxed₁ 𝓢 S' :=
  Boxed.congr h (le.map fun _ => toMv.toLinearMap) (ge.map fun _ => toMv.toLinearMap)

theorem image (h : Boxed₁ 𝓢 S) (A : T → m' → m → ℂ) (hA : ∀ i j, (A · i j) ∈ 𝓢.coeffs) :
    Boxed₁ 𝓢 fun t => (fun f i => ∑ j, A t i j • f j) '' S t := by simpa [Boxed₁, Set.image_image] using Boxed.image h A hA

omit [Fintype m] [Fintype m'] in
theorem comp (h : Boxed₁ 𝓢 S) (e : m' → m) : Boxed₁ 𝓢 fun t => (· ∘ e) '' S t := by
  simpa [Boxed₁, Set.image_image, Function.comp_def] using Boxed.comp h e

theorem iUnion {S : Λ → T → Set (m → ℂ[X])} (h : ∀ l, Boxed₁ 𝓢 (S l)) : Boxed₁ 𝓢 fun t => ⋃ l, S l t := by
  simpa [Boxed₁, Set.image_iUnion] using Boxed.iUnion h

omit [Fintype m] in
theorem of_boxed {S : T → Set (m → MvPolynomial Unit ℂ)} (h : Boxed 𝓢 S) : Boxed₁ 𝓢 fun t => toMv ⁻¹' S t :=
  h.congr (.of_subset fun t => (toMv.surjective.image_preimage (S t)).ge) (.of_subset fun t => Set.image_preimage_subset toMv (S t))

theorem box (A : T → I → J → ℂ) (hA : ∀ i j, (A · i j) ∈ 𝓢.coeffs) {D : ℝ} (hD : 0 ≤ D) (C : ℝ) (c : I → ℂ) {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (b : I → ℝ) : Boxed₁ 𝓢 fun t => box₁ (A t) D C c r b (𝓢.N t) := by
  lift D to ℝ≥0 using hD
  have deg (N : ℕ) (f : J → ℂ[X]) : toMv f ∈ degs (fun _ _ => D) N ↔ ∀ j, (f j).natDegree ≤ (D : ℝ) * N := by
    have h0 : 0 ≤ (D : ℝ) * N := by positivity
    simp only [mem_degs, toMv_apply, coeff_toMv, ← Nat.le_floor_iff h0, natDegree_le_iff_coeff_eq_zero, Nat.floor_lt h0]
    exact ⟨fun h j k => by simpa using h j () (.single () k), fun h j _ k => h j _⟩
  convert of_boxed (Box.boxed (m := J) ⟨I, J, id, fun _ _ => D, (exp C).toNNReal, fun i _ => c i, fun i _ => r i, fun i _ => hr i, fun i => (exp (b i)).toNNReal⟩ A hA)
    using 2 with t
  refine Set.ext fun f => and_congr (deg ..).symm ?_
  simp [toMv_apply, coeff_toMv, exp_nonneg, ← exp_nat_mul, mul_comm (𝓢.N t : ℝ), (Equiv.funUnique Unit ℂ).forall_congr_left,
    (Finsupp.equivFunOnFinite.trans (.funUnique Unit ℕ)).forall_congr_left]

end Boxed₁

end PCurvatureTheory.Hull
