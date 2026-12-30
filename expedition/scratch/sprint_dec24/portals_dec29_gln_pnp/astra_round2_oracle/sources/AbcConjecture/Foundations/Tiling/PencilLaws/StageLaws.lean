module

public import AbcConjecture.Foundations.Tiling.PencilLaws.ColumnLaw

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)
variable {A B M ι ι' κ κ' : Type} [Fintype A] [Fintype B] [Fintype M] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  (F : Flat) {s G R : ℝ}

theorem WeightedPlacedTensor.deg_grade (a : WeightedPlacedTensor) (g : ∀ v, a.X v → ℕ) (e : ℕ) (h : ∀ x, a.T x ≠ 0 → e ≤ ∑ v, g v (x v)) :
    (a.withTensor fun x => if ∑ v, g v (x v) = e then a.T x else 0).Deg a := by
  classical
  let A (v : a.V) (x x' : ∀ v, a.X v) : Polynomial ℚ := if x v = x' v then Polynomial.X ^ g v (x v) else 0
  have hA (x x') : ∏ v, A v x x' = if x = x' then Polynomial.X ^ ∑ v, g v (x v) else 0 := by
    simp only [A, prod_ite_zero, prod_pow_eq_pow_sum, mem_univ, forall_true_left, funext_iff]
  refine ⟨{ Z := a.V, place := a.y, p := id, p' := id, hp := fun _ => rfl, hp' := fun _ => rfl, A := A
            loc := fun v _ _ _ _ h h' => by simp only [A, h v rfl, h' v rfl] }, e, fun x i hi => ?_,
    fun x x' _ hx => ?_⟩
  · change ∀ v, a.X v at x
    change (∑ x', (∏ v, A v x x') * Polynomial.C (a.T x')).coeff i =
      if i = e then if ∑ v, g v (x v) = e then a.T x else 0 else 0
    simp only [hA, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
      one_mul]
    by_cases h0 : a.T x = 0
    · simp [h0]
    · have := h x h0
      split_ifs <;> first | rfl | omega
  · obtain rfl : x = x' := funext fun v => not_not.1 fun hv => hx v (ite_eq_right hv)
    exact le_rfl

theorem V1_link_le (hs : 0 ≤ s) (t : End B) (u : End A) (k : B → A → ℚ) (hR : 0 ≤ R) (ht : ∀ l, ‖t.d l‖ ≤ R)
    (hu : ∀ l, ‖u.d l‖ ≤ R) : V1 (link s t u k).y ≤ s + 4 * R := by
  have h₀ (p q : E2) : dist (p + q) q = ‖p‖ := by simp
  have h₁ := V1_le_of_dist (link s t u k).y (Sum.elim (fun _ => !₂[0, s]) fun _ => 0) hR (by
    rintro (l | l)
    · exact (h₀ (t.d l) _).trans_le (ht l)
    · exact (dist_zero_right _).trans_le (hu l))
  have h₂ := V1_le_of_mem_hull (Sum.elim (fun _ : t.L => (!₂[0, s] : E2)) fun _ : u.L => 0) ![!₂[0, s], 0] (by
    rintro (l | l)
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩])
  have h₃ : dist (!₂[0, s] : E2) 0 = s := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [V1_pair, h₃] at h₂
  exact h₁.trans (add_le_add h₂ (mul_le_mul_of_nonneg_right Real.pi_le_four hR))

omit [Fintype A] in
theorem End.norm_blk_le {a : ι → End A} (hR : 0 ≤ R) (h : ∀ i l, ‖(a i).d l‖ ≤ R) (o) : ‖(blk a).d o‖ ≤ R := by
  rcases o with _ | ⟨i, l⟩
  exacts [norm_zero.trans_le hR, h i l]

variable (b : κ → End A) (a : ι → End A)

theorem pencil_T (s : ℝ) (m : Matrix κ ι ℚ) (z) : (pencil s b a m).T z =
    m (z (.inl none)) (z (.inr none)) * (pencil s b a fun _ _ => 1).T z := by
  refine Eq.symm ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans (sum_congr rfl fun α _ => ?_)))
  by_cases hβ : z (.inl none) = β.1
  · by_cases hα : z (.inr none) = α.1
    · rw [hβ, hα, ← mul_assoc, ← mul_assoc, mul_ite, mul_one, mul_zero]
    · have h := End.blk_T_of_ne (a := a) (z := fun l => z (.inr l)) hα
      exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h)).trans (mul_eq_zero_of_right _ h).symm
  · have h (c : ℚ) : c * _ * (End.blk a).T α (fun l => z (.inr l)) = 0 := mul_eq_zero_of_left
      (mul_eq_zero_of_right _ (End.blk_T_of_ne (a := b) (z := fun l => z (.inl l)) hβ)) _
    exact (mul_eq_zero_of_right _ (h _)).trans (h _).symm

theorem pencil_eq_withTensor (s : ℝ) (m m' : Matrix κ ι ℚ) (T : (∀ v, (pencil s b a m).X v) → ℚ)
    (h : ∀ z, m' (z (.inl none)) (z (.inr none)) * (pencil s b a fun _ _ => 1).T z = T z) :
    pencil s b a m' = (pencil s b a m).withTensor T :=
  congrArg (pencil s b a m).withTensor (funext fun z => (pencil_T b a s m' z).trans (h z))

theorem tot_pencil (s : ℝ) (m : Matrix κ ι ℚ) (z) : (pencil s b a m).tot z =
    (End.blk b).tot (fun l => z (.inl l)) + (End.blk a).tot (fun l => z (.inr l)) - s * Real.log (Fintype.card A) :=
  (WeightedPlacedTensor.tot_up ..).trans ((congrArg (· + _) (tot_link ..)).trans (sub_eq_add_neg ..).symm)

theorem ex_pencil_zero : (pencil s b a 0).ex F G = 0 :=
  WeightedPlacedTensor.ex_of_zero F G (funext fun z => (pencil_T b a s 0 z).trans (zero_mul _))

theorem ex_pencil_sum (hs : 0 ≤ s) (m : M → Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (pencil s b a (∑ j, m j)).ex F G ≤ ∑ j, (pencil s b a (m j)).ex F G := by
  have hV : V1 (pencil s b a 0).y ≤ G :=
    (V1_link_le hs _ _ (fun _ _ => 0) hR (End.norm_blk_le hR hb) (End.norm_blk_le hR ha)).trans hG
  refine le_trans (le_of_eq (congrArg (WeightedPlacedTensor.ex F G) (pencil_eq_withTensor b a s 0 _ _ fun z => ?_)))
    (WeightedPlacedTensor.ex_sum F (pencil s b a 0) (fun j => (pencil s b a (m j)).T) h0 hV)
  refine (congrArg (· * _) (Matrix.sum_apply ..)).trans ((sum_mul ..).trans (Eq.symm ?_))
  exact (Finset.sum_apply ..).trans (sum_congr rfl fun j _ => pencil_T b a s (m j) z)

theorem ex_pencil_chain [Inhabited M] [dec : DecidableEq M] (m : Matrix κ ι ℚ) (ρ : κ → M) (γ : ι → M)
    (h : ∀ k i, m k i ≠ 0 → ρ k = γ i) (hs : 0 < s) :
    ∑ μ, (pencil s b a fun k i => if ρ k = μ then m k i else 0).ex F s ≤ (pencil s b a m).ex F s := by
  obtain rfl : dec = fun μ μ' => Classical.propDecidable (μ = μ') := Subsingleton.elim ..
  classical
  let c : ∀ v, (pencil s b a m).X v → M :=
    Sum.rec (Option.rec ρ fun _ _ => default) (Option.rec γ fun _ _ => default)
  let S : Finset (pencil s b a m).V := {.inl none, .inr none}
  have hc : (pencil s b a m).Knows S c := fun z hz => by
    have e := h _ _ (left_ne_zero_of_mul ((pencil_T b a s m z).symm.trans_ne hz))
    have hv : ∀ v ∈ S, c v (z v) = ρ (z (.inl none)) := fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · rfl
      · obtain rfl := mem_singleton.1 hv
        exact e.symm
    exact fun u hu v hv' => (hv u hu).trans (hv v hv').symm
  have hV : s ≤ V1 fun v : S => (pencil s b a m).y v := by
    have h₁ := V1_le_of_mem_hull ![(0 : E2) + !₂[0, s], 0] (fun v : S => (pencil s b a m).y v) fun j => by
      refine subset_convexHull ℝ _ ?_
      fin_cases j
      exacts [⟨⟨.inl none, mem_insert_self ..⟩, rfl⟩, ⟨⟨.inr none, mem_insert_of_mem (mem_singleton_self _)⟩, rfl⟩]
    rw [V1_pair] at h₁
    refine le_trans (le_of_eq ?_) h₁
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs.le]
  refine le_trans (le_of_eq (sum_congr rfl fun μ _ => congrArg (WeightedPlacedTensor.ex F s) ?_))
    (WeightedPlacedTensor.ex_chain F (pencil s b a m) S c hc (mem_insert_self ..) hs hV)
  refine pencil_eq_withTensor b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr Iff.rfl (pencil_T b a s m z).symm (zero_mul _))

theorem ex_pencil_grade (m : Matrix κ ι ℚ) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (h : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (hG : 0 < G) : (pencil s b a fun k i => if ρ k + γ i = e then m k i else 0).ex F G ≤ (pencil s b a m).ex F G := by
  let g : ∀ v, (pencil s b a m).X v → ℕ := Sum.rec (Option.rec ρ fun _ _ => 0) (Option.rec γ fun _ _ => 0)
  have hg (z : ∀ v, (pencil s b a m).X v) : ∑ v, g v (z v) = ρ (z (.inl none)) + γ (z (.inr none)) :=
    (Fintype.sum_sum_type fun v => g v (z v)).trans (congrArg₂ (· + ·)
      ((Fintype.sum_option fun v => g (.inl v) (z (.inl v))).trans ((congrArg _ sum_const_zero).trans (add_zero _)))
      ((Fintype.sum_option fun v => g (.inr v) (z (.inr v))).trans ((congrArg _ sum_const_zero).trans (add_zero _))))
  refine le_trans (le_of_eq (congrArg (WeightedPlacedTensor.ex F G) ?_)) ((WeightedPlacedTensor.deg_grade (pencil s b a m) g e fun z hz =>
    (h _ _ (left_ne_zero_of_mul ((pencil_T b a s m z).symm.trans_ne hz))).trans (hg z).ge).ex_le F hG)
  refine pencil_eq_withTensor b a s m _ _ fun z => ?_
  exact (ite_mul ..).trans (if_congr (iff_of_eq (congrArg (· = e) (hg z).symm)) (pencil_T b a s m z).symm (zero_mul _))

omit [Fintype A] in
theorem End.tot_blk_up (c : ℝ) (z) : (blk fun i => (a i).up c).tot z = (blk a).tot z + c := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (blk fun i => (a i).up c).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + c) ((add_zero _).trans (Fintype.sum_option fun o => (blk a).wt o (z o)))).trans ?_
  exact add_right_comm ..

theorem ex_pencil_up' (m : Matrix κ ι ℚ) (c c' : ℝ) :
    (pencil s (fun k => (b k).up c) (fun i => (a i).up c') m).ex F G =
      Real.exp ((c + c') / G) * (pencil s b a m).ex F G := by
  refine Eq.trans (WeightedPlacedTensor.ex_at_of_tot F G ((pencil s b a m).up (c + c'))
    (pencil s (fun k => (b k).up c) (fun i => (a i).up c') m).wt (pencil s b a m).w0 fun z => ?_) (WeightedPlacedTensor.ex_up F _ _)
  have key {x y x' y' w : ℝ} (h : x' = x + c) (h' : y' = y + c') : x' + y' - w = x + y - w + (c + c') := by linarith
  exact (tot_pencil (fun k => (b k).up c) (fun i => (a i).up c') s m z).trans
    ((key (End.tot_blk_up b c _) (End.tot_blk_up a c' _)).trans
      ((WeightedPlacedTensor.tot_up ..).trans (congrArg (· + (c + c')) (tot_pencil b a s m z))).symm)

theorem pencil_img_reindex (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (pencil s b a m).Img (pencil s (b ∘ f) (a ∘ e) (m.submatrix f e)) := by
  refine WeightedPlacedTensor.Img.up (WeightedPlacedTensor.Img.trans ?_ (link_step (End.blk_merge b f) (End.blk_merge a e) _).img) _
  rw [link_comap s _ _ _ _ fun g => ?_]
  · exact WeightedPlacedTensor.Img.refl _
  · exact Fintype.sum_equiv (f.prodCongr (Equiv.refl A)) _ _ fun β =>
      Fintype.sum_equiv (e.prodCongr (Equiv.refl A)) _ _ fun α => rfl

theorem ex_pencil_reindex' (m : Matrix κ ι ℚ) (e : ι' ≃ ι) (f : κ' ≃ κ) :
    (pencil s (b ∘ f) (a ∘ e) (m.submatrix f e)).ex F G = (pencil s b a m).ex F G := by
  refine WeightedPlacedTensor.ex_eq_of_img F G ?_ (pencil_img_reindex b a m e f)
  simpa [Function.comp_assoc] using pencil_img_reindex (s := s) (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm

theorem ex_pencil_col (a' : ι' → End A) (m : Matrix κ ι ℚ) (q : Matrix ι ι' ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').Img (a i)) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (pencil s b a' (m * q)).ex F G ≤
      (pencil s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  rw [pencil, pencil, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (ex_link_col F s _ a a' q h _ hR ha hG))
    (Real.exp_pos _).le
  refine congrArg (fun k => (link s (End.blk b) (End.blk a') k).ex F G) (funext₂ fun β α => ?_)
  split_ifs <;> simp [Matrix.mul_apply]

theorem ex_pencil_row (b' : κ' → End A) (m : Matrix κ ι ℚ) (p : Matrix κ' κ ℚ)
    (h : ∀ k' k, p k' k ≠ 0 → (b' k').Img (b k)) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (hG : 0 < G) :
    (pencil s b' a (p * m)).ex F G ≤
      (pencil s b a m).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (κ × κ')) / G) := by
  rw [pencil, pencil, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_assoc, ex_link_swap, ex_link_swap F G s (End.blk b)]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    (ex_link_col F (-s) _ b b' (fun k k' => p k' k) (fun k k' => h k' k) _ hR hb hG)) (Real.exp_pos _).le
  refine congrArg (fun k => (link (-s) (End.blk a) (End.blk b') k).ex F G) (funext₂ fun α β => ?_)
  split_ifs <;> simp [Matrix.mul_apply, mul_comm]

open Classical in
private theorem pencil_single (k : κ) (i : ι) (c : ℚ) : pencil s b a (Matrix.single k i c) =
    (link s ((End.blk b).comap (Prod.mk k)) ((End.blk a).comap (Prod.mk i)) fun β α =>
      c * if β = α then 1 else 0).up (-(s * Real.log (Fintype.card A))) := by
  refine congrArg (WeightedPlacedTensor.up · _) (link_comap s _ _ _ _ fun f => ?_).symm
  simp [Fintype.sum_prod_type, Matrix.single_apply, ite_and, eq_comm]

open Classical in
theorem pencil_single_img (k : κ) (i : ι) (c : ℚ) : (pencil s b a (Matrix.single k i c)).Img (pair s (b k) (a i)) :=
  pencil_single b a k i c ▸ ((link_smul_img ..).trans
    (link_step (End.blk_slice_loc b k) (End.blk_slice_loc a i) _).img).up _

open Classical in
theorem img_pencil_single (k : κ) (i : ι) : (pair s (b k) (a i)).Img (pencil s b a (Matrix.single k i 1)) := by
  rw [pencil_single]
  simp only [one_mul]
  exact (link_step (End.loc_blk_slice b k) (End.loc_blk_slice a i) _).img.up _

theorem ex_pencil_le_pairs (hs : 0 ≤ s) (m : Matrix κ ι ℚ) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (pencil s b a m).ex F G ≤ ∑ k, ∑ i, (pair s (b k) (a i)).ex F G := by
  classical
  have h := ex_pencil_sum F b a hs (fun p : κ × ι => Matrix.single p.1 p.2 (m p.1 p.2)) hR hb ha hG h0
  simp only [Fintype.sum_prod_type, ← Matrix.matrix_eq_sum_single] at h
  refine h.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_)
  convert (pencil_single_img b a k i (m k i)).ex_le F h0

theorem ex_pair_up (t u : End A) (c c' : ℝ) :
    (pair s (t.up c) (u.up c')).ex F G = Real.exp ((c + c') / G) * (pair s t u).ex F G := by
  rw [pair, pair, link_up, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_left_comm]

end AbcFoundations.Tiling
