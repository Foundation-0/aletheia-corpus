import GaussianModel.Foundations.Existence.VonNeumannAlgebra.PartialTrace

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv

theorem exists_maximal_value {α : Type*} (r : α → α → Prop) (refl : ∀ a, r a a) (trans : ∀ {a b c}, r a b → r b c → r a c) (φ : α → ℝ) {C : ℝ} (b : ∀ a, φ a ≤ C)
    (mono : ∀ {a b}, r a b → φ a ≤ φ b) (up : ∀ a : ℕ → α, (∀ i j, i ≤ j → r (a i) (a j)) → ∃ c, ∀ n, r (a n) c) (a₀ : α) :
    ∃ c, ∀ d, r c d → φ d ≤ φ c := by
  have step a (n : ℕ) : ∃ c, r a c ∧ ∀ d, r a d → φ d ≤ φ c + 1 / (n + 1) := by
    obtain ⟨_, ⟨c, h, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := φ '' {c | r a c}) ⟨_, a, refl a, rfl⟩ (sub_lt_self _ (Nat.one_div_pos_of_nat (n := n)))
    exact ⟨c, h, fun d k => by linarith [le_csSup (s := φ '' {c | r a c}) ⟨C, Set.forall_mem_image.2 fun _ _ => b _⟩ ⟨d, k, rfl⟩]⟩
  choose f h k using step
  let a (n : ℕ) : α := n.rec a₀ fun n a => f a n
  obtain ⟨c, u⟩ := up a fun i j l => by induction l with | refl => exact refl _ | step _ e => exact trans e (h ..)
  refine ⟨c, fun d l => le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨n, e⟩ := exists_nat_one_div_lt p
  exact (k _ n d (trans (u n) l)).trans (add_le_add (mono (u (n + 1))) e.le)

variable {N : Type} [Hermitian N] {x y p q v : N}

theorem exists_unitary_apart (x y : N) : ∃ u ∈ unitary N, ∃ S, x ∈ alg S ∧ u * y * star u ∈ alg Sᶜ := by
  obtain ⟨S, c, m⟩ := exists_alg x; obtain ⟨T, c', m'⟩ := exists_alg y
  obtain ⟨g, f, k⟩ := exists_move_off y Set.countable_empty c (by simp)
  obtain ⟨u, n, -, e⟩ := exists_unitary_move (N := N) c' f
  exact ⟨u, n, S, m, e y m' ▸ k⟩

theorem exists_mul_ne_zero (h : x ≠ 0) (k : y ≠ 0) : ∃ u, x * u * y ≠ 0 := by
  obtain ⟨u, n, S, m, m'⟩ := exists_unitary_apart x y
  refine ⟨u, fun e => ?_⟩
  simpa [← mul_assoc, e, h, k, (Unitary.isUnit_coe (U := ⟨u, n⟩)).star.mul_left_eq_zero, (Unitary.isUnit_coe (U := ⟨u, n⟩)).mul_right_eq_zero]
    using nrm_mul_of_disjoint m m' disjoint_compl_right

theorem eq_scalar_of_central (h : ∀ y, y * x = x * y) : x = τ x • 1 := by
  obtain ⟨u, n, S, m, m'⟩ := exists_unitary_apart x x
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem n, mul_one] at m'
  rw [← expect_of_disjoint m' disjoint_compl_right, expect_of_mem m]

theorem partial_of_isProj (h : IsStarProjection (star v * v)) : v * (star v * v) = v := by
  rw [← supp_proj h, show supp (star v * v) = supp (star v) by simpa using supp_mul_star (star v), mul_supp]

theorem isProj_swap (h : IsStarProjection (star v * v)) : IsStarProjection (v * star v) :=
  ⟨by rw [IsIdempotentElem, ← mul_assoc, mul_assoc v, partial_of_isProj h], .mul_star_self v⟩

theorem exists_partial_le (h : IsStarProjection p) (k : IsStarProjection q) (l : tr p ≤ tr q) : ∃ v, star v * v = p ∧ q * v = v := by
  let α := {v : N // IsStarProjection (star v * v) ∧ v * p = v ∧ q * v = v}
  have nb (v : α) : ‖v.1‖ ≤ 1 := by rw [← sq_le_one_iff₀ (norm_nonneg _), sq, ← CStarRing.norm_star_mul_self]; exact v.2.1.norm_le
  have pyth {v w : α} (e : w.1 * (star v.1 * v.1) = v.1) : ‖w.1 - v.1‖₂ ^ 2 = tr (star w.1 * w.1) - tr (star v.1 * v.1) := by
    have : tr (star v.1 * w.1) = tr (star v.1 * v.1) := by
      nth_rw 3 [← e]; rw [← mul_assoc, tr_cycle, show star v.1 * v.1 * star v.1 = star v.1 by simpa using congrArg star (partial_of_isProj v.2.1)]
    simp [nrm_sq, mul_sub, sub_mul, this, ← tr_star (star w.1 * v.1)]
  obtain ⟨⟨v, a, b, c⟩, max⟩ := exists_maximal_value (fun v w : α => w.1 * (star v.1 * v.1) = v.1) (fun v => partial_of_isProj v.2.1)
    (fun {u v w} e e' => by
      have : star v.1 * v.1 * (star u.1 * u.1) = star u.1 * u.1 := by
        have s : star u.1 * u.1 * star v.1 = star u.1 := by simpa using congrArg star e
        rw [← sub_eq_zero, ← CStarRing.star_mul_self_eq_zero_iff]
        have := v.2.1.1.eq; have := u.2.1.1.eq
        simp only [star_sub, star_mul, star_star]
        calc _ = star u.1 * u.1 * (star v.1 * v.1 * (star v.1 * v.1) - star v.1 * v.1) * (star u.1 * u.1) -
              (star u.1 * u.1 * star v.1) * (v.1 * (star u.1 * u.1)) + star u.1 * u.1 * (star u.1 * u.1) := by noncomm_ring
          _ = 0 := by rw [s, e, v.2.1.1, u.2.1.1]; simp
      rw [← this, ← mul_assoc, e', e])
    (fun v => tr (star v.1 * v.1)) (fun v => tr_mono v.2.1.le_one) (fun e => sub_nonneg.1 (pyth e ▸ sq_nonneg _))
    (fun v m => by
      have t := tendsto_atTop_ciSup (f := fun n => tr (star (v n).1 * (v n).1)) (fun i j l => sub_nonneg.1 (pyth (m i j l) ▸ sq_nonneg _))
        ⟨tr 1, Set.forall_mem_range.2 fun n => tr_mono (v n).2.1.le_one⟩
      obtain ⟨w, t⟩ := exists_conv (fun n => nb (v n)) <| Metric.cauchySeq_iff'.2 fun ε e =>
        (Metric.cauchySeq_iff'.1 t.cauchySeq (ε ^ 2) (by positivity)).imp fun i d n l => by
          rw [dist_toL2, ← sq_lt_sq₀ (by simp) e.le, pyth (m i n l)]; exact (le_abs_self _).trans_lt (d n l)
      exact ⟨⟨w, (t.star.mul t (c := 1) (by simp [nb])).isProj (.of_forall fun n => (v n).2.1), (t.mul_const p).eq t (.of_forall fun n => (v n).2.2.1),
        (t.const_mul q).eq t (.of_forall fun n => (v n).2.2.2)⟩, fun i => (t.mul_const _).eq .const (eventually_atTop.2 ⟨i, m i⟩)⟩)
    ⟨0, by simp⟩
  refine ⟨v, not_not.1 fun ne => ?_, c⟩
  have p' := a.sub_of_mul_eq_left h (by rw [mul_assoc, b])
  obtain ⟨u, n⟩ := exists_mul_ne_zero (x := q - v * star v) (y := p - star v * v)
    (fun e => ne (eq_of_le_of_tr (sub_nonneg.1 p'.nonneg) (by rwa [tr_comm, ← sub_eq_zero.1 e]))) (sub_ne_zero.2 (Ne.symm ne))
  obtain ⟨w, P⟩ := exists_polar ((q - v * star v) * u * (p - star v * v))
  have b' : p * star v = star v := by simpa [h.2.star_eq] using congrArg star b
  have c' : star v * q = star v := by simpa [k.2.star_eq] using congrArg star c
  have a' : star v * v * star v = star v := by simpa using congrArg star (partial_of_isProj a)
  have e₁ : star v * w = 0 := P.left_zero.2 (by simp only [← mul_assoc, mul_sub (star v), c', a', sub_self, zero_mul])
  have e₂ : w * star v = 0 := P.right_zero.2 (by rw [mul_assoc, sub_mul p, b', a', sub_self, mul_zero])
  have e₃ : (q - 1) * w = 0 := P.left_zero.2 (by simp only [← mul_assoc, sub_mul q 1, mul_sub q, k.1.eq, c, one_mul, sub_self])
  have e₄ : w * (p - 1) = 0 := P.right_zero.2 (by simp only [mul_assoc, sub_mul p, mul_sub _ p 1, h.1.eq, b, mul_one, sub_self, mul_zero])
  have e : star (v + w) * (v + w) = star v * v + star w * w := by simp [mul_add, add_mul, e₁, show star w * v = 0 by simpa using congrArg star e₁]
  rw [sub_mul, sub_eq_zero] at e₃; rw [mul_sub, sub_eq_zero] at e₄
  have := max ⟨v + w, by rw [e, add_comm]; exact P.isProj'.add a (by rw [mul_assoc, ← mul_assoc w, e₂]; simp), by simp [add_mul, b, e₄], by simp [mul_add, c, e₃]⟩
    (by simp only [add_mul, partial_of_isProj a, ← mul_assoc w, e₂, zero_mul, add_zero])
  simp only [e, map_add, add_le_iff_nonpos_right, tr_comm (star w), P.mul_star] at this
  exact n (rank_eq_zero.1 (this.antisymm (rank_nonneg _)))

theorem exists_partial (h : IsStarProjection p) (k : IsStarProjection q) (e : tr p = tr q) : ∃ v, star v * v = p ∧ v * star v = q := by
  obtain ⟨v, rfl, c⟩ := exists_partial_le h k e.le
  exact ⟨v, rfl, eq_of_le_of_tr (((isProj_swap h).le_iff_mul_eq_right k).2 (by rw [← mul_assoc, c])) (by rw [← e, tr_comm])⟩

theorem exists_unitary_extend (h : IsStarProjection (star v * v)) : ∃ u ∈ unitary N, u * (star v * v) = v := by
  obtain ⟨w, a, b⟩ := exists_partial h.one_sub (isProj_swap h).one_sub (by simp [tr_comm v])
  have k := partial_of_isProj (a ▸ h.one_sub)
  have s : star v * v * star v = star v := by simpa using congrArg star (partial_of_isProj h)
  have e₁ : star v * w = 0 := by rw [← k, ← mul_assoc w, b]; simp [← mul_assoc, mul_sub, s]
  have e₂ : w * star v = 0 := by rw [← k, a, mul_assoc]; simp [sub_mul, s]
  refine ⟨v + w, ⟨?_, ?_⟩, by simp [add_mul, partial_of_isProj h, ← mul_assoc w, e₂]⟩
  · simp [mul_add, add_mul, a, e₁, show star w * v = 0 by simpa using congrArg star e₁]
  · simp [mul_add, add_mul, b, e₂, show v * star w = 0 by simpa using congrArg star e₂]

theorem exists_unitary_polar (x : N) : ∃ u ∈ unitary N, u * CFC.abs x = x := by
  obtain ⟨v, P⟩ := exists_polar x
  refine (exists_unitary_extend P.isProj').imp fun u e => ⟨e.1, ?_⟩
  simpa only [mul_assoc, P.mul_abs, P.star_mul] using congrArg (· * CFC.abs x) e.2

variable [Constants N] {A B : Sp N} {c : ℝ}

theorem exists_unitary_smul (e : rk A = rk B) : ∃ u ∈ unitary N, u • A = B := by
  obtain ⟨v, a, b⟩ := exists_partial (isStarProjection_pr A) (isStarProjection_pr B) (by simpa)
  exact (exists_unitary_extend (a ▸ isStarProjection_pr A)).imp fun u e => ⟨e.1, by rw [smul_def, ← a, e.2, ← im_mul_star, b, image_projection]⟩

theorem exists_small (p : 0 < c) : ∃ A : Sp N, 0 < rk A ∧ rk A < c := by
  obtain ⟨x, s, z, n⟩ : ∃ x : N, IsSelfAdjoint x ∧ tr x = 0 ∧ x ≠ 0 := by
    obtain ⟨x, n⟩ := Hermitian.not_scalar (N := N)
    contrapose! n
    exact LinearMap.congr_fun (LinearMap.ext_on (f := .id) (g := τ.smulRight 1) CStarAlgebra.span_nonneg fun y (p : 0 ≤ y) => by
      simpa [τ_eq_tr (.of_nonneg p), sub_eq_zero] using n (y - tr y • 1) (by simp [IsSelfAdjoint, p.star_eq]) (by simp)) x
  rw [← CFC.posPart_sub_negPart x] at z n
  rw [map_sub, sub_eq_zero] at z
  have a : x⁺ ≠ 0 := fun h => n (by simp [h, eq_zero_of_tr (CFC.negPart_nonneg x) (by simp [← z, h])])
  have b : x⁻ ≠ 0 := fun h => a (eq_zero_of_tr (CFC.posPart_nonneg x) (by simp [z, h]))
  have pos {x : N} (h : x ≠ 0) : 0 < rank x := (rank_nonneg x).lt_of_ne' (by simpa)
  obtain ⟨m, l⟩ := exists_pow_lt_of_lt_one p (y := rank x⁺) (by have := le_rank_mul x⁺ x⁻; simp at this; linarith [pos b])
  suffices ∃ y : N, rank y = rank x⁺ ^ m from let ⟨y, e⟩ := this; ⟨im y, by simp [e, l, pow_pos (pos a)]⟩
  clear l
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m h =>
    obtain ⟨y, e⟩ := h
    obtain ⟨S, c, m⟩ := exists_alg y
    obtain ⟨g, -, k⟩ := exists_move_off x⁺ Set.countable_empty c (by simp)
    exact ⟨_, (rank_mul_of_disjoint m k disjoint_compl_right).trans (by simp [e, pow_succ])⟩

theorem exists_between_rk (l : A ≤ B) (h : rk A ≤ c) (k : c ≤ rk B) : ∃ C, A ≤ C ∧ C ≤ B ∧ rk C = c := by
  obtain ⟨⟨C, a, b, r⟩, max⟩ := exists_maximal_value (α := {C // A ≤ C ∧ C ≤ B ∧ rk C ≤ c}) (· ≤ ·) le_refl le_trans (rk ·.1) (·.2.2.2) (fun l => rk_mono l)
    (fun C m => by
      obtain ⟨p, t⟩ := exists_conv_of_monotone (a := fun n => pr (C n).1) (fun i j l => projection_le_projection_iff.2 (m i j l)) (by simp) (by simp)
      obtain ⟨D, rfl⟩ := exists_pr_eq_of_isStarProjection (t.isProj (.of_forall fun _ => isStarProjection_pr _))
      have u i : (C i).1 ≤ D := projection_le_projection_iff.1 (Conv.const.le t (eventually_atTop.2 ⟨i, fun j l => projection_le_projection_iff.2 (m i j l)⟩))
      exact ⟨⟨D, (C 0).2.1.trans (u 0), projection_le_projection_iff.1 (t.le .const (.of_forall fun n => projection_le_projection_iff.2 (C n).2.2.1)),
        trace_projection D ▸ le_of_tendsto' t.tr fun n => by simpa using (C n).2.2.2⟩, u⟩) ⟨A, le_rfl, l, h⟩
  refine ⟨C, a, b, r.antisymm (not_lt.1 fun lt => ?_)⟩
  obtain ⟨D, p, s⟩ := exists_small (N := N) (sub_pos.2 lt)
  obtain ⟨v, e, f⟩ := exists_partial_le (isStarProjection_pr D) (isStarProjection_pr (B ⊓ perp C))
    (by rw [trace_projection, trace_projection]; linarith [rk_sup_add_inf B (perp C), rk_le_one (B ⊔ perp C), rk_perp C])
  have i := le_inf_iff.1 (im_le.2 f)
  have : rk (im v ⊔ C) = rk D + rk C := by
    rw [← trace_projection, pr_sup_of_le_perp i.2, map_add, ← im_mul_star, projection_im_of_isStarProjection (isProj_swap (e ▸ isStarProjection_pr D)), tr_comm, e]; simp
  linarith [max ⟨im v ⊔ C, a.trans le_sup_right, sup_le i.1 b, by linarith⟩ (le_sup_right (a := im v))]

theorem exists_le_rk (p : 0 ≤ c) (h : c ≤ rk A) : ∃ B ≤ A, rk B = c := (exists_between_rk bot_le (by simpa [rk_bot]) h).imp fun _ => And.right

end GaussianFoundations.Existence
