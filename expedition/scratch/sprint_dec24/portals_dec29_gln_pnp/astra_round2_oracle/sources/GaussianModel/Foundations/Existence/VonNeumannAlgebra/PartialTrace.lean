import GaussianModel.Foundations.Existence.VonNeumannAlgebra.ConditionalExpectation
import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Subspace

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Equiv Set
variable {N : Type} [Hermitian N] {x y z : N} {S T R : Set Site} {g h : Perm Site}

theorem move_move (g h : Perm Site) (x : N) : move g (move h x) = move (g * h) x := by rw [map_mul]; rfl
@[gcongr] theorem alg_mono (l : S ⊆ T) : alg (N := N) S ≤ alg T := fun _ ⟨R, k, e⟩ => ⟨R, k.trans l, e⟩
theorem move_fixed (m : x ∈ alg S) (f : ∀ s ∈ S, g s = s) : move g x = x := let ⟨_, l, _, e⟩ := m; e g fun s k => f s (l k)

theorem mem_alg_iff (c : S.Countable) : x ∈ alg S ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → move g x = x :=
  ⟨fun m _ => move_fixed m, fun e => ⟨S, le_rfl, c, e⟩⟩

theorem exists_countable_alg (m : x ∈ alg S) : ∃ T ⊆ S, T.Countable ∧ x ∈ alg T := let ⟨T, l, c, e⟩ := m; ⟨T, l, c, T, le_rfl, c, e⟩
theorem exists_alg (x : N) : ∃ S : Set Site, S.Countable ∧ x ∈ alg S := (exists_countable_alg (Hermitian.mem_univ x)).imp fun _ => And.right

theorem eventually_alg (x : N) : ∀ᶠ S in Site.large, x ∈ alg S :=
  let ⟨_, c, m⟩ := exists_alg x; (Site.eventually_subset c).mono fun _ l => alg_mono l m

theorem exists_alg_family {α : Type*} [Countable α] (x : α → N) : ∃ S : Set Site, S.Countable ∧ ∀ a, x a ∈ alg S :=
  Site.exists_large (eventually_countable_forall.2 fun a => eventually_alg (x a))

theorem move_congr (m : x ∈ alg S) (e : ∀ s ∈ S, g s = h s) : move g x = move h x := by
  nth_rw 2 [← move_fixed (g := h⁻¹ * g) m (by simp +contextual [e])]; rw [move_move, mul_inv_cancel_left]

theorem move_mem (m : x ∈ alg S) (g : Perm Site) : move g x ∈ alg (g '' S) :=
  let ⟨T, l, c, m⟩ := exists_countable_alg m
  ⟨g '' T, image_mono l, c.image g, fun h f => (move_move ..).trans (move_congr m fun s k => f _ ⟨s, k, rfl⟩)⟩

@[simp] theorem move_mem_iff : move g x ∈ alg (g '' S) ↔ x ∈ alg S :=
  ⟨fun m => by simpa [move_move, ← image_comp, -map_inv] using move_mem m g⁻¹, (move_mem · g)⟩

instance : IsVonNeumannSubalgebra (alg (N := N) S) := ⟨fun t m => by
  choose T l c m using fun n => exists_countable_alg (m n)
  exact ⟨_, iUnion_subset l, countable_iUnion c, fun g f =>
    (t.map (τ_move g)).eq t (.of_forall fun n => move_fixed (alg_mono (subset_iUnion T n) (m n)) f)⟩⟩

theorem exists_move_off (x : N) (c : S.Countable) (c' : R.Countable) (d : Disjoint S R) : ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ move g x ∈ alg Rᶜ :=
  let ⟨_, k, m⟩ := exists_alg x
  let ⟨g, f, d⟩ := Site.exists_move_off c k c' d
  ⟨g, f, alg_mono d.subset_compl_left (move_mem m g)⟩

theorem mem_alg_inter (m : x ∈ alg S) (m' : x ∈ alg T) : x ∈ alg (S ∩ T) := by
  obtain ⟨S, l, c, m⟩ := exists_countable_alg m
  obtain ⟨T, l', c', m'⟩ := exists_countable_alg m'
  refine ⟨S ∩ T, inter_subset_inter l l', c.mono inter_subset_left, fun h f => ?_⟩
  obtain ⟨g, e, d⟩ := exists_copy (T := T \ S) c (c'.mono sdiff_le) (c'.union (c'.image h)) disjoint_sdiff_right
  obtain ⟨k, a, b⟩ := Site.exists_glue₂ c' ((c'.mono (sdiff_le (b := S))).image g) h 1 (d.mono_left subset_union_left)
    (by simpa using d.mono_left subset_union_right)
  rw [← move_congr m' a, ← move_fixed m e]
  refine move_fixed (move_mem m' g) ?_
  rintro _ ⟨s, t, rfl⟩
  by_cases i : s ∈ S
  · rw [e s i, a s t, f s ⟨i, t⟩]
  · exact b _ ⟨s, ⟨t, i⟩, rfl⟩

theorem commute_of_disjoint (m : x ∈ alg S) (m' : y ∈ alg T) (d : Disjoint S T) : Commute x y := Hermitian.commute m (alg_mono d.subset_compl_left m')
theorem τ_mul_of_disjoint (m : x ∈ alg S) (m' : y ∈ alg T) (d : Disjoint S T) : τ (x * y) = τ x * τ y := Hermitian.τ_mul m (alg_mono d.subset_compl_left m')

theorem nrm_mul_of_disjoint (m : x ∈ alg S) (m' : y ∈ alg T) (d : Disjoint S T) : ‖x * y‖₂ = ‖x‖₂ * ‖y‖₂ := by
  have := τ_mul_of_disjoint (mul_mem (star_mem m) m) (mul_mem m' (star_mem m')) d
  rw [τ_comm y, ← mul_assoc, τ_cycle, ← mul_assoc, ← star_mul, mul_assoc] at this
  simp only [τ_star_mul_self, ← Complex.ofReal_mul, Complex.ofReal_inj, ← mul_pow] at this
  exact (sq_eq_sq₀ (by simp) (mul_nonneg (by simp) (by simp))).1 this

theorem exists_unitary_move (c : S.Countable) (f : ∀ s ∈ R, g s = s) : ∃ u ∈ unitary N, u ∈ alg Rᶜ ∧ ∀ x ∈ alg S, move g x = u * x * star u := by
  classical
  let T := {s | g s ≠ s ∧ ∃ t ∈ S, g.SameCycle t s}
  have i s : g s ∈ T ↔ s ∈ T := by simp [T]
  obtain ⟨u, n, m, e⟩ := Hermitian.symmetric (N := N) (S := T) (Perm.ofSubtype (g.subtypePerm i))
    ((c.biUnion fun t _ => countable_range fun n : ℤ => (g ^ n) t).mono fun s ⟨_, _, m, k⟩ => mem_biUnion m k) fun s => Perm.ofSubtype_subtypePerm_of_not_mem i
  refine ⟨u, n, alg_mono (S := T) (T := Rᶜ) (fun s k r => k.1 (f s r)) m, fun x m => (move_congr m fun s k => ?_).trans (e x)⟩
  by_cases t : s ∈ T
  · rw [Perm.ofSubtype_subtypePerm_of_mem i t]
  · rw [Perm.ofSubtype_subtypePerm_of_not_mem i t]; exact not_not.1 fun a => t ⟨a, s, k, .rfl⟩

theorem move_expect (g : Perm Site) (x : N) : move g (expect (alg S) x) = expect (alg (g '' S)) (move g x) :=
  .symm <| expect_eq (by simp) fun z m => by
    obtain ⟨z, rfl⟩ := EquivLike.surjective (move (N := N) g) z
    simp only [← map_mul, τ_move, τ_mul_expect (move_mem_iff.1 m)]

theorem expect_eq_inter (m : x ∈ alg T) : expect (alg S) x = expect (alg (S ∩ T)) x := by
  obtain ⟨R, l, c, m⟩ := exists_countable_alg m
  have : expect (alg (R \ S)ᶜ) x ∈ alg R := (mem_alg_iff c).2 fun g f => by
    simp only [move_expect, move_fixed m f, g.image_compl, Site.image_of_fix (S := R \ S) fun s k => f s k.1]
  replace : _ ∈ alg (S ∩ T) := alg_mono (by grind) (mem_alg_inter this (expect_mem ..))
  rw [← expect_expect (alg_mono (T := (R \ S)ᶜ) (by grind)), ← expect_expect (alg_mono (S := S ∩ T) (T := (R \ S)ᶜ) (by grind)),
    expect_of_mem this, expect_of_mem (alg_mono inter_subset_left this)]

theorem expect_mem_alg (m : x ∈ alg T) : expect (alg S) x ∈ alg T := expect_eq_inter (S := S) m ▸ alg_mono inter_subset_right (expect_mem ..)
theorem expect_congr (m : x ∈ alg T) (e : S ∩ T = R ∩ T) : expect (alg S) x = expect (alg R) x := by rw [expect_eq_inter m, e, ← expect_eq_inter m]

theorem expect_expect_alg (x : N) : expect (alg S) (expect (alg T) x) = expect (alg (S ∩ T)) x := by
  rw [expect_eq_inter (expect_mem ..), expect_expect (alg_mono inter_subset_right)]

theorem expect_of_disjoint (m : x ∈ alg T) (d : Disjoint S T) : expect (alg S) x = τ x • 1 :=
  expect_eq (SMulMemClass.smul_mem _ (one_mem _)) fun z k => by simp [τ_mul_of_disjoint k m d, mul_comm]

theorem expect_mul (m : x ∈ alg T) (m' : y ∈ alg R) (d : Disjoint T R) : expect (alg S) (x * y) = expect (alg S) x * expect (alg S) y := by
  rw [← expect_expect (alg_mono (subset_union_left (t := R))), expect_mul_right (alg_mono subset_union_right m'),
    expect_congr (R := S) m (by grind), expect_mul_left (expect_mem ..)]

variable [Constants N] {A B : Sp N}

theorem on_iff_pr_mem_alg : On S A ↔ pr A ∈ alg S := exists_congr fun _ => by simp only [← projection_perm, projection_injective.eq_iff]
theorem proj_mem₂ (o : On S A) : pr A ∈ alg S := on_iff_pr_mem_alg.1 o
theorem on_im (m : x ∈ alg S) : On S (im x) := on_iff_pr_mem_alg.2 (projection_im_eq_supp x ▸ supp_mem m)
theorem on_smul (m : x ∈ alg S) (o : On S A) : On S (x • A) := on_im (mul_mem m (proj_mem₂ o))
theorem on_perp (o : On S A) : On S (perp A) := on_im (sub_mem (one_mem _) (proj_mem₂ o))
theorem on_null (m : x ∈ alg S) : On S (null x) := on_perp (on_im (star_mem m))
theorem on_pre (m : x ∈ alg S) (o : On S A) : On S (pre x A) := on_null (mul_mem (sub_mem (one_mem _) (proj_mem₂ o)) m)
theorem projection_inf_of_disjoint (o : On S A) (o' : On T B) (d : Disjoint S T) : pr (A ⊓ B) = pr A * pr B := pr_inf_of_commute (commute_of_disjoint (proj_mem₂ o) (proj_mem₂ o') d)

theorem im_mul_of_disjoint (m : x ∈ alg S) (m' : y ∈ alg T) (d : Disjoint S T) : im (x * y) = im x ⊓ im y := by
  rw [← smul_im, smul_def, commute_of_disjoint m (proj_mem₂ (on_im m')) d, ← smul_im, smul_def, ← projection_inf_of_disjoint (on_im m') (on_im m) d.symm, image_projection, inf_comm]

theorem rank_mul_of_disjoint (m : x ∈ alg S) (m' : y ∈ alg T) (d : Disjoint S T) : rank (x * y) = rank x * rank y := by
  have := τ_mul_of_disjoint (proj_mem₂ (on_im m)) (proj_mem₂ (on_im m')) d
  rw [← projection_inf_of_disjoint (on_im m) (on_im m') d, ← im_mul_of_disjoint m m' d] at this
  simpa [← Complex.ofReal_mul] using this

theorem mul_smul_inf (m : x ∈ alg S) (m' : y ∈ alg T) (o : On S A) (o' : On T B) (d : Disjoint S T) : (x * y) • (A ⊓ B) = x • A ⊓ y • B := by
  simp only [smul_def, projection_inf_of_disjoint o o' d, ← im_mul_of_disjoint (mul_mem m (proj_mem₂ o)) (mul_mem m' (proj_mem₂ o')) d,
    (commute_of_disjoint (proj_mem₂ o) m' d).mul_mul_mul_comm]

theorem smul_inf_of_disjoint (m : x ∈ alg S) (o : On S A) (o' : On T B) (d : Disjoint S T) : x • (A ⊓ B) = x • A ⊓ B := by
  simpa using mul_smul_inf m (one_mem _) o o' d

end GaussianFoundations.Existence
