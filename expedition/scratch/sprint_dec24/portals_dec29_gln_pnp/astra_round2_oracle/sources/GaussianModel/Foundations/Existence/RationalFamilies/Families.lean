import GaussianModel.Foundations.Existence.RationalFamilies.FolnerCount

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology Matrix Lin.Sub
variable {N N' X ι κ μ : Type} {𝓕 : Set (X → ℂ)} [Hermitian N] [Constants N] [Hermitian N'] [Constants N'] [Fintype ι] [Fintype κ] [Fintype μ]

theorem Rational.exc_pull_eq_exc_push (f : Matrix ι κ N) (T B) : exc T (pull f B) = exc (push f T) B := by
  classical
  have : kernel (proj B - 1) = B := eq_of_forall_le_iff fun A => by rw [le_kernel, sub_mul, one_mul, sub_eq_zero, le_iff_proj]
  conv_rhs => rw [← this, ← rk_push, push_push, Matrix.sub_mul, Matrix.one_mul, rk_push, ← pull]

theorem Rational.rk_pull (f : Matrix ι κ N) (B) : rk (pull f B) = Fintype.card κ - exc (image f) B := by
  rw [← push_top, ← exc_pull_eq_exc_push]; simp [excess_of_ge₂]

theorem Rational.pull_image (f : Matrix ι κ N) (g : Matrix ι μ N) : pull f (image g) = (kernel (fromCols f g)).map .fst := by
  have H {T} (l : T ≤ kernel (fromCols f g)) : f * ((Mat.fst : Mat (κ ⊕ μ) κ).over N * proj T) = -(g * ((Mat.snd : Mat (κ ⊕ μ) μ).over N * proj T)) := by
    rw [le_kernel, ← fromRows_toRows (proj T), fromCols_mul_fromRows] at l
    rw [Mat.pull_over_mul, Mat.pull_over_mul]; exact eq_neg_of_add_eq_zero_left l
  refine (eq_of_le_of_rk_le ?_ ?_).symm
  · rw [← gc_pull f, map_eq_push, push.eq_1 (Mat.over _ N), push_image, H le_rfl, image_neg]; exact image_mul_le ..
  have l : kernel (fromCols f g) ⊓ ker .fst ≤ prod ⊥ (kernel g) := le_inf inf_le_right <| by
    rw [← Lin.Sub.map_le_iff, map_eq_push, push, image_le_kernel, ← neg_eq_zero, ← H inf_le_left,
      le_kernel.1 (inf_le_right.trans (by rw [Lin.Sub.ker, comap_eq_pull, pull_bot])), Matrix.mul_zero]
  have a := rk_mono l
  have b := rk_exact .fst (kernel (fromCols f g))
  rw [rk_kernel, ← rk_image, image_fromCols] at b
  simp only [rk_prod, rk_bot, rk_kernel, rk_pull, exc, rk_image, Fintype.card_sum, Nat.cast_add] at a b ⊢; linarith

variable {A B : X → (k N).Sub ι}

theorem isRational_iff : IsRational 𝓕 A ↔
    ∀ ε > 0, ∃ (κ : Type) (_ : Fintype κ) (f : X → Matrix ι κ N), HasCoeffs 𝓕 f ∧ ∀ᵍ x, dist (A x) (image (f x)) ≤ ε := by
  refine forall₂_congr fun ε _ => ⟨fun ⟨m, n, φ, a, h, d⟩ => ⟨_, inferInstance, _, .sum fun j _ => .single (h j) (a j), d⟩, fun ⟨κ, _, f, h, d⟩ => ?_⟩
  obtain ⟨n, φ, a, h, e⟩ := (h.map (reindexLinearEquiv ℂ N (.refl ι) (Fintype.equivFin κ))).exists_sum
  exact ⟨_, n, φ, a, h, by simpa [← e, image_submatrix _ (Equiv.surjective _)] using d⟩

theorem HasCoeffs.isRational {f : X → Matrix ι κ N} (h : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => image (f x) :=
  isRational_iff.2 fun _ p => ⟨_, inferInstance, f, h, by simp [p.le]⟩

namespace IsRational

theorem congr (h : IsRational 𝓕 A) (e : ∀ᵍ x, A x = B x) : IsRational 𝓕 B := fun ε p =>
  let ⟨m, n, φ, a, h, d⟩ := h ε p; ⟨m, n, φ, a, h, by filter_upwards [e, d] with x e d using e ▸ d⟩

theorem of_approx (h : ∀ ε > 0, ∃ B, IsRational 𝓕 B ∧ ∀ᵍ x, dist (A x) (B x) ≤ ε) : IsRational 𝓕 A := fun ε p => by
  obtain ⟨B, h, e⟩ := h _ (half_pos p)
  obtain ⟨m, n, φ, a, h, d⟩ := h _ (half_pos p)
  exact ⟨m, n, φ, a, h, by filter_upwards [e, d] with x e d; grw [dist_triangle _ (B x), e, d, add_halves]⟩

theorem lipschitz (h : IsRational 𝓕 A) (Φ : X → (k N).Sub ι → (k N').Sub κ) (l : ∀ x A B, dist (Φ x A) (Φ x B) ≤ dist A B)
    (H : ∀ (μ : Type) [Fintype μ] (f : X → Matrix ι μ N), HasCoeffs 𝓕 f → IsRational 𝓕 fun x => Φ x (image (f x))) :
    IsRational 𝓕 fun x => Φ x (A x) :=
  of_approx fun ε p => let ⟨μ, _, f, h, d⟩ := isRational_iff.1 h ε p; ⟨_, H μ f h, d.mono fun _ d => (l ..).trans d⟩

protected theorem perm (h : IsRational 𝓕 A) (g) : IsRational 𝓕 fun x => perm g (A x) :=
  h.lipschitz (fun _ A => perm g A) (by simp) fun μ _ f h => by
    simp only [perm_image]; exact (hasCoeffs_matrix.2 fun i j => (hasCoeffs_matrix.1 h i j).map (move (N := N) g)).isRational

theorem sup (h : IsRational 𝓕 A) (k : IsRational 𝓕 B) : IsRational 𝓕 fun x => A x ⊔ B x := isRational_iff.2 fun ε p => by
  obtain ⟨κ, _, f, h, d⟩ := isRational_iff.1 h _ (half_pos p)
  obtain ⟨μ, _, g, k, e⟩ := isRational_iff.1 k _ (half_pos p)
  refine ⟨_, inferInstance, fun x => fromCols (f x) (g x), ?_, ?_⟩
  · rw [hasCoeffs_matrix] at *; simp [h, k]
  · filter_upwards [d, e] with x d e; grw [image_fromCols, dist_sup_sup, d, e, add_halves]

variable [Functions 𝓕]

theorem const (A : (k N).Sub ι) : IsRational 𝓕 fun _ => A := by simpa using (HasCoeffs.const (𝓕 := 𝓕) (proj A)).isRational

protected theorem push (h : IsRational 𝓕 A) {f : X → Matrix κ ι N} (c : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => push (f x) (A x) :=
  h.lipschitz _ (fun _ => dist_push_le _) fun _ _ _ h => by simpa only [push_image] using (c.matrix_mul h).isRational

theorem exists_rk (h : IsRational 𝓕 A) : ∃ r, ∀ᵍ x, rk (A x) = r := by
  have := HasCountableSeparatingOn.range_Ioi (X := ℝ) (s := .univ)
  refine @exists_eventuallyEq_const_of_forall_separating _ _ _ _ (fun x => rk (A x)) _ (· ∈ Set.range Set.Ioi) this ?_
  rintro _ ⟨r, rfl⟩
  simp only [Set.mem_Ioi, not_lt, or_iff_not_imp_left, not_eventually]
  refine fun fr => generic_le fun ε p => ?_
  obtain ⟨κ, _, f, h, d⟩ := isRational_iff.1 h _ (half_pos p)
  replace d := d.mono fun x d => abs_le.1 ((abs_rk_sub_le ..).trans d)
  simp only [rk_image] at d
  filter_upwards [d, h.mrank_le (r := r + ε / 2) ((Frequently.and_eventually fr d).mono fun x h => by grind)] with x a b
  linarith

protected theorem kernel {f : X → Matrix κ ι N} (h : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => kernel (f x) := of_approx fun ε p => by
  have := Functions.uncountable 𝓕
  obtain ⟨r, e⟩ := h.isRational.exists_rk
  simp only [rk_image] at e
  obtain ⟨μ, _, g, k, l⟩ := h.exists_kernel (e.mono fun _ e => e.le).frequently p
  refine ⟨_, k.isRational, ?_⟩
  filter_upwards [e, l] with x e l
  rw [dist_comm, dist_of_le (image_le_kernel.2 l.1), rk_kernel, rk_image]; linarith

protected theorem pull (h : IsRational 𝓕 A) {f : X → Matrix ι κ N} (c : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => pull (f x) (A x) := by
  have e (f : Matrix ι κ N) A B : exc (pull f A) (pull f B) ≤ exc A B := by
    have := excess_triangle₄ (image f) A (A ⊓ B)
    rw [excess_of_ge₂ (inf_le_left : A ⊓ B ≤ A)] at this
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂ A, ← (gc_pull f).u_inf, Rational.rk_pull, Rational.rk_pull]; linarith
  refine h.lipschitz (fun x => pull (f x)) (fun _ _ _ => add_le_add (e ..) (e ..)) fun μ _ g h => ?_
  simp only [Rational.pull_image]
  exact .map (.kernel (by rw [hasCoeffs_matrix] at *; simp [c, h])) _

theorem comap (h : IsRational 𝓕 A) (f : Mat κ ι) : IsRational 𝓕 fun x => (A x).comap f := by
  simpa only [comap_eq_pull] using h.pull (.const (f.over N))

theorem inf (h : IsRational 𝓕 A) (k : IsRational 𝓕 B) : IsRational 𝓕 fun x => A x ⊓ B x :=
  (((h.map .inl).sup (k.map .inr)).comap (.pair 1 1)).congr <| .of_forall fun x => by
    ext y; simp [Lin.Sub.mem_sup, ← Sum.elim_add_add, Sum.elim_eq_iff]

theorem span {f : X → N} (h : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => im (f x) := by
  simpa [image_unit] using (hasCoeffs_matrix (f := fun x => of fun _ _ : Unit => f x).2 fun _ _ => h).isRational

theorem smul {A : X → Sp N} (h : IsRational 𝓕 A) {f : X → N} (c : HasCoeffs 𝓕 f) : IsRational 𝓕 fun x => f x • A x := by
  simpa [push, image_unit, mul_apply, smul_def, pr] using h.push (hasCoeffs_matrix (f := fun x => of fun _ _ : Unit => f x).2 fun _ _ => c)

end IsRational

namespace FunctionField
variable (K : FunctionField N 𝓕) [Functions 𝓕]

theorem exists_image {f : X → Matrix ι κ N} (h : HasCoeffs 𝓕 f) : ∃ A, K.HasVal A fun x => image (f x) := K.exists_val h.isRational
theorem val_span' {f : X → N} (h : HasCoeffs 𝓕 f) : K.HasVal (K.span f) fun x => im (f x) := K.val_ofVal (K.exists_val (.span h))
theorem val_act' {f : X → N} (h : HasCoeffs 𝓕 f) (A) : K.HasVal (K.act f A) fun x => f x • K.val A x :=
  K.val_ofVal (K.exists_val ((K.rational A).smul h))

theorem val_graph {φ} (h : φ ∈ 𝓕) : K.HasVal (K.graph φ) fun x => image (fromRows (1 : Matrix Unit Unit N) (φ x • 1)) :=
  K.val_ofVal (K.exists_image (by simp [hasCoeffs_matrix, HasCoeffs.const, HasCoeffs.single h]))

end FunctionField
end GaussianFoundations.Existence
