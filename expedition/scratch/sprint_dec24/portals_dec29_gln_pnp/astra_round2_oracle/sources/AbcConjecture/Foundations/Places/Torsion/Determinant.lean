module

public import AbcConjecture.Foundations.Places.Degree
public import AbcConjecture.Foundations.Places.Torsion.Shifts
import AbcConjecture.Foundations.Preliminaries.Matrix.IntegerMatrixInduction

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.PlaceTorsion
open PP PP.Sub
variable (A : Arith) {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem inf_ker_smul [DecidableEq ι] {q : ℤ} (hq : q ≠ 0) {X : (A.pl ℓ).T.toPP.Sub ι} (hX : X ∈ (A.pl ℓ).T.C ι) :
    X ⊓ comap (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  have hK := (A.pl ℓ).T.inf_comap (q • (1 : Matrix ι ι ℤ)) X hX ⊥ ((A.pl ℓ).T.bot_mem' ι)
  refine le_bot_iff.1 ((pow_le_pow_iff_of_closed (padicValInt ℓ q) hK ((A.pl ℓ).T.bot_mem' ι)).1 ?_)
  rw [← A.ell ℓ _ hK q hq, piPow_bot]
  exact map_le_iff_le_comap.2 inf_le_right
theorem inf_ker_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X : (A.pl ℓ).T.toPP.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) : X ⊓ comap t ⊥ = ⊥ := by
  classical
  obtain ⟨s, q, hq, e⟩ := exists_mul_eq_smul_one ht
  refine le_bot_iff.1 ((inf_le_inf_left X ?_).trans (inf_ker_smul A ℓ hq hX).le)
  rw [← e, ← comap_comap]
  exact comap_mono t bot_le
theorem rel_map_of_injective {t : Matrix κ ι ℤ} (ht : Function.Injective t.mulVec) {X Y : (A.pl ℓ).T.toPP.Sub ι}
    (hX : X ∈ (A.pl ℓ).T.C ι) (hY : Y ∈ (A.pl ℓ).T.C ι) :
    (A.pl ℓ).T.rel (X.map t) (Y.map t) = (A.pl ℓ).T.rel X Y :=
  (A.pl ℓ).T.rel_map_of_inf_ker t (inf_ker_of_injective A ℓ ht (((A.pl ℓ).T.C ι).sup_mem hX hY))

variable [DecidableEq ι]
theorem injective_of_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) : Function.Injective p.mulVec := fun v w h =>
  sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hp (by rw [Matrix.mulVec_sub, h, sub_self]))
theorem rel_o_map {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {Y : (A.pl ℓ).T.toPP.Sub ι} (hY : Y ∈ (A.pl ℓ).T.C ι)
    (h : Y ≤ (A.pl ℓ).T.o.pow ι) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (Y.map p) =
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) + (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) Y := by
  rw [(A.pl ℓ).T.rel_add (map_mono p h) (map_pow_le p _),
    rel_map_of_injective A ℓ (injective_of_det hp) (o_mem_C _) hY]
theorem rel_o_smul {q : ℤ} (hq : q ≠ 0) : (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow Unit)
    (((A.pl ℓ).T.o.pow Unit).map (q • (1 : Matrix Unit Unit ℤ))) = (padicValInt ℓ q : ℕ) := by
  rw [A.ell ℓ _ (o_mem_C _) q hq, rel_o_pow_window _ (Nat.cast_nonneg _)]
  simp
theorem map_diagonal_update {R : Type} [CommRing R] {M : PP.{0} R} (U : M.Sub Unit) (i : ι) (q : R) :
    (pow ι U).map (Matrix.diagonal (Function.update 1 i q)) =
      pow ι U ⊓ ((pow Unit U).map (q • (1 : Matrix Unit Unit R))).comap (selectionMatrix₂ R fun _ => i) := by
  have hact : ∀ x : ι → M.W,
      act M.W (Matrix.diagonal (Function.update 1 i q)) x = Function.update x i (q • x i) := fun x => by
    funext k
    by_cases hk : k = i <;> simp [act_apply, Matrix.diagonal_apply, hk]
  refine le_antisymm (le_inf (map_pow_le _ _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun _ => x i, mem_pow.2 fun _ => mem_pow.1 hx i, ?_⟩
    funext u
    simp [act_smul, act_one, act_selectionMatrix, hact]
  · rintro y ⟨hy, z, hz, e⟩
    refine ⟨Function.update y i (z ()), mem_pow.2 fun k => ?_, ?_⟩
    · by_cases hk : k = i
      · simpa [hk] using mem_pow.1 hz ()
      · simpa [hk] using mem_pow.1 hy k
    · have := congrFun e ()
      simp only [act_smul, act_one, act_selectionMatrix, Pi.smul_apply] at this
      simp [hact, this]
theorem rel_o_det {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) :
    (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) = (padicValInt ℓ p.det : ℕ) := by
  have := Fact.mk ℓ.2
  have hmul : ∀ a b : Matrix ι ι ℤ, a.det ≠ 0 →
      (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map (a * b)) =
        (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map a) +
          (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map b) := fun a b ha => by
    rw [← map_map, rel_o_map A ℓ ha ((A.pl ℓ).T.map_mem'' b _ (o_mem_C _)) (map_pow_le b _)]
  refine int_matrix_induction (fun p => (A.pl ℓ).T.rel ((A.pl ℓ).T.o.pow ι) (((A.pl ℓ).T.o.pow ι).map p) =
    (padicValInt ℓ p.det : ℕ)) ?_ (fun i q hq => ?_) (fun i j c hij => ?_) (fun a b ha hb h h' => ?_)
    (fun c a hc ha h h' => ?_) hp
  · simp [Sub.map_one, PreLen.rel_self]
  · have hsplit : selectionMatrix₂ ℤ (fun _ : Unit => i) * (selectionMatrix₂ ℤ fun _ : Unit => i).transpose = 1 :=
      selectionMatrix_mul_transpose (Function.injective_of_subsingleton _)
    rw [map_diagonal_update, PreLen.rel_inf, ← PreLen.rel_map_left, map_pow hsplit, rel_o_smul A ℓ hq]
    simp [Finset.prod_update_of_mem]
  · have hinv : Matrix.transvection i j c * Matrix.transvection i j (-c) = 1 := by
      rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
    simp [map_pow hinv, PreLen.rel_self, Matrix.det_transvection_of_ne i j hij]
  · rw [hmul a b ha, h, h', Matrix.det_mul, padicValInt.mul ha hb, Nat.cast_add]
  · have hc' : (c • (1 : Matrix ι ι ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact pow_ne_zero _ hc
    rw [← one_mul a, ← smul_mul_assoc, hmul _ a hc', h, Matrix.det_mul, padicValInt.mul hc' ha, Nat.cast_add] at h'
    exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).1 h'

end AbcFoundations.PlaceTorsion
