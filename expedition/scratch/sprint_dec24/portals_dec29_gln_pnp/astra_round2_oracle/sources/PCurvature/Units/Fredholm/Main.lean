import PCurvature.Units.Fredholm.RieszResolventResidue
import PCurvature.Units.Automata.CharacterSums
import PCurvature.Units.Automata.Words

noncomputable section
namespace PCurvatureTheory.Diag
open Finset Filter Kernel
variable {p : ℕ} [hp : Fact p.Prime] {σ τ : Type}

namespace Fredholm

def zip : List (σ → Fin p) → (τ → ℕ) → List (σ ⊕ τ → Fin p)
  | [], _ => []
  | d :: w, b => Sum.elim d (fun t => Fin.ofNat p (b t)) :: zip w fun t => b t / p

theorem length_zip (w : List (σ → Fin p)) (b : τ → ℕ) : (zip w b).length = w.length := by
  induction w generalizing b <;> simp [zip, *]

theorem sum_char {q : ℕ} (hq : 1 < q) {x y : ℂ_[p]} (h : x ^ q = x ∧ y ^ q = y) :
    ∃ m ≤ q, ∑ a ∈ range q, x ^ a * y ^ (q - 1 - a) = m := by
  rcases ne_or_eq x y with e | rfl
  · exact ⟨1, hq.le, mul_right_cancel₀ (sub_ne_zero.2 e) (by simp [geom_sum₂_mul, h])⟩
  rw [geom_sum₂_self]
  rcases eq_or_ne x 0 with rfl | e
  · exact ⟨0, by omega, by simp [Nat.sub_ne_zero_of_lt hq]⟩
  · exact ⟨q, le_rfl, by simp [pow_sub₀ x e hq.le, h, e]⟩

variable [Fintype τ] [DecidableEq τ]

variable (τ) in
def box (q : ℕ) : Finset (τ → ℕ) := Fintype.piFinset fun _ => range q

@[simp] theorem mem_box {q : ℕ} {b : τ → ℕ} : b ∈ box τ q ↔ ∀ t, b t < q := by simp [box]

theorem val_zip (w : List (σ → Fin p)) {b : τ → ℕ} (h : b ∈ box τ (p ^ w.length)) : val (zip w b) = Sum.elim (val w) b := by
  rw [mem_box] at h
  induction w generalizing b with
  | nil => ext (s | t) <;> simp_all [zip]
  | cons d w ih =>
    rw [zip, val_cons, val_cons, ih fun t => Nat.div_lt_of_lt_mul ((h t).trans_eq (pow_succ' _ _))]
    ext (s | t) <;> simp [Nat.mod_add_div]

theorem sum_box (n : ℕ) (F : (τ → Fin p) → (τ → ℕ) → ℂ_[p]) :
    ∑ b ∈ box τ (p ^ (n + 1)), F (fun t => Fin.ofNat p (b t)) (fun t => b t / p) = ∑ z ∈ univ ×ˢ box τ (p ^ n), F z.1 z.2 := by
  refine sum_nbij' (fun b => (fun t => Fin.ofNat p (b t), fun t => b t / p)) (fun z t => z.1 t + p * z.2 t)
    (fun b h => ?_) (fun z h => mem_box.2 fun t => ?_) (by simp [Nat.mod_add_div]) (fun z _ => ?_) fun _ _ => rfl
  · simpa [Nat.div_lt_iff_lt_mul hp.out.pos, pow_succ] using h
  · rw [pow_succ]; nlinarith [mem_box.1 (mem_product.1 h).2 t, (z.1 t).2]
  · ext t
    · simp [Nat.mod_eq_of_lt]
    · simp [Nat.add_mul_div_left _ _ hp.out.pos]

abbrev total (M : Machine p (σ ⊕ τ)) : Machine p σ where
  I := M.I
  ψ d i j := ∑ e, M.ψ (Sum.elim d e) i j
  bound := M.bound
  tendsto_bound := M.tendsto_bound
  norm_le _ i j := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty univ_nonempty fun _ _ => M.norm_le _ i j

theorem run_total (M : Machine p (σ ⊕ τ)) {ℓ : M.I → ℂ_[p]} (h : Bdd ℓ) (w i) :
    (total M).run ℓ w i = ∑ b ∈ box τ (p ^ w.length), M.run ℓ (zip w b) i := by
  induction w generalizing i with
  | nil => simp [zip, box, Machine.run_nil (total M)]
  | cons d w ih =>
    simp only [(total M).run_cons _ _ h, M.run_cons _ _ h, ih, zip, sum_mul_sum, ← sum_product']
    rw [Summable.tsum_finsetSum fun z _ => Kernel.summable_mul ((M.rows _).null _) (M.bdd_run _ h)]
    exact (sum_box _ fun e b => ∑' j, M.ψ (Sum.elim d e) i j * M.run ℓ (zip w b) j).symm

variable [Fintype σ]

theorem isSum_zip {n B : ℕ} (hn : 0 < n) {F : List (σ ⊕ τ → Fin p) → ℂ_[p]} (h : IsSum n B F) :
    IsSum n (B * (p ^ n) ^ Fintype.card τ) fun w => ∑ b ∈ box τ (p ^ n), F (zip w b) := by
  obtain ⟨J, _, ζ, x, y, hB, hζ, hx, hF⟩ := h
  choose m le hm using fun i t => sum_char (Nat.one_lt_pow hn.ne' hp.out.one_lt) (hx i (.inr t))
  refine (IsSum.sum univ fun i _ => ((IsSum.single (hζ i) _ _ fun s => hx i (.inl s)).mul (.natCast (∏ t, m i t))).congr
    ((one_mul _).trans_le (prod_le_pow_card _ _ _ fun t _ => le i t)) fun _ _ => rfl).congr (Nat.mul_le_mul_right _ hB) fun w hw => ?_
  subst hw
  simp only [Nat.cast_prod, ← hm, prod_univ_sum, mul_sum, hF _ (length_zip w _)]
  refine sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun b hb => ?_)
  simp [val_zip w hb, mul_assoc]

theorem integral_total {M : Machine p (σ ⊕ τ)} (h : M.Integral) : (total M).Integral := by
  classical
  obtain ⟨C, C', h⟩ := h
  refine ⟨C, C' + Fintype.card τ, fun n hn => (isSum_zip hn (h n hn)).congr (pow_add _ _ _).ge fun w hw => ?_⟩
  subst hw
  rw [← mul_sum, ← Summable.tsum_finsetSum fun b _ => summable (M.null_diag (List.ne_nil_of_length_pos (by rwa [length_zip])))]
  congr 2 with i
  simpa [Machine.run] using run_total M (rows_one.col i) w i

end Fredholm

open Fredholm in
theorem Automatic.finsum [Fintype σ] [Fintype τ] {f : (σ ⊕ τ → ℕ) → ℂ_[p]} (hf : Automatic f)
    (h : ∀ N, (Function.support fun M => f (Sum.elim N M)).Finite) : Automatic fun N => ∑ᶠ M, f (Sum.elim N M) := by
  classical
  obtain ⟨M, v, ℓ, hM, hv, hℓ, hf⟩ := hf
  obtain ⟨ℓ', H⟩ := exists_limit M.tendsto_bound ((total M).norm_le 0) (Col.mk ℓ hℓ.choose_spec)
  refine ⟨total M, v, ℓ', integral_total hM, hv, ⟨_, Col.le ℓ'⟩, fun w => ?_⟩
  have R := (total M).rows_word w
  rw [← R.assoc hv ⟨_, Col.le ℓ'⟩]
  refine (H _ _ (R.null_mul hv) ?_).symm
  have zeros (e) : (act ((total M).ψ 0))^[e] (Col.mk ℓ hℓ.choose_spec) = (total M).run ℓ (.replicate e 0) := by
    induction e with
    | zero => exact (total M).run_nil.symm
    | succ e ih => ext i; rw [Function.iterate_succ_apply', ih, List.replicate_succ, (total M).run_cons _ _ hℓ]; rfl
  filter_upwards [(h (val w)).eventually_all.2 fun b _ => eventually_all.2 fun t => eventually_ge_atTop (b t)] with e he
  rw [zeros, R.assoc hv ((total M).bdd_run _ hℓ)]
  change ∑' i, v i * (total M).run _ w i = _
  simp only [← (total M).run_append _ _ hℓ, run_total M hℓ, mul_sum]
  rw [Summable.tsum_finsetSum fun b _ => Kernel.summable_mul hv (M.bdd_run _ hℓ)]
  refine (sum_congr rfl fun b hb => (hf _).symm.trans ?_).trans (finsum_eq_sum_of_support_subset _ fun b hb => mem_box.2 fun t => ?_).symm
  · rw [val_zip _ hb]; congr 2 with s; simp [val_append]
  · exact ((he b hb t).trans (by simp)).trans_lt (Nat.lt_pow_self hp.out.one_lt)

end PCurvatureTheory.Diag
