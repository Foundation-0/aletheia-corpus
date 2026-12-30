module

public import AbcConjecture.Foundations.Tiling.WeightedValues.Defs
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

set_option linter.unusedSectionVars false

section zfun
variable (F : PFun P) (y : V → P)

theorem val_product_unitOn {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V)
    (h0 : T ≠ 0) : F.val (at' (kr T (unitOn (A := M) S)) y) =
      F.val (at' T y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  rw [F.mul _ _ y h0 (unitOn_ne_zero S), F.unitOn_eq]

def toIntegralFunctional : IntegralFunctional V where
  val T := F.val (at' T y)
  G := F.g y
  g S := F.g fun v : S => y v
  g_nonneg _ := F.g_nonneg _
  g_le _ := F.g_mono (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩)
  mono h h0 := F.mono _ _ y h.res h0
  kroneckerLe hS hT := (F.mul _ _ y hS hT).le
  pow n _ := F.pow _ y n
  sum_le T _ h h0 := F.sum_le T y h h0
  degen h _ := F.degen h y
  unit := val_product_unitOn F y

@[simp] theorem zfun_val_eq_val_at (T : (∀ v, X v) → ℚ) : (toIntegralFunctional F y).val T = F.val (at' T y) := rfl
@[simp] theorem zfun_G_eq_g : (toIntegralFunctional F y).G = F.g y := rfl
@[simp] theorem zfun_g_eq_g_restrict (S : Finset V) : (toIntegralFunctional F y).g S = F.g fun v : S => y v := rfl
end zfun

namespace IntegralFunctional
variable (φ : IntegralFunctional V) {Λ : V → Type} [∀ v, Fintype (Λ v)]

theorem val_part_add_typeWt_le_weightedValue (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (h : part c T n τ ≠ 0) :
    φ.val (part c T n τ) + typeWt β τ ≤ n * φ.letterWeightedValue T fun v a => β v (c v a) :=
  φ.val_add_le_weightedValue_of_degeneration ((IsWeightMonotoneDegeneration.refl _ _).part c β) h

theorem letterWeightedValue_zero {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) : φ.letterWeightedValue T 0 = φ.val T := by
  refine le_antisymm (φ.letterWeightedValue_le_of_forall_parts h0 fun n τ h => by simpa [typeWt] using φ.val_part_le h) ?_
  simpa using φ.val_add_le_weightedValue_of_projection (T := T) (wt := 0) (w := 0) (n := 1) (fun _ a _ => a) (fun _ _ => True)
    (fun _ _ => by simp [pw]) (by simp) (by simp) h0

theorem weightedValue_le_add_of_support {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) {wt wt' : ∀ v, X v → ℝ} {c : ℝ}
    (h : ∀ x, T x ≠ 0 → ∑ v, wt v (x v) ≤ ∑ v, wt' v (x v) + c) : φ.letterWeightedValue T wt ≤ φ.letterWeightedValue T wt' + c := by
  refine φ.letterWeightedValue_le_of_forall_parts h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hw : typeWt wt τ ≤ typeWt wt' τ + n * c := by
    rw [typeWt_eq wt (type_of_part_ne_zero hz), typeWt_eq wt' (type_of_part_ne_zero hz), sum_comm,
      sum_comm (s := univ) (t := univ) (f := fun v i => wt' v (z v i))]
    refine (sum_le_sum fun i _ => h _ (prod_ne_zero_iff.1 (power_ne_zero_of_part_ne_zero hz) i (mem_univ i))).trans_eq ?_
    simp [sum_add_distrib]
  linarith [φ.val_part_add_typeWt_le_weightedValue (fun _ a => a) wt' T n τ hp]

private theorem weightedValue_le_of_weighted_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (h : IsWeightMonotoneDegeneration S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v)) (h0 : S ≠ 0) : φ.letterWeightedValue S ws ≤ φ.letterWeightedValue T wt := by
  refine φ.letterWeightedValue_le_of_forall_parts h0 fun n τ hp => φ.val_add_le_weightedValue_of_degeneration (IsWeightMonotoneDegeneration.part (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.pw n

theorem weightedValue_mono_integer_table {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (A : ∀ v, X v → Y v → ℤ)
    (h : ∀ x, S x = tensorImage (fun v a b => (A v a b : ℚ)) T x) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.letterWeightedValue S ws ≤ φ.letterWeightedValue T wt :=
  φ.weightedValue_le_of_weighted_degeneration (.of_tables A h hw) h0

theorem weightedValue_le_of_laurent_degeneration {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}
    (h : IsLowest A e S T) (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    φ.letterWeightedValue S ws ≤ φ.letterWeightedValue T wt :=
  φ.weightedValue_le_of_weighted_degeneration ⟨A, e, h, hw⟩ h0

theorem weightedValue_comap_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (h : ∀ x, S x = T fun v => f v (x v))
    (h0 : S ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.letterWeightedValue S ws ≤ φ.letterWeightedValue T wt :=
  φ.weightedValue_le_of_weighted_degeneration ((IsWeightMonotoneDegeneration.refl _ _).comap f (fun _ _ => True) (fun x _ => h x) (by simp)
    fun _ _ => sum_le_sum fun _ _ => hw _ _) h0

theorem weightedValue_product_le_add {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (ws : ∀ v, X v → ℝ)
    (wt : ∀ v, Y v → ℝ) : φ.letterWeightedValue (kr S T) (fun v a => ws v a.1 + wt v a.2) ≤ φ.letterWeightedValue S ws + φ.letterWeightedValue T wt := by
  refine φ.letterWeightedValue_le_of_forall_parts (kronecker_ne_zero₂ hS hT) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := type_of_part_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => cnt Prod.fst (z v)
  set τ' : ∀ v, Y v → ℕ := fun v => cnt Prod.snd (z v)
  have hsplit (x : ∀ v, Fin n → X v × Y v) (hx : ∀ v, cnt (fun a => a) (x v) = σ v) :
      part (fun _ a => a) (kr S T) n σ x =
        part (fun _ a => a) S n τ (fun v i => (x v i).1) * part (fun _ a => a) T n τ' fun v i => (x v i).2 := by
    rw [part_of_type _ _ hx, part_of_type, part_of_type]
    · exact prod_mul_distrib
    · exact fun v => cnt_eq_of_cnt_id Prod.snd ((hx v).trans (hσ v).symm)
    · exact fun v => cnt_eq_of_cnt_id Prod.fst ((hx v).trans (hσ v).symm)
  have hne := mul_ne_zero_iff.1 (hsplit z hσ ▸ hz)
  have h1 : part (fun _ a => a) S n τ ≠ 0 := Function.ne_iff.2 ⟨_, hne.1⟩
  have h2 : part (fun _ a => a) T n τ' ≠ 0 := Function.ne_iff.2 ⟨_, hne.2⟩
  have hres : IsIntegerRestriction (part (fun _ a => a) (kr S T) n σ)
      (kr (part (fun _ a => a) S n τ) (part (fun _ a => a) T n τ')) :=
    zres_of_projection_substitution (fun _ a => (fun i => (a i).1, fun i => (a i).2)) (fun v a => cnt (fun a => a) a = σ v) hsplit
      fun _ => part_of_not_type _ _
  have hv := (φ.mono hres hp).trans (φ.kroneckerLe h1 h2)
  have hw : typeWt (fun v a => ws v a.1 + wt v a.2) σ = typeWt ws τ + typeWt wt τ' := by
    rw [typeWt_eq _ hσ, typeWt_eq ws (type_of_part_ne_zero hne.1), typeWt_eq wt (type_of_part_ne_zero hne.2)]
    simp only [sum_add_distrib]
  linarith [φ.val_part_add_typeWt_le_weightedValue (fun _ a => a) ws S n τ h1, φ.val_part_add_typeWt_le_weightedValue (fun _ a => a) wt T n τ' h2]

theorem letterWeightedValue_power {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ) (n : ℕ) :
    φ.letterWeightedValue (pw n T) (fun v a => ∑ i, wt v (a i)) = n * φ.letterWeightedValue T wt := by
  refine le_antisymm (φ.letterWeightedValue_le_of_forall_parts (tensorPow_ne_zero h0 n) fun m σ hp => ?_) ?_
  · rw [← mul_assoc, ← Nat.cast_mul]
    refine φ.val_add_le_weightedValue_of_degeneration (IsWeightMonotoneDegeneration.part (fun _ a => a) _ ?_) hp
    exact (IsWeightMonotoneDegeneration.refl _ _).comap (fun v => flatten (X v) m n) (fun _ _ => True) (fun z _ => (power_mul_flatten T z).symm)
      (by simp) fun z _ => (sum_congr rfl fun v _ => (sum_flatten (wt v) (z v)).symm).le
  · rcases n.eq_zero_or_pos with rfl | hn
    · have := φ.letterWeightedValue_zero (tensorPow_ne_zero h0 0)
      rw [φ.val_power_zero] at this
      simpa [Pi.zero_def] using this.ge
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← le_div_iff₀' hn']
    refine φ.letterWeightedValue_le_of_forall_parts h0 fun m τ hp => ?_
    rw [← mul_div_assoc, le_div_iff₀' hn', mul_add, ← φ.pow n hp]
    refine φ.val_add_le_weightedValue_of_projection (fun _ a j i => a i j) (fun v a => ∀ i, cnt (fun a => a) (a i) = τ v)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (tensorPow_ne_zero hp n)
    · exact (prod_congr rfl fun i _ => part_of_type _ T fun v => hx v i).trans prod_comm
    · obtain ⟨i, hi⟩ := not_forall.1 (hx <| forall_comm.1 ·)
      exact prod_eq_zero (mem_univ i) (part_of_not_type _ T hi)
    · refine le_of_eq ?_
      calc (n : ℝ) * typeWt wt τ = ∑ _i : Fin n, typeWt wt τ := by simp
        _ = ∑ i, ∑ v, ∑ j, wt v (x v i j) := sum_congr rfl fun i _ => typeWt_eq wt fun v => hx v i
        _ = _ := sum_comm.trans (sum_congr rfl fun v _ => sum_comm)

theorem weightedValue_le_of_val_part_le (ψ : IntegralFunctional V) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    (h : ∀ n τ, part (fun _ a => a) T n τ ≠ 0 →
      φ.val (part (fun _ a => a) T n τ) ≤ ψ.val (part (fun _ a => a) T n τ)) :
    φ.letterWeightedValue T wt ≤ ψ.letterWeightedValue T wt :=
  φ.letterWeightedValue_le_of_forall_parts h0 fun n τ hp => by linarith [h n τ hp, ψ.val_part_add_typeWt_le_weightedValue (fun _ a => a) wt T n τ hp]

private theorem weightedValue_word_le_sum {M : Type} (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {n : ℕ} (u : Fin n → M)
    (hu : ∀ i, T (u i) ≠ 0) : φ.letterWeightedValue (tensorProdFamily fun i => T (u i)) (fun v a => ∑ i, wt v (a i)) ≤
      ∑ i, φ.letterWeightedValue (T (u i)) wt := by
  induction n with
  | zero =>
    have h0 : (tensorProdFamily fun i => T (u i)) ≠ 0 := kroneckerPi_ne_zero hu
    have h1 : (tensorProdFamily fun i => T (u i)) = pw 0 (0 : (∀ v, X v) → ℚ) := funext fun _ => by simp [tensorProdFamily, pw]
    have h2 := φ.letterWeightedValue_zero h0
    rw [h1, φ.val_power_zero] at h2
    simpa [h1, Pi.zero_def] using h2.le
  | succ n ih =>
    have ht : ∀ i : Fin n, T (u i.succ) ≠ 0 := fun i => hu _
    rw [Fin.sum_univ_succ]
    refine le_trans ?_ ((φ.weightedValue_product_le_add (hu 0) (kroneckerPi_ne_zero ht) wt _).trans (add_le_add_right (ih _ ht) _))
    exact φ.weightedValue_comap_le (fun _ a => (a 0, fun i => a i.succ)) (fun x => Fin.prod_univ_succ _) (kroneckerPi_ne_zero hu)
      fun v a => (Fin.sum_univ_succ _).le

private theorem exists_words {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ)
    (τ : ∀ v, X v → ℕ) : ∃ W : (Fin n → M) → (∀ v, Fin n → X v) → ℚ,
      part (fun _ a => a) (∑ m, T m) n τ = ∑ u, W u ∧
      ∀ u, W u ≠ 0 → (∀ i, T (u i) ≠ 0) ∧ φ.val (W u) + typeWt wt τ ≤ ∑ i, φ.letterWeightedValue (T (u i)) wt := by
  classical
  refine ⟨fun u z => if ∀ v, cnt (fun a => a) (z v) = τ v then tensorProdFamily (fun i => T (u i)) z else 0,
    funext fun z => ?_, fun u hu => ?_⟩
  · rw [Finset.sum_apply]
    split_ifs with hz
    · simp only [part_of_type _ _ hz, pw, tensorProdFamily, Finset.sum_apply, Fintype.prod_sum]
    · simp [part_of_not_type _ _ hz]
  · have hT (i : Fin n) : T (u i) ≠ 0 := fun h => hu <| funext fun z => by
      simp [tensorProdFamily, prod_eq_zero (f := fun i => T (u i) fun v => z v i) (mem_univ i) (congrFun h _)]
    refine ⟨hT, le_trans ?_ (φ.weightedValue_word_le_sum T wt u hT)⟩
    rw [← one_mul (φ.letterWeightedValue _ _), ← Nat.cast_one (R := ℝ)]
    exact φ.val_add_le_weightedValue_of_projection (fun _ a _ => a) (fun v a => cnt (fun a => a) a = τ v)
      (fun x hx => by simp [pw, hx]) (fun x hx => ite_eq_right hx)
      (fun x hx => by simp [typeWt_eq wt hx]) hu

theorem weightedValue_sum_le_add_log_card {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {s : ℝ}
    (h : ∀ m, T m ≠ 0 → φ.letterWeightedValue (T m) wt ≤ s) (hs : ∑ m, T m ≠ 0) :
    φ.letterWeightedValue (∑ m, T m) wt ≤ s + φ.G * Real.log (Fintype.card M) := by
  classical
  refine φ.letterWeightedValue_le_of_forall_parts hs fun n τ hp => ?_
  obtain ⟨W, hW, hle⟩ := φ.exists_words T wt n τ
  rw [hW] at hp ⊢
  have := φ.sum_le W (s := n * s - typeWt wt τ) (fun u hu => ?_) hp
  · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
    linarith
  · have h1 : ∑ i, φ.letterWeightedValue (T (u i)) wt ≤ ∑ _i : Fin n, s := sum_le_sum fun i _ => h _ ((hle u hu).1 i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [(hle u hu).2]

private theorem sum_le_classes {U K : Type} [Fintype U] [Fintype K] (W : U → (∀ v, X v) → ℚ) (cl : U → K)
    {s : U → ℝ} {w G : ℝ} (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∀ u u', cl u = cl u' → s u = s u')
    (h : ∀ u, W u ≠ 0 → φ.val (W u) + w ≤ s u) (hW : ∑ u, W u ≠ 0) :
    φ.val (∑ u, W u) + w ≤ G * Real.log (∑ u, Real.exp (s u / G)) + φ.G * Real.log (Fintype.card K) := by
  classical
  rw [← Fintype.sum_fiberwise cl W] at hW ⊢
  have := φ.sum_le (fun k => ∑ u : {u // cl u = k}, W u) (s := G * Real.log (∑ u, Real.exp (s u / G)) - w)
    (fun k hk => ?_) hW
  · linarith
  obtain ⟨u₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hk
  have hcard : (1 : ℝ) ≤ Fintype.card {u // cl u = k} := by exact_mod_cast Fintype.card_pos_iff.2 ⟨u₀⟩
  have h1 := φ.sum_le (fun u : {u // cl u = k} => W u) (s := s u₀ - w)
    (fun u hu => by linarith [h u hu, hs u u₀ (u.2.trans u₀.2.symm)]) hk
  have h2 : (Fintype.card {u // cl u = k} : ℝ) * Real.exp (s u₀ / G) ≤ ∑ u, Real.exp (s u / G) := by
    rw [← Fintype.sum_fiberwise cl fun u => Real.exp (s u / G)]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => by positivity) (mem_univ k))
    rw [sum_congr rfl fun u _ => by rw [hs u u₀ (u.2.trans u₀.2.symm)], sum_const, nsmul_eq_mul, card_univ]
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h2) h0.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, mul_add, mul_div_cancel₀ _ h0.ne'] at h3
  linarith [mul_le_mul_of_nonneg_right hG (Real.log_nonneg hcard)]

private theorem weightedValue_sum_le_log_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ}
    (hG : φ.G ≤ G) (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    φ.letterWeightedValue (∑ m, T m) wt ≤ G * Real.log (∑ m, Real.exp (φ.letterWeightedValue (T m) wt / G)) := by
  classical
  refine PartBound.letterWeightedValue_le_of_partBound (C := φ.G * Fintype.card M) (fun n τ hp => ?_) hs
  obtain ⟨W, hW, hle⟩ := φ.exists_words T wt n τ
  rw [hW] at hp ⊢
  have h1 := φ.sum_le_classes W (K := M → Fin (n + 1)) (fun u m => ⟨cnt (fun a => a) u m, cnt_lt ..⟩) hG h0
    (fun u u' h => ?_) (fun u hu => (hle u hu).2) hp
  · have h2 : ∑ u : Fin n → M, Real.exp ((∑ i, φ.letterWeightedValue (T (u i)) wt) / G) =
        (∑ m, Real.exp (φ.letterWeightedValue (T m) wt / G)) ^ n := by
      simp only [sum_div, Real.exp_sum, Fintype.sum_pow]
    simp only [h2, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_add,
      Nat.cast_one] at h1
    linarith
  · have hc : cnt (fun a => a) u = cnt (fun a => a) u' := funext fun m => congrArg Fin.val (congrFun h m)
    rw [sum_eq_sum_cnt (fun a => a) u fun m => φ.letterWeightedValue (T m) wt,
      sum_eq_sum_cnt (fun a => a) u' fun m => φ.letterWeightedValue (T m) wt, hc]

theorem exp_weightedValue_sum_le_sum_exp {M : Type} [Fintype M] (T : M → (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) {G : ℝ} (hG : φ.G ≤ G)
    (h0 : 0 < G) (hs : ∑ m, T m ≠ 0) :
    Real.exp (φ.letterWeightedValue (∑ m, T m) wt / G) ≤
      open Classical in ∑ m with T m ≠ 0, Real.exp (φ.letterWeightedValue (T m) wt / G) := by
  classical
  have hmem (m : M) : m ∈ univ.filter (T · ≠ 0) ↔ T m ≠ 0 := by simp
  have hT : ∑ m, T m = ∑ m : {m // T m ≠ 0}, T m := by rw [← sum_subtype _ hmem, sum_filter_ne_zero]
  have h1 := φ.weightedValue_sum_le_log_sum_exp (fun m : {m // T m ≠ 0} => T m) wt hG h0 (hT ▸ hs)
  obtain ⟨m₀, -, hm₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  rw [← hT, ← sum_subtype _ hmem fun m => Real.exp (φ.letterWeightedValue (T m) wt / G), ← div_le_iff₀' h0] at h1
  exact (Real.le_log_iff_exp_le (sum_pos (fun _ _ => Real.exp_pos _) ⟨m₀, (hmem m₀).2 hm₀⟩)).1 h1

theorem exists_top (c : ∀ v, X v → Λ v) (β : ∀ v, Λ v → ℝ) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (n : ℕ) :
    ∃ τ, part c T n τ ≠ 0 ∧ n * (φ.letterWeightedValue T fun v a => β v (c v a)) ≤ φ.val (part c T n τ) + typeWt β τ +
      φ.G * ((∑ v, (Fintype.card (Λ v) : ℝ)) * Real.log (n + 1)) := by
  classical
  have hs : ∑ τ : ∀ v, Λ v → Fin (n + 1), part c T n (fun v l => τ v l) ≠ 0 := sum_part c T n ▸ tensorPow_ne_zero h0 n
  obtain ⟨τ₀, -, hτ₀⟩ := exists_ne_zero_of_sum_ne_zero hs
  obtain ⟨τ, hτ, hmax⟩ := exists_max_image
    (univ.filter fun τ : ∀ v, Λ v → Fin (n + 1) => part c T n (fun v l => τ v l) ≠ 0)
    (fun τ => φ.val (part c T n fun v l => τ v l) + typeWt β fun v l => τ v l) ⟨τ₀, by simpa using hτ₀⟩
  refine ⟨_, (mem_filter.1 hτ).2, ?_⟩
  rw [← φ.letterWeightedValue_power h0, ← log_card_types, ← sum_part c T n]
  refine φ.weightedValue_sum_le_add_log_card _ _ (fun σ hσ => le_trans ?_ (hmax σ (by simpa using hσ))) hs
  rw [← φ.letterWeightedValue_zero hσ]
  exact φ.weightedValue_le_add_of_support hσ fun z hz => by simp [typeWt_eq β (type_of_part_ne_zero hz)]

end IntegralFunctional
end AbcFoundations.Tiling
