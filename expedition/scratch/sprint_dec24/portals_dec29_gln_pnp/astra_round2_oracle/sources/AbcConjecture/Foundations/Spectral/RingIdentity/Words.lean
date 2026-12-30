module

public import AbcConjecture.Foundations.Spectral.RingIdentity.Terms
public import AbcConjecture.Foundations.Spectral.PreorderDuality

@[expose] public section

open Finset

namespace AbcFoundations.Spectral.RingId

variable {Q X A B : Type}

def pairs [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def sides [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => pairs 0 1 2 3
  | false => pairs 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integral_pairs (a b c d : Fin 4) : Integral (pairs (Q := Q) a b c d) := fun x => by
  unfold pairs
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem val_pairs [Nonempty Q] (F : PFun (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (at' (pairs (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : ZEquiv (pairs (Q := Q) a b c d) (kr (unitOn (A := Q) {a, b}) (unitOn (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), unitOn {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [unitOn, h]
    refine ⟨IsIntegerRestriction.sub' (fun _ x => (x, x)) fun x => ?_, IsIntegerRestriction.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [pairs, kr, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (unitOn_ne_zero _) (unitOn_ne_zero _), F.unitOn_pair, F.unitOn_pair, add_mul]
  rfl

theorem tLe_cross [Nonempty Q] {O : ThresholdClass} (h : ¬ NonTree O) :
    TensorLeModOne O (pairs (Q := Q) 0 2 1 3) (tensorDirectSum (sides (Q := Q))) := by
  have hne : sides (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [sides, pairs]⟩
  refine TensorLeModOne.of_points (Integral.integral_directSum fun i => by cases i <;> exact integral_pairs _ _ _ _)
    ((IsIntegerRestriction.intRestriction_directSum _ true).res.ne_zero hne) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have hlog := Real.log_natCast_nonneg (Fintype.card Q)
  rw [val_pairs F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.val_le_val_directSum _ id true)
    rw [sides, val_pairs F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.val_le_val_directSum _ id false)
    rw [sides, val_pairs F ![true, false, false, true] (by decide)]
    gcongr

end

theorem tableImage_tensorPow_directSum {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    tensorImage A (pw l (tensorDirectSum T)) =
      ∑ ω : Fin l → ι, tensorImage (fun v x y => A v x fun k => ⟨ω k, y k⟩) (tensorProdFamily fun k => T (ω k)) := by
  have h : pw l (tensorDirectSum T) = ∑ ω : Fin l → ι, tensorProdFamily fun k => directSumTerm T (ω k) := funext fun z => by
    simp only [pw, tensorProdFamily, directSum_eq_sum_directSumTerm, Finset.sum_apply, Fintype.prod_sum]
  rw [h, tableImage_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [tableImage_of_extend (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [tensorProdFamily, directSumTerm_mk]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => directSumTerm_mem_range (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  pairs 0 1 2 3 (fun v => (z v).1) * pairs 0 3 1 2 fun v => (z v).2

theorem signImage_ring [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : signImage (X := fun _ => X) T ring x = contract (fun v x i k => T v x (i, k)) x := by
  rw [signImage, tableImage_eq_sum_of_injective _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [contract, Fintype.sum_prod_type, Fin.prod_univ_four, ring, pairs]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, pairs, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem kroneckerPi_matchings_eq_ring (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    tensorProdFamily (X := fun _ _ => Q) (fun k => sides (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      pairs a b c d y = ∏ k, pairs a b c d fun v => y v k := fun a b c d y => by
    simp only [pairs, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [tensorProdFamily, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem exists_isRing_word (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, IsRing (L * l) f ∧ ∀ x,
      signImage (X := fun _ => X) T (tensorProdFamily (X := fun _ _ => Q) fun k => sides (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨contract fun v x i k => T v x (e.symm (i, k)), isRing_contract _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← signImage_ring fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [kroneckerPi_matchings_eq_ring, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem ringApprox_of_approx (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : ApproxMod1 θ acc J (pw l (pairs (Q := Q) 0 2 1 3)) (pw l (tensorDirectSum (sides (Q := Q))))) :
    RingApprox (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf hval using fun (j : Fin J) (ω : Fin l → Bool) =>
    exists_isRing_word hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : pw l (pairs (Q := Q) 0 2 1 3) x = cross x := by
    simp only [pw, pairs, cross, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, signImage (T j) (pw l (tensorDirectSum (sides (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [signImage, tableImage_tensorPow_directSum, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => hval j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end AbcFoundations.Spectral.RingId
