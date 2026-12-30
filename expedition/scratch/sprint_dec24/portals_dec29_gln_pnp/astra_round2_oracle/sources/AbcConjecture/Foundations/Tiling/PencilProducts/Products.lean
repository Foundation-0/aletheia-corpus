module

public import AbcConjecture.Foundations.Tiling.PencilProducts.SharedLegs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PencilProducts
open End
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem link_comap_equiv (t : End B) (u : End A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (link s (t.comap φ) (u.comap ψ) fun β α => k (φ β) (ψ α)) = link s t u k :=
  link_comap s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl

section mul
variable (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ) (b' : κ' → End B) (a' : ι' → End B)
  (m' : Matrix κ' ι' ℚ)

private theorem ex_mul_eq [Nonempty A] [Nonempty B] : (pencil s b a m).ex F G * (pencil s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (link s (blkMul b b') (blkMul a a')
      fun β α => chi (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [pencil_eq, pencil_eq, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, mul_mul_mul_comm, exp_log_card_prod, ← ex_link_mul,
    ← link_comap_equiv _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _ * (link s (blkMul b b') (blkMul a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, chi_and]
  exact mul_mul_mul_comm ..

theorem mul_le_ex_pencil [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (pencil s b a m).ex F G * (pencil s b' a' m').ex F G ≤
      (pencil s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [ex_mul_eq, pencil_eq, WeightedPlacedTensor.ex_up]
  exact mul_le_mul_of_nonneg_left ((link_step (blkMul_loc b b') (blkMul_loc a a') _).img.ex_le F hG)
    (Real.exp_pos _).le

private theorem ex_link_blkMul {C : Type} [Fintype C] (t : End C) (k : C → (ι × ι') × A × B → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (link s t (blk fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (link s t (blkMul a a') k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  refine ((link_step (Loc.refl t) (blk_loc_blkMul a a') k).img.ex_le F hG).trans
    ((ex_link_label_le_mul_exp F s t _ _ _ (blkMul a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((link_step (Loc.refl t) (blkMul_label_zero_loc a a') k).img.ex_le F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [norm_blk_le hR ha l, norm_blk_le hR ha' l]

theorem ex_pencil_le_mul [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R) (hb : ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (pencil s (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (pencil s b a m).ex F G * (pencil s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [ex_mul_eq, pencil_eq, WeightedPlacedTensor.ex_up, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (WeightedPlacedTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((ex_link_blkMul F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [ex_link_swap, ex_link_swap F G s (blkMul b b')]
  exact ex_link_blkMul F b b' _ _ hR hb hb' hG
end mul

theorem pow_le_ex_pencil {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → End A)
    (a : ι → End A) (m : Matrix κ ι ℚ) : (pencil s b a m).ex F G ^ Fintype.card P ≤
      (pencil s (fun g : P → κ => End.pi fun p => b (g p)) (fun f : P → ι => End.pi fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ¬∀ _ : P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [WeightedPlacedTensor.ex_of_zero F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact WeightedPlacedTensor.ex_nonneg ..
  rw [← card_univ, ← prod_const, pencil_eq, pencil_eq, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, prod_mul_distrib,
    exp_log_card_pi s G (not_not.1 hA), ← ex_link_pi,
    ← link_comap_equiv _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((link_step (blkPi_loc b) (blkPi_loc a) _).img.ex_le F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (link s (blkPi b P) (blkPi a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, chi_forall]
  exact prod_mul_distrib

theorem le_ex_pencil_pi {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : End A) (a : ι → End A) :
    (pencil s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (pencil s (fun _ : Unit => End.pi fun _ : P => t) (fun f : P → ι => End.pi fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (pow_le_ex_pencil F hG _ a _).trans_eq ?_
  rw [← ex_pencil_reindex' F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (pencil s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)

end AbcFoundations.Tiling.PencilProducts
