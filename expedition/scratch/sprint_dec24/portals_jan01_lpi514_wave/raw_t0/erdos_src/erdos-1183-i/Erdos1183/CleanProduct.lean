import Erdos1183.CleanChannel

/-!
The coprime product construction keeps all label classes separate.
Only the mass estimate uses coprimality, by injection of periodic residues.
-/
namespace Erdos1183.Fast.Channel
open Finset
noncomputable section

def prod (C D : Channel) : Channel where
  Alphabet := C.Alphabet × D.Alphabet
  Class := C.Class × D.Class
  batches := C.batches + D.batches
  primes := C.primes + D.primes
  period := C.period * D.period
  symbol n := (C.symbol n, D.symbol n)
  index d := (C.index d, D.index d)
  U k := C.U k.1 * D.U k.2
  ratio k := C.ratio k.1 * D.ratio k.2

variable {C D : Channel}

theorem A_prod (k : (C.prod D).Class) :
    (C.prod D).A k = C.A k.1 * D.A k.2 := by
  change ((C.U k.1 * D.U k.2 : ℕ) : ℝ) * (C.ratio k.1 * D.ratio k.2) = _
  rw [Nat.cast_mul, A, A]
  ring

theorem anchorLoss_prod (C D : Channel) (s : ℕ) :
    (C.prod D).anchorLoss s = C.anchorLoss s * D.anchorLoss s :=
  pow_add _ _ _

theorem massLoss_prod (C D : Channel) (s : ℕ) :
    (C.prod D).massLoss s = C.massLoss s * D.massLoss s :=
  pow_add _ _ _

theorem fiveLoss_prod (C D : Channel) (s : ℕ) :
    (C.prod D).fiveLoss s = C.fiveLoss s * D.fiveLoss s :=
  pow_add _ _ _

theorem gain_prod (C D : Channel) : (C.prod D).gain = C.gain * D.gain := by
  change (6 : ℝ)^(C.batches + D.batches) * ((4 : ℝ)/5)^(C.primes + D.primes) = _
  rw [pow_add, pow_add, gain, gain]
  ring

theorem Anchored.left {s : ℕ} {i : Fin s} {T : Finset (ℕ × ℕ)}
    (h : (C.prod D).Anchored i T) : C.Anchored i T :=
  fun x hx y hy => congrArg Prod.fst (h x hx y hy)

theorem Anchored.right {s : ℕ} {i : Fin s} {T : Finset (ℕ × ℕ)}
    (h : (C.prod D).Anchored i T) : D.Anchored i T :=
  fun x hx y hy => congrArg Prod.snd (h x hx y hy)

theorem pair_count {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (T : Finset α) (f : α → β) (g : α → γ) (h : α → δ)
    (hinj : ∀ x y, f x = f y → g x = g y → h x = h y) :
    (T.image h).card ≤ (T.image f).card * (T.image g).card := by
  rw [← card_product]
  apply card_image_by_tag T _ _ (fun x => (f x,g x))
  · exact fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  · intro x _ y _ he
    exact hinj _ _ (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem literal_prod_eq {s : ℕ} {x y : ℕ × ℕ}
    (h₁ : C.literal s x = C.literal s y) (h₂ : D.literal s x = D.literal s y) :
    (C.prod D).literal s x = (C.prod D).literal s y := by
  funext i
  exact Prod.ext (congrFun h₁ i) (congrFun h₂ i)

theorem anchor_prod (hc : C.Valid) (hd : D.Valid) : (C.prod D).AnchorCount := by
  intro s k i T hk hi
  have hx := hc.anchored k.1 i T (fun x h => congrArg Prod.fst (hk x h)) hi.left
  have hy := hd.anchored k.2 i T (fun x h => congrArg Prod.snd (hk x h)) hi.right
  have h := pair_count T (C.literal s) (D.literal s) ((C.prod D).literal s)
    (fun _ _ h₁ h₂ => literal_prod_eq h₁ h₂)
  rw [anchorLoss_prod, A_prod, Nat.cast_mul]
  calc
    _ ≤ ((T.image (C.literal s)).card : ℝ) * (T.image (D.literal s)).card := by exact_mod_cast h
    _ ≤ ((C.anchorLoss s : ℝ)*C.A k.1) * (D.anchorLoss s*D.A k.2) :=
      mul_le_mul hx hy (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hx)
    _ = _ := by ring

theorem five_prod (hc : C.Valid) (hd : D.Valid) : (C.prod D).FiveCount := by
  intro s t ht T hT
  have hx := hc.five t ht T (fun j => (hT j).left)
  have hy := hd.five t ht T (fun j => (hT j).right)
  rw [fiveLoss_prod]
  refine le_trans (pair_count T (C.withIndex s) (D.withIndex s) _ ?_) (Nat.mul_le_mul hx hy)
  intro x y h₁ h₂
  have hx' : C.index x.2 = C.index y.2 := congrArg Prod.snd h₁
  have hy' : D.index x.2 = D.index y.2 := congrArg Prod.snd h₂
  have h' : (C.prod D).index x.2 = (C.prod D).index y.2 := Prod.ext hx' hy'
  exact Prod.ext (literal_prod_eq (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)) h'

theorem joint_residues {p q : ℕ} (h : p.Coprime q) (T : Finset ℕ)
    (hr : ∀ n ∈ T, n < p*q) :
    T.card ≤ (T.image (·%p)).card * (T.image (·%q)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun n => (n%p,n%q))
  · exact fun _ hn => mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  · intro n hn m hm he
    have h' : n%(p*q) = m%(p*q) := (Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj he)
    rwa [Nat.mod_eq_of_lt (hr n hn), Nat.mod_eq_of_lt (hr m hm)] at h'

theorem mass_prod (hc : C.Valid) (hd : D.Valid) (hp : C.period.Coprime D.period) :
    (C.prod D).MassCount := by
  intro s t ht d T hr he
  have hx := hc.residue_count (d := d) ht T (fun x hx y hy j => congrArg Prod.fst (he x hx y hy j))
  have hy := hd.residue_count (d := d) ht T (fun x hx y hy j => congrArg Prod.snd (he x hx y hy j))
  rw [massLoss_prod]
  change C.U (C.index d) * D.U (D.index d) * T.card ≤
    C.massLoss s * D.massLoss s * (C.period*D.period)
  refine (Nat.mul_le_mul_left _ (joint_residues hp T hr)).trans ?_
  rw [mul_mul_mul_comm, mul_mul_mul_comm (C.massLoss s)]
  exact Nat.mul_le_mul hx hy

theorem Valid.prod (hc : C.Valid) (hd : D.Valid) (hp : C.period.Coprime D.period) :
    (C.prod D).Valid := by
  refine ⟨Nat.mul_pos hc.positive hd.positive, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    anchor_prod hc hd, mass_prod hc hd hp, five_prod hc hd⟩
  · intro a b h
    exact Prod.ext (hc.cyclic (h.of_dvd (dvd_mul_right _ _)))
      (hd.cyclic (h.of_dvd (dvd_mul_left _ _)))
  · change Fintype.card (C.Alphabet × D.Alphabet) ≤ C.period*D.period
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul hc.alphabet hd.alphabet
  · change Fintype.card (C.Class × D.Class) ≤ 3^(C.batches+D.batches)*2^(C.primes+D.primes)
    rw [Fintype.card_prod, pow_add, pow_add, mul_mul_mul_comm]
    exact Nat.mul_le_mul hc.classes hd.classes
  · exact fun k => Nat.mul_pos (hc.u_pos k.1) (hd.u_pos k.2)
  · exact fun k => Nat.mul_le_mul (hc.u_le k.1) (hd.u_le k.2)
  · exact fun k => mul_nonneg (hc.ratio_nn k.1) (hd.ratio_nn k.2)
  · rw [gain_prod]
    change ∑ k : C.Class × D.Class, C.ratio k.1 * D.ratio k.2 ≤ _
    rw [Fintype.sum_prod_type, ← sum_mul_sum]
    exact mul_le_mul hc.sum_ratio hd.sum_ratio (sum_nonneg fun _ _ => hd.ratio_nn _)
      ((sum_nonneg fun _ _ => hc.ratio_nn _).trans hc.sum_ratio)

end
end Erdos1183.Fast.Channel
