import Erdos1183.CleanCore

/-!
An anchored word has two encodings. One supplies the step residue.
The other supplies its fourth power and a single auxiliary label.
Their minimum pays for all classes of the step.
-/
namespace Erdos1183.Fast
open Finset

variable {P Q M s k n d m e : ℕ} {S A : Finset ℕ}

def anchorBudget (s : ℕ) := wordBudget s 4 * wordBudget s 2

def labels (P Q M s : ℕ) (x : ℕ × ℕ) := row P Q M s x.1 x.2

theorem poly_four (x : Fin 4 → ZMod Q) (i : ℕ) :
    poly x i = x 0 + (i:ZMod Q)*x 1 + (i:ZMod Q)^2*x 2 + (i:ZMod Q)^3*x 3 := by
  rw [poly, Fin.sum_univ_four]
  change (i:ZMod Q)^0*x 0 + (i:ZMod Q)^1*x 1 + (i:ZMod Q)^2*x 2 + (i:ZMod Q)^3*x 3 = _
  rw [pow_zero, one_mul, pow_one]

abbrev AnchorCore (s Q k : ℕ) :=
  (CarryLabel s 4 × CarryLabel s 2) × (Fin k → ZMod Q)

def anchorCore (P Q M s k : ℕ) (x : ℕ × ℕ) : AnchorCore s Q k :=
  ((phaseTag P Q s x.1 x.2,binTag Q M s x.1 x.2),nonconstant P Q k x.1 x.2)

theorem anchor_core_size (s Q k : ℕ) [NeZero Q] :
    Fintype.card (AnchorCore s Q k) = anchorBudget s * Q^k := by
  unfold AnchorCore CarryLabel anchorBudget
  rw [Fintype.card_prod,Fintype.card_prod,momentTag_card,momentTag_card,
    Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem anchor_unique (hp : 0 < P) (hs : ∀ p ∈ S, p.Prime ∧ 64 ≤ p)
    (hd : level P d = k) (he : level P e = k) (i : Fin s)
    (hi : row P (modulus S) M s n d i = row P (modulus S) M s m e i)
    (ha : anchorCore P (modulus S) M s k (n,d) = anchorCore P (modulus S) M s k (m,e))
    (h₄ : d^4 ≡ e^4 [MOD modulus S])
    (hb : stepBin (modulus S) M d = stepBin (modulus S) M e) :
    row P (modulus S) M s n d = row P (modulus S) M s m e := by
  obtain ⟨hc,ht⟩ := Prod.mk.inj ha
  obtain ⟨hc,hb'⟩ := Prod.mk.inj hc
  obtain ⟨h₁,h₂,h₃⟩ := nonconstant_eq hs hp hd he h₄ ht
  have h₄' : (d : ZMod (modulus S))^4 = (e : ZMod (modulus S))^4 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h₄
  have hq := mod_pos (fun p hp => (hs p hp).1)
  have h₀ := congrArg Prod.fst hi
  rw [row_first hp,row_first hp,phaseCarry_eq hc,poly_four,poly_four,h₁,h₂,h₃,h₄'] at h₀
  have h₀ := add_right_cancel (add_right_cancel (add_right_cancel
    (add_left_cancel (add_right_cancel h₀))))
  have hb₀ := congrArg Prod.snd hi
  rw [row_second hq,row_second hq,binCarry_eq hb',hb] at hb₀
  have hb₀ := add_left_cancel (add_right_cancel hb₀)
  funext j
  apply Prod.ext
  · rw [row_first hp,row_first hp,phaseCarry_eq hc,poly_four,poly_four,h₁,h₂,h₃,h₄',h₀]
  · rw [row_second hq,row_second hq,binCarry_eq hb',hb,hb₀]

theorem anchor_two_counts (hp : 0 < P) (hm : 0 < M)
    (hs : ∀ p ∈ S, (p.Prime ∧ 64 ≤ p) ∧ p%4 = 1) (ha : A ⊆ S)
    (i : Fin s) (T : Finset (ℕ × ℕ))
    (ht : ∀ x ∈ T, active S x.2 = A ∧ level P x.2 = k)
    (hi : ∀ x ∈ T, ∀ y ∈ T,
      row P (modulus S) M s x.1 x.2 i = row P (modulus S) M s y.1 y.2 i) :
    (T.image (labels P (modulus S) M s)).card ≤ anchorBudget s * (modulus S)^k * modulus A ∧
    (T.image (labels P (modulus S) M s)).card * 4^A.card ≤
      anchorBudget s * (modulus S)^k * modulus A * M := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let _ : NeZero (modulus S) := ⟨(mod_pos (fun p hp => (hs p hp).1.1)).ne'⟩
  let D := T.image Prod.snd
  have hd : ∀ d ∈ D, active S d = A := by
    intro d h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (ht x hx).1
  let c := anchorCore P (modulus S) M s k
  let C := (univ : Finset (AnchorCore s (modulus S) k))
  have hc : C.card = anchorBudget s * (modulus S)^k := by
    rw [show C = univ from rfl,card_univ,anchor_core_size]
  have hu (x) (hx : x ∈ T) (y) (hy : y ∈ T) := anchor_unique hp
    (fun p hp => (hs p hp).1) (ht x hx).2 (ht y hy).2 i (hi x hx y hy)
  constructor
  · let U := D.image (fun d => d % modulus S)
    have hU := step_count (fun p hp => (hs p hp).1.1) ha D hd
    have hb : (C ×ˢ U).card ≤ anchorBudget s * (modulus S)^k * modulus A := by
      rw [card_product,hc]
      exact Nat.mul_le_mul_left _ hU
    refine le_trans ?_ hb
    apply card_image_by_tag T _ _ (fun x => (c x,x.2 % modulus S))
    · exact fun x hx => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _
        (mem_image_of_mem Prod.snd hx)⟩
    intro x hx y hy he
    obtain ⟨hc,hg⟩ := Prod.mk.inj he
    have h : x.2 ≡ y.2 [MOD modulus S] := hg
    exact hu x hx y hy hc (h.pow 4) (stepBin_congr h)
  · let V := D.image (fun d => d^4 % modulus S)
    have hV := fourth_count (fun p hp => ⟨(hs p hp).1.1,(hs p hp).2⟩) ha D hd
    let F := (C ×ˢ V) ×ˢ (univ : Finset (ZMod M))
    have hb : F.card * 4^A.card ≤ anchorBudget s * (modulus S)^k * modulus A * M := by
      unfold F
      rw [card_product,card_product,hc,card_univ,ZMod.card,mul_right_comm _ M,
        mul_assoc _ V.card]
      exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ hV)
    refine le_trans (Nat.mul_le_mul_right _ ?_) hb
    apply card_image_by_tag T _ _ (fun x => ((c x,x.2^4 % modulus S),stepBin (modulus S) M x.2))
    · exact fun x hx => mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_image_of_mem _
        (mem_image_of_mem Prod.snd hx)⟩,mem_univ _⟩
    intro x hx y hy he
    obtain ⟨he,hb⟩ := Prod.mk.inj he
    obtain ⟨hc,hg⟩ := Prod.mk.inj he
    exact hu x hx y hy hc hg hb

end Erdos1183.Fast
