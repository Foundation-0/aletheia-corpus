/- Reading edition
Define the theta commutator pairing and prove bimultiplicativity.
Count characters to show that the subgroup dual to G has
order |G| times the square of the relative index [H₀ : G].
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ThetaGroup
variable {E H : Type} [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] (Θ : ThetaGroup E H)

private theorem t_fix_r_of_mem {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem exists_translation_eigenvalue (l m : H) :
    ∃ c : AlgebraicNumbers3ˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap AlgebraicNumbers3 E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.mulRel m l
    obtain ⟨c', hc'⟩ := Θ.mulRel l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.r_ne_zero l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.r_ne_zero (m + l) (by simp [hc])
    have hCNeZero : c' ≠ 0 := by rintro rfl; exact Θ.r_ne_zero (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero hCNeZero hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap AlgebraicNumbers3 E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap AlgebraicNumbers3 E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def translationPairing (l m : H) : AlgebraicNumbers3ˣ := (Θ.exists_translation_eigenvalue l m).choose

private theorem t_r_eq_pairing_mul {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap AlgebraicNumbers3 E (Θ.translationPairing l m) * Θ.r m :=
  (Θ.exists_translation_eigenvalue l m).choose_spec hl

private theorem translation_pairing_eq_of_eigenvalue {l m : H} (hl : l ∈ Θ.H₀) {c : AlgebraicNumbers3}
    (h : Θ.t l (Θ.r m) = algebraMap AlgebraicNumbers3 E c * Θ.r m) : (Θ.translationPairing l m : AlgebraicNumbers3) = c := by
  rw [Θ.t_r_eq_pairing_mul hl] at h
  exact (algebraMap AlgebraicNumbers3 E).injective (mul_right_cancel₀ (Θ.r_ne_zero m) h)

private theorem pairing_eq_one_iff {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.translationPairing l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.t_r_eq_pairing_mul hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.translation_pairing_eq_of_eigenvalue hl (by rw [map_one, one_mul, h]))

private theorem pairing_add_left3 {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.translationPairing (l + l') m = Θ.translationPairing l m * Θ.translationPairing l' m := by
  refine Units.ext (Θ.translation_pairing_eq_of_eigenvalue (add_mem hl hl') ?_)
  rw [Θ.t_add2, Θ.t_r_eq_pairing_mul hl', map_mul, AlgEquiv.commutes, Θ.t_r_eq_pairing_mul hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem pairing_add_right {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.translationPairing l (m + m') = Θ.translationPairing l m * Θ.translationPairing l m' := by
  obtain ⟨c, hc⟩ := Θ.mulRel m m'
  refine Units.ext (Θ.translation_pairing_eq_of_eigenvalue hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.t_add2, ← Θ.t_add2, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.t_r_eq_pairing_mul hl m, Θ.t_r_eq_pairing_mul hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem pairing_nsmul_left {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.translationPairing (n • l) m = Θ.translationPairing l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.pairing_eq_one_iff Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.t_add2, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.pairing_add_left3 (nsmul_mem hl n) hl, ih, pow_succ]

private def annihilator2 (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.t_fix_r_of_mem Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.pairing_eq_one_iff (hG hl)).2 (hm l hl)
    have h2 := (Θ.pairing_eq_one_iff (hG hl)).2 (hm' l hl)
    exact (Θ.pairing_eq_one_iff (hG hl)).1 (by rw [Θ.pairing_add_right (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.pairing_eq_one_iff (hG hl)).2 (hm l hl)
    have h0 : Θ.translationPairing l (-m) * Θ.translationPairing l m = 1 := by
      rw [← Θ.pairing_add_right (hG hl), neg_add_cancel, Θ.pairing_eq_one_iff (hG hl)]
      exact Θ.t_fix_r_of_mem Θ.H₀.zero_mem
    exact (Θ.pairing_eq_one_iff (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def pairingCharLeft (m : H) : Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.translationPairing ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.pairing_add_left3 (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def pairingHom : H →+ Additive (Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.pairingCharLeft m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.pairing_add_right (Multiplicative.toAdd l).2 m m')

private def pairingCharRight (l : Θ.H₀) : Multiplicative H →* AlgebraicNumbers3ˣ :=
  MonoidHom.mk' (fun m => Θ.translationPairing l (Multiplicative.toAdd m)) (fun a b => Θ.pairing_add_right l.2 _ _)

private theorem mem_pairingHom_ker_iff (m : H) : m ∈ Θ.pairingHom.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.pairing_eq_one_iff hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.pairing_eq_one_iff (Multiplicative.toAdd l).2).2 (Θ.t_fix_r_of_mem hm))

private theorem card_hom_units_eq_card (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* AlgebraicNumbers3ˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : AlgebraicNumbers3) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A AlgebraicNumbers3

private theorem card_eq_sq_and_surjective [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.pairingHom := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, card_hom_units_eq_card, Nat.card_congr Multiplicative.toAdd]
  have hCardPos : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact hCardPos.ne')
  have hKerEq : Θ.pairingHom.ker = Θ.H₀ := AddSubgroup.ext Θ.mem_pairingHom_ker_iff
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have hIndexLe : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.pairingHom
    rw [hKerEq] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have hCardLe : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : AlgebraicNumbers3) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* AlgebraicNumbers3ˣ) := Nat.finite_of_card_ne_zero (by
      rw [card_hom_units_eq_card]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K AlgebraicNumbers3ˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.pairingCharRight l ∈ (MonoidHom.domRestrictHom K AlgebraicNumbers3ˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.pairing_eq_one_iff l.2).2 (Θ.t_fix_r_of_mem x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.pairingCharRight l, hmem l⟩ : (MonoidHom.domRestrictHom K AlgebraicNumbers3ˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.translationPairing l m = Θ.translationPairing l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.pairing_eq_one_iff hd).1 ?_))
      have := Θ.pairing_add_left3 hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm hIndexLe hCardLe
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [hKerEq, hcard, hD, Nat.mul_div_cancel _ hCardPos]

private theorem card_mul_relIndex {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem card_dual_eq [Finite H] {G G' : AddSubgroup H} (h : Θ.isDualPair G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.card_eq_sq_and_surjective
  let subgroupG : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : AlgebraicNumbers3) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* AlgebraicNumbers3ˣ) := Nat.finite_of_card_ne_zero (by
    rw [card_hom_units_eq_card]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom subgroupG AlgebraicNumbers3ˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.pairingHom := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.pairing_eq_one_iff (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.pairing_eq_one_iff (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, card_hom_units_eq_card, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := card_mul_relIndex h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem theta_group_duality_proof : dualSubgroupStatement := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.annihilator2 G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.t_fix_r_of_mem hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.t_fix_r_of_mem hm, Θ.card_dual_eq h⟩, ?_⟩
  intro G₀ G₁ G₀' groupOnePrime l hG₀ hG₁ hle hl hidx
  have hsub : groupOnePrime ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have hRelIndex : groupOnePrime.relIndex G₀' = l := by
    have c₀ := Θ.card_dual_eq hG₀
    have c₁ := Θ.card_dual_eq hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := card_mul_relIndex hle
    have e₃ := card_mul_relIndex hsub
    have hpos : 0 < Nat.card groupOnePrime := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, hRelIndex, ?_⟩
  have hnle : ¬ G₀' ≤ groupOnePrime := fun h' =>
    hl.one_lt.ne' (by rw [← hRelIndex]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have hNotFix : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at hNotFix
  obtain ⟨a, ha, hab⟩ := hNotFix
  have haMemH : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.translationPairing a b, ?_, by rw [Algebra.smul_def]; exact Θ.t_r_eq_pairing_mul haMemH b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.pairing_eq_one_iff haMemH).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.pairing_nsmul_left haMemH]
  exact (Θ.pairing_eq_one_iff (nsmul_mem haMemH l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end ThetaGroup
end ArithmeticCore.AbelianHeights2.Dual
