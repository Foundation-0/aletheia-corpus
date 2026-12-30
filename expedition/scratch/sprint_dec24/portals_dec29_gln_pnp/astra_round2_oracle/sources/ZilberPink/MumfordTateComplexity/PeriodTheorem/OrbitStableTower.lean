import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements

set_option autoImplicit false
namespace MumfordTateComplexity

section Tower

variable {T : Type} (G : Type) [AddCommGroup T] [Group G] [DistribMulAction G T]

private def towerStep (ν : ℕ) (w : T) (X : Set T) : Set T :=
  {p | Nat.card G ≤ ν * Nat.card {γ : G // ∃ j : ℤ, γ • p - j • w ∈ X}}

private def tower (ν : ℕ) (w : T) (S₀ : AddSubgroup T) : ℕ → Set T
  | 0 => S₀
  | t + 1 => towerStep G ν w (tower ν w S₀ t)

variable {G}

private theorem towerStep_smul_mem {ν : ℕ} {w : T} {X : Set T} {p : T}
    (hp : p ∈ towerStep G ν w X) (γ₀ : G) : γ₀ • p ∈ towerStep G ν w X := by
  have e : {γ : G // ∃ j : ℤ, (γ * γ₀) • p - j • w ∈ X} ≃ {γ : G // ∃ j : ℤ, γ • p - j • w ∈ X} :=
    (Equiv.mulRight γ₀).subtypeEquiv fun γ => Iff.rfl
  show Nat.card G ≤ ν * Nat.card {γ : G // ∃ j : ℤ, γ • γ₀ • p - j • w ∈ X}
  simp_rw [← mul_smul]
  rwa [Nat.card_congr e]

private theorem subset_towerStep {ν : ℕ} {w : T} {X : Set T} (hX : ∀ γ : G, ∀ p ∈ X, γ • p ∈ X)
    (hν : 1 ≤ ν) : X ⊆ towerStep G ν w X := by
  intro p hp
  have e : {γ : G // ∃ j : ℤ, γ • p - j • w ∈ X} ≃ G :=
    Equiv.subtypeUnivEquiv fun γ => ⟨0, by simpa using hX γ p hp⟩
  show Nat.card G ≤ ν * Nat.card {γ : G // ∃ j : ℤ, γ • p - j • w ∈ X}
  rw [Nat.card_congr e]
  exact Nat.le_mul_of_pos_left _ hν

private theorem towerStep_add_mem [Finite G] {ν : ℕ} {w : T} {X : Set T} {S₀ : AddSubgroup T}
    (hS₀ : ∀ γ : G, ∀ s ∈ S₀, γ • s ∈ S₀) (hX : ∀ p ∈ X, ∀ s ∈ S₀, p + s ∈ X) {p : T}
    (hp : p ∈ towerStep G ν w X) {s : T} (hs : s ∈ S₀) : p + s ∈ towerStep G ν w X := by
  show Nat.card G ≤ ν * Nat.card {γ : G // ∃ j : ℤ, γ • (p + s) - j • w ∈ X}
  refine le_trans hp (Nat.mul_le_mul_left ν ?_)
  refine Nat.card_le_card_of_injective (fun γ => ⟨γ.1, γ.2.imp fun j hj => ?_⟩)
    fun a b h => Subtype.ext (Subtype.mk.inj h)
  rw [smul_add, add_sub_right_comm]
  exact hX _ hj _ (hS₀ γ.1 s hs)

private def classStabilizer (A : AddSubgroup T) (hA : ∀ γ : G, ∀ x ∈ A, γ • x ∈ A) (v : T) :
    Subgroup G where
  carrier := {γ | γ • v - v ∈ A}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a • v - v ∈ A at ha
    change b • v - v ∈ A at hb
    change (a * b) • v - v ∈ A
    have h : (a * b) • v - v = a • (b • v - v) + (a • v - v) := by
      rw [smul_sub, mul_smul]
      abel
    rw [h]
    exact A.add_mem (hA a _ hb) ha
  inv_mem' := by
    intro a ha
    change a • v - v ∈ A at ha
    change a⁻¹ • v - v ∈ A
    have h : a⁻¹ • v - v = -(a⁻¹ • (a • v - v)) := by
      rw [smul_sub, inv_smul_smul]
      abel
    rw [h]
    exact A.neg_mem (hA _ _ ha)

private theorem card_le_mul_card_stabilizer [Finite T] [Finite G] {ν : ℕ}
    (hν : Nat.card {x : T // 2 • x = 0} ≤ ν) (A : AddSubgroup T) (hA : ∀ γ : G, ∀ x ∈ A, γ • x ∈ A)
    {v : T} (hv : 2 • v ∈ A) : Nat.card G ≤ ν * Nat.card {γ : G // γ • v - v ∈ A} := by
  set H := classStabilizer A hA v
  let B : AddSubgroup T :=
    { carrier := {x | 2 • x ∈ A}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by simpa [smul_add] using A.add_mem hx hy
      neg_mem' := fun {x} hx => by simpa [smul_neg] using A.neg_mem hx }
  have h1 : H.index * Nat.card A ≤ Nat.card B := by
    rw [Subgroup.index, ← Nat.card_prod]
    refine Nat.card_le_card_of_injective
      (fun qa => ⟨Quotient.out qa.1 • v + qa.2, ?_⟩) ?_
    · show 2 • (Quotient.out qa.1 • v + (qa.2 : T)) ∈ A
      rw [smul_add, smul_comm]
      exact A.add_mem (hA _ _ hv) (A.nsmul_mem qa.2.2 2)
    · rintro ⟨q, a⟩ ⟨q', a'⟩ h
      have h' : Quotient.out q • v + (a : T) = Quotient.out q' • v + a' := congrArg Subtype.val h
      have hq : q = q' := by
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
        show ((Quotient.out q)⁻¹ * Quotient.out q') • v - v ∈ A
        have hv' : Quotient.out q' • v = Quotient.out q • v + a - a' := by
          rw [h']
          abel
        rw [mul_smul, hv', smul_sub, smul_add, inv_smul_smul]
        convert hA (Quotient.out q)⁻¹ _ (A.sub_mem a.2 a'.2) using 1
        rw [smul_sub]
        abel
      subst hq
      exact Prod.ext rfl (Subtype.ext (add_left_cancel h'))
  have h2 : Nat.card B ≤ Nat.card {x : T // 2 • x = 0} * Nat.card A := by
    let f : B →+ A :=
      { toFun := fun x => ⟨2 • (x : T), x.2⟩
        map_zero' := by ext; simp
        map_add' := fun x y => by ext; simp [smul_add] }
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    refine Nat.mul_le_mul ?_ ?_
    · refine Nat.card_le_card_of_injective (fun x => ⟨((x : B) : T), ?_⟩) ?_
      · have hx := x.2
        rw [AddMonoidHom.mem_ker] at hx
        exact congrArg Subtype.val hx
      · intro x y hxy
        apply Subtype.ext
        apply Subtype.ext
        have hval := congrArg Subtype.val hxy
        exact hval
    · exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have hidx : H.index ≤ ν :=
    Nat.le_of_mul_le_mul_right (h1.trans (h2.trans (Nat.mul_le_mul_right _ hν))) Nat.card_pos
  have hcard : Nat.card {γ : G // γ • v - v ∈ A} = Nat.card H := rfl
  rw [hcard, ← H.card_mul_index, mul_comm ν]
  exact Nat.mul_le_mul_left _ hidx

private def translations [Finite T] (X : Set T) : AddSubgroup T where
  carrier := {x | ∀ p ∈ X, p + x ∈ X}
  zero_mem' := fun p hp => by rwa [add_zero]
  add_mem' := fun {a b} ha hb p hp => by
    rw [← add_assoc]
    exact hb _ (ha p hp)
  neg_mem' := fun {x} hx => by
    have hk : ∀ k : ℕ, ∀ p ∈ X, p + k • x ∈ X := by
      intro k
      induction k with
      | zero => intro p hp; rwa [zero_smul, add_zero]
      | succ k ih => intro p hp; rw [succ_nsmul, ← add_assoc]; exact hx _ (ih p hp)
    have hneg : (addOrderOf x - 1) • x = -x := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (addOrderOf_pos x), addOrderOf_nsmul_eq_zero]
    show ∀ p ∈ X, p + -x ∈ X
    rw [← hneg]
    exact hk _

private theorem closure_smul_mem (A : AddSubgroup T) (hA : ∀ γ : G, ∀ x ∈ A, γ • x ∈ A) (v : T)
    (γ : G) {x : T} (hx : x ∈ AddSubgroup.closure ((A : Set T) ∪ Set.range fun γ : G => γ • v)) :
    γ • x ∈ AddSubgroup.closure ((A : Set T) ∪ Set.range fun γ : G => γ • v) := by
  have hle : AddSubgroup.closure ((A : Set T) ∪ Set.range fun γ : G => γ • v) ≤
      (AddSubgroup.closure ((A : Set T) ∪ Set.range fun γ : G => γ • v)).comap
        (DistribSMul.toAddMonoidHom T γ) := by
    rw [AddSubgroup.closure_le]
    rintro y (hy | ⟨δ, rfl⟩)
    · exact AddSubgroup.subset_closure (Or.inl (hA γ y hy))
    · exact AddSubgroup.subset_closure (Or.inr ⟨γ * δ, mul_smul γ δ v⟩)
  exact hle hx

private theorem mem_translations_closure [Finite T] [Finite G] {ν : ℕ} {w : T} {X : Set T}
    (hfix : towerStep G ν w X ⊆ X) (hX : ∀ γ : G, ∀ p ∈ X, γ • p ∈ X)
    (hν : Nat.card {x : T // 2 • x = 0} ≤ ν) (A : AddSubgroup T) (hA : ∀ γ : G, ∀ x ∈ A, γ • x ∈ A)
    (hAX : A ≤ translations X) (j : ℤ) (hv : 2 • (j • w) ∈ A) :
    AddSubgroup.closure ((A : Set T) ∪ Set.range fun γ : G => γ • (j • w)) ≤ translations X := by
  rw [AddSubgroup.closure_le]
  rintro x (hx | ⟨γ₀, rfl⟩)
  · exact hAX hx
  · intro p hp
    apply hfix
    refine le_trans (card_le_mul_card_stabilizer hν A hA hv) (Nat.mul_le_mul_left ν ?_)
    refine Nat.card_le_card_of_injective (fun γ => ⟨γ.1 * γ₀⁻¹, j, ?_⟩) ?_
    · have h := hAX γ.2 _ (hX (γ.1 * γ₀⁻¹) p hp)
      convert h using 1
      rw [smul_add, smul_smul, inv_mul_cancel_right, add_sub_assoc]
    · intro a b h
      exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

end Tower

theorem B1_holds : B1 := by
  intro T G _ _ _ _ _ S₀ w n ν hS₀ hw hν
  have hν1 : 1 ≤ ν := by
    have : Nonempty {x : T // 2 • x = 0} := ⟨⟨0, smul_zero 2⟩⟩
    exact le_trans Nat.card_pos hν
  have hsmul : ∀ t (γ : G), ∀ p ∈ tower G ν w S₀ t, γ • p ∈ tower G ν w S₀ t := by
    rintro (_ | t) γ p hp
    · exact hS₀ γ p hp
    · exact towerStep_smul_mem hp γ
  have hadd : ∀ t, ∀ p ∈ tower G ν w S₀ t, ∀ s ∈ S₀, p + s ∈ tower G ν w S₀ t := by
    intro t
    induction t with
    | zero => exact fun p hp s hs => S₀.add_mem hp hs
    | succ t ih => exact fun p hp s hs => towerStep_add_mem hS₀ ih hp hs
  have hmono : Monotone (tower G ν w S₀) :=
    monotone_nat_of_le_succ fun t => subset_towerStep (hsmul t) hν1
  refine ⟨tower G ν w S₀, rfl, hmono, hsmul, hadd, fun t p hp => hp, ?_⟩
  obtain ⟨t₀, hfix⟩ : ∃ t₀, tower G ν w S₀ (t₀ + 1) ⊆ tower G ν w S₀ t₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (tower G ν w S₀)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, heq ▸ hmono h⟩
    · exact ⟨b, heq.symm ▸ hmono h⟩
  set X := tower G ν w S₀ t₀ with hXdef
  have key : ∀ m ≤ n, ∃ A : AddSubgroup T, (∀ γ : G, ∀ x ∈ A, γ • x ∈ A) ∧
      A ≤ translations X ∧ 2 ^ (n - m) • w ∈ A := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨S₀, hS₀, fun x hx p hp => hadd t₀ p hp x hx, by simpa using hw⟩
    | succ m ih =>
      intro hm
      obtain ⟨A, hA, hAX, hwA⟩ := ih (by omega)
      have h2 : 2 • (((2 ^ (n - (m + 1)) : ℕ) : ℤ) • w) ∈ A := by
        rw [natCast_zsmul, smul_smul, ← pow_succ']
        rwa [show n - (m + 1) + 1 = n - m by omega]
      refine ⟨_, closure_smul_mem A hA _, mem_translations_closure hfix (hsmul t₀) hν A hA hAX _ h2, ?_⟩
      simp only [natCast_zsmul]
      exact AddSubgroup.subset_closure (Or.inr ⟨1, one_smul G _⟩)
  obtain ⟨A, -, hAX, hwA⟩ := key n le_rfl
  rw [Nat.sub_self, pow_zero, one_smul] at hwA
  intro s hs j
  exact ⟨t₀, hAX (A.zsmul_mem hwA j) s (hmono (Nat.zero_le t₀) hs)⟩

end MumfordTateComplexity
