/- Reading edition
Proves that an equivariant integer combination system whose relations carry nonpositive
weight admits an invariant real potential dominating each weight, using orbit-difference
subgroups and a cone extension argument.
-/

module

public import Mathlib
import P.Auxiliary.M.MaximalNoPositiveVerticalCones

@[expose] public section

namespace AuxiliaryTheory.InvariantForms

variable {A B : Type*}

noncomputable def natLinearCombination (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def weightSum (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem trivial_add2 (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    natLinearCombination c (n + n') = natLinearCombination c n + natLinearCombination c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem trivial_single (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    natLinearCombination c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem weightedValueSum_add (γ : A → ℝ) (n n' : A →₀ ℕ) : weightSum γ (n + n') = weightSum γ n + weightSum γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem weightedValueSum_single (γ : A → ℝ) (a : A) (k : ℕ) :
    weightSum γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def combinationAddHom (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (trivial_add2 c)

private noncomputable def weightAddHom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (weightedValueSum_add γ)

private theorem linear_combination_zero (c : A → B →₀ ℤ) : natLinearCombination c 0 = 0 := Finsupp.sum_zero_index

private theorem surjective_of_signed_basis {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, natLinearCombination c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, natLinearCombination c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, natLinearCombination c n = v := by
  change v ∈ AddMonoidHom.mrange (combinationAddHom c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w hWitness hw => exact add_mem hWitness hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinationAddHom c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (combinationAddHom c) from neg b) m

private theorem addHom_eq_sum_basis (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hWitness hw => simp [Finsupp.sum_add_index', add_mul, hWitness, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single2 {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def orbitDifferences (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem orbitDifferences_mono {s t : Set G} (hst : s ⊆ t) : orbitDifferences B s ≤ orbitDifferences B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, hWitness⟩ => ⟨g, hst hg, b, hWitness⟩

variable [MulAction G A]

private theorem move_generator {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem generatorSum_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : natLinearCombination c (move g n) = move g (natLinearCombination c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [linear_combination_zero, trivial_add2, trivial_single, move_single2, move_generator hc]

omit [MulAction G B] in
private theorem valueSum_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : weightSum γ (move g n) = weightSum γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [weightedValueSum_add, weightedValueSum_single, move_single2]

private theorem valueSum_nonpos_of_orbitDifferences {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hNonposOfVanish : ∀ n : A →₀ ℕ, natLinearCombination c n = 0 → weightSum γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : natLinearCombination c n ∈ orbitDifferences B s) : weightSum γ n ≤ 0 := by
  have hk : orbitDifferences B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, move_single2]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := hNonposOfVanish (∑ h : H, move (h : G) n) <| by
    change combinationAddHom c _ = 0
    simpa [map_sum, combinationAddHom, generatorSum_move hc] using hk hn
  change weightAddHom γ _ ≤ 0 at h
  simp [map_sum, weightAddHom, valueSum_move hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def weightedRelationSubmonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), natLinearCombination c n - x.1 ∈ orbitDifferences B (s : Set G) ∧
    weightSum γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [linear_combination_zero], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [weightedValueSum_add, hg, hg']; rfl⟩
    rw [trivial_add2, Prod.fst_add, add_sub_add_comm]
    exact add_mem (orbitDifferences_mono (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (orbitDifferences_mono (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem generator_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (natLinearCombination c n, weightSum γ n) ∈ weightedRelationSubmonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem orbit_difference_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ weightedRelationSubmonoid G c γ :=
  ⟨{g}, 0, by
    simp only [linear_combination_zero, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem exists_invariant_majorant {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (hNonposOfVanish : ∀ n : A →₀ ℕ, natLinearCombination c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, natLinearCombination c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, natLinearCombination c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have hScaleProperty : NoPositiveVertical (weightedRelationSubmonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact valueSum_nonpos_of_orbitDifferences hc hγ hNonposOfVanish Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := hScaleProperty.exists_bound_addHom fun v => by
    obtain ⟨n, rfl⟩ := surjective_of_signed_basis pos neg v
    exact ⟨_, generator_pair_mem c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (generator_pair_mem c γ (Finsupp.single a 1))
    rwa [trivial_single, weightedValueSum_single, one_smul, Nat.cast_one, one_mul, addHom_eq_sum_basis F] at h
  · have h1 := hF _ _ (orbit_difference_pair_mem c γ g b)
    have h2 := hF _ _ (orbit_difference_pair_mem c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end AuxiliaryTheory.InvariantForms
