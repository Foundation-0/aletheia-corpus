/- Reading edition
Develops root space projections, coroots and Cartan integers for a split torus, proves sl2
weight bounds via highest weight strings, and shows a restricted trace form is a bounded
rational multiple of a pulled-back Killing form.
-/

import Mathlib
import P.PureShimura.R.RootSystemBlocksAndLocalBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix

section SectionA
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T)

theorem proj_mulVec_torus_eq_zero (k : Fin R.m) {s : Vec2 n K} (hs : s ∈ T) : R.π k *ᵥ s = 0 := (R.consequence_of_common_and_shared k).2.2.2 s hs

theorem proj_mulVec_rootVec (k j : Fin R.m) : R.π k *ᵥ R.z j = if k = j then R.z j else 0 := by
  split_ifs with h
  · subst h; exact (R.consequence_of_common_and_shared k).2.1
  · exact (R.consequence_of_common_and_shared j).2.2.1 k h

theorem proj_mem_span_root (k : Fin R.m) (y : Vec2 n K) : ∃ c : K, R.π k *ᵥ y = c • R.z k := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 k)
  exact ⟨c, hc.symm⟩

theorem proj_proj_mulVec (k j : Fin R.m) (y : Vec2 n K) :
    R.π k *ᵥ (R.π j *ᵥ y) = if k = j then R.π j *ᵥ y else 0 := by
  obtain ⟨c, hc⟩ := proj_mem_span_root R j y
  rw [hc, mulVec_smul, proj_mulVec_rootVec]
  split_ifs <;> simp

theorem mem_torus_iff_proj_zero (y : Vec2 n K) : y ∈ T ↔ ∀ k, R.π k *ᵥ y = 0 := by
  constructor
  · intro hy k; exact proj_mulVec_torus_eq_zero R k hy
  · intro h
    have := (R.dec y).1
    simpa [h] using this

theorem ad_torus_eq_sum_proj {s : Vec2 n K} (hs : s ∈ T) (y : Vec2 n K) :
    ad L K s *ᵥ y = ∑ j, R.α j s • (R.π j *ᵥ y) := by
  have ht := (R.dec y).1
  have e1 : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  conv_lhs => rw [e1]
  rw [mulVec_add, (R.norm_charpoly_root_le s hs).1 _ ht, zero_add, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := proj_mem_span_root R j y
  rw [hc, mulVec_smul, ((R.norm_charpoly_root_le s hs).2 j).1, smul_comm]

theorem proj_ad_torus {s : Vec2 n K} (hs : s ∈ T) (k : Fin R.m) (y : Vec2 n K) :
    R.π k *ᵥ (ad L K s *ᵥ y) = R.α k s • (R.π k *ᵥ y) := by
  rw [ad_torus_eq_sum_proj R hs, mulVec_sum]
  simp_rw [mulVec_smul, proj_proj_mulVec]
  simp

theorem coroot_mem_torus2 (i : Fin R.m) : R.c i ∈ T := (R.co i).1
theorem root_eval_coroot (i j : Fin R.m) : R.α j (R.c i) = (R.A i j : K) := ((R.co i).2.2 j).1
theorem rootVec_ne_zero (i : Fin R.m) : R.z i ≠ 0 := (R.consequence_of_common_and_shared i).1

theorem root_eval_own_coroot [CharZero K] (i : Fin R.m) : R.α i (R.c i) = 2 := by
  rw [root_eval_coroot, (R.co i).2.1]; norm_num

theorem exists_torus_root_ne_zero [CharZero K] (i : Fin R.m) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨R.c i, coroot_mem_torus2 R i, by rw [root_eval_own_coroot]; norm_num⟩

theorem exists_torus_separating_roots (i j : Fin R.m) (h : i ≠ j) : ∃ s ∈ T, R.α i s ≠ R.α j s := by
  by_contra hc
  push_neg at hc
  exact h (R.inj i j hc)

theorem eq_smul_rootVec_of_eigen [CharZero K] (i : Fin R.m) {y : Vec2 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = R.α i s • y) :
    ∃ c : K, y = c • R.z i := by
  have hk : ∀ k, k ≠ i → R.π k *ᵥ y = 0 := by
    intro k hk
    obtain ⟨s, hs, hNonzero⟩ := exists_torus_separating_roots R k i hk
    have h1 := proj_ad_torus R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (R.α i s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hNonzero
    · exact h
  obtain ⟨c, hc⟩ := proj_mem_span_root R i y
  refine ⟨c, ?_⟩
  obtain ⟨s, hs, hNonzero⟩ := exists_torus_root_ne_zero R i
  have e1 := hy s hs
  have e2 : ad L K s *ᵥ y = R.α i s • (R.π i *ᵥ y) := by
    rw [ad_torus_eq_sum_proj R hs, Finset.sum_eq_single i (fun k _ hki => by rw [hk k hki, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
  have : R.α i s • (y - R.π i *ᵥ y) = 0 := by rw [smul_sub, ← e1, ← e2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact absurd h hNonzero
  · rw [← hc]; exact sub_eq_zero.1 h

theorem negRoot_involutive (i : Fin R.m) : R.conjIndex2 (R.conjIndex2 i) = i :=
  R.inj _ _ fun s hs => by rw [((R.norm_charpoly_root_le s hs).2 (R.conjIndex2 i)).2, ((R.norm_charpoly_root_le s hs).2 i).2, neg_neg]

theorem negRoot_ne_self [CharZero K] (i : Fin R.m) : R.conjIndex2 i ≠ i := by
  intro h
  obtain ⟨s, hs, hNonzero⟩ := exists_torus_root_ne_zero R i
  have := ((R.norm_charpoly_root_le s hs).2 i).2
  rw [h] at this
  exact hNonzero (by linear_combination this / 2)

end SectionA

section SectionB
variable {K : Type} [Field K] {N : ℕ}

theorem smul_mulVec3 {M : ℕ} (c : K) (A : SquareMatrix M K) (x : Vec2 M K) : (c • A) *ᵥ x = c • (A *ᵥ x) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem matrix_ext_mulVec2 {M : ℕ} {A B : SquareMatrix M K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem rect_matrix_ext_mulVec {M M' : ℕ} {A B : Matrix (Fin M') (Fin M) K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp only [Matrix.toLin'_apply, h])

theorem mulVec_comm_of_commute2 {M : ℕ} {A e : SquareMatrix M K} (h : A * e = e * A) (y : Vec2 M K) : A *ᵥ (e *ᵥ y) = e *ᵥ (A *ᵥ y) := by
  rw [mulVec_mulVec, h, ← mulVec_mulVec]

theorem sl2_raise_zero_of_weight_zero [CharZero K] {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : Vec2 N K} (hWitness : H *ᵥ v = 0) (h1 : E *ᵥ (E *ᵥ v) = 0)
    (h2 : F *ᵥ (F *ᵥ v) = 0) (h3 : F *ᵥ (F *ᵥ (E *ᵥ v)) = 0) : E *ᵥ v = 0 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHE
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  have hu : H *ᵥ (F *ᵥ v) = (-2 : K) • (F *ᵥ v) := by rw [C, hWitness, mulVec_zero, zero_add]
  have hFCommute : F *ᵥ (E *ᵥ v) = E *ᵥ (F *ᵥ v) := by rw [A v, hWitness, add_zero]
  have A' := A (F *ᵥ v)
  rw [h2, mulVec_zero, hu] at A'
  have hFFE : F *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ v) := by
    rw [hFCommute, eq_sub_of_add_eq A'.symm]; simp
  have hu0 : F *ᵥ v = 0 := by
    rw [h3] at hFFE
    exact (smul_eq_zero.1 hFFE.symm).resolve_left two_ne_zero
  have hFEZero : F *ᵥ (E *ᵥ v) = 0 := by rw [hFCommute, hu0, mulVec_zero]
  have hHEigen : H *ᵥ (E *ᵥ v) = (2 : K) • (E *ᵥ v) := by rw [B, hWitness, mulVec_zero, zero_add]
  have A2 := A (E *ᵥ v)
  rw [hFEZero, mulVec_zero, h1, mulVec_zero, zero_add, hHEigen] at A2
  exact (smul_eq_zero.1 A2.symm).resolve_left two_ne_zero

end SectionB


section SectionC
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T)

include R in
theorem proj_mulVec_mem_torus {e : SquareMatrix n K} (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {s : Vec2 n K} (hs : s ∈ T) :
    e *ᵥ s ∈ T := by
  rw [mem_torus_iff_proj_zero R]
  intro k
  have h0 : ad L K (R.c k) *ᵥ (e *ᵥ s) = 0 := by
    rw [mulVec_comm_of_commute2 (hT _ (coroot_mem_torus2 R k)), (R.norm_charpoly_root_le _ (coroot_mem_torus2 R k)).1 s hs, mulVec_zero]
  have := proj_ad_torus R (coroot_mem_torus2 R k) k (e *ᵥ s)
  rw [h0, mulVec_zero, root_eval_own_coroot] at this
  exact (smul_eq_zero.1 this.symm).resolve_left two_ne_zero

theorem idem_rootVec_fixed_or_zero {e : SquareMatrix n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) (i : Fin R.m) :
    e *ᵥ R.z i = R.z i ∨ e *ᵥ R.z i = 0 := by
  obtain ⟨c, hc⟩ := eq_smul_rootVec_of_eigen R i (y := e *ᵥ R.z i) fun s hs => by
    rw [mulVec_comm_of_commute2 (hT s hs), ((R.norm_charpoly_root_le s hs).2 i).1, mulVec_smul]
  have h2 : e *ᵥ (e *ᵥ R.z i) = e *ᵥ R.z i := by rw [mulVec_mulVec, he]
  rw [hc, mulVec_smul, hc, smul_smul] at h2
  have : (c * c - c) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · have : c * (c - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h0 | h1
    · right; rw [hc, h0, zero_smul]
    · left; rw [hc, sub_eq_zero.1 h1, one_smul]
  · exact absurd h (rootVec_ne_zero R i)

theorem root_eval_proj_torus {e : SquareMatrix n K} (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) {s : Vec2 n K} (hs : s ∈ T) :
    R.α i (e *ᵥ s) = R.α i s := by
  have hR := proj_mulVec_mem_torus R hT hs
  have h1 : ad L K (e *ᵥ s) *ᵥ R.z i = R.α i s • R.z i := by
    rw [PureShimura2.L.ad_mul_vec_antisymm (L := L) (e *ᵥ s) (R.z i), mulVec_comm_of_commute2 (hComm3 _ hi) s, PureShimura2.L.ad_mul_vec_antisymm (L := L) (R.z i) s,
      ((R.norm_charpoly_root_le s hs).2 i).1, mulVec_neg, neg_neg, mulVec_smul, hi]
  have h2 := ((R.norm_charpoly_root_le _ hR).2 i).1
  rw [h1] at h2
  have : (R.α i s - R.α i (e *ᵥ s)) • R.z i = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.1 this with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h (rootVec_ne_zero R i)

theorem idem_fix_negRoot {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.z (R.conjIndex2 i) = R.z (R.conjIndex2 i) := by
  rcases idem_rootVec_fixed_or_zero R he hT (R.conjIndex2 i) with h | h
  · exact h
  · exfalso
    have h0 : e *ᵥ R.c i = 0 := by
      show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i)) = 0
      rw [← mulVec_comm_of_commute2 (hComm3 _ hi), h, mulVec_zero]
    have := root_eval_proj_torus R hComm3 hT hi (coroot_mem_torus2 R i)
    rw [h0, map_zero, root_eval_own_coroot] at this
    exact two_ne_zero this.symm

theorem idem_fix_coroot {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s) {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    e *ᵥ R.c i = R.c i := by
  show e *ᵥ (ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i)) = ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i)
  rw [← mulVec_comm_of_commute2 (hComm3 _ hi), idem_fix_negRoot R he hComm3 hT hi]

theorem eigen_decomp_root_proj {β : Vec2 n K → K} {y : Vec2 n K} (hy : ∀ s ∈ T, ad L K s *ᵥ y = β s • y) {s₀ : Vec2 n K}
    (hs₀ : s₀ ∈ T) (hb : β s₀ ≠ 0) :
    y = ∑ k, R.π k *ᵥ y ∧ ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
  have hk : ∀ k, R.π k *ᵥ y ≠ 0 → ∀ s ∈ T, R.α k s = β s := by
    intro k hk s hs
    have h1 := proj_ad_torus R hs k y
    rw [hy s hs, mulVec_smul] at h1
    have : (β s - R.α k s) • (R.π k *ᵥ y) = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 this with h | h
    · exact (sub_eq_zero.1 h).symm
    · exact absurd h hk
  refine ⟨?_, hk⟩
  have e1 := hy s₀ hs₀
  rw [ad_torus_eq_sum_proj R hs₀] at e1
  have e2 : ∑ j, R.α j s₀ • (R.π j *ᵥ y) = β s₀ • ∑ j, R.π j *ᵥ y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R.π j *ᵥ y = 0
    · rw [h, smul_zero, smul_zero]
    · rw [hk j h s₀ hs₀]
  rw [e2] at e1
  have : β s₀ • (y - ∑ j, R.π j *ᵥ y) = 0 := by rw [smul_sub, e1, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hb)

theorem sl2_triple_root_commutators (i : Fin R.m) :
    ad L K (R.z i) * ad L K (R.z (R.conjIndex2 i)) - ad L K (R.z (R.conjIndex2 i)) * ad L K (R.z i) = ad L K (R.c i) ∧
    ad L K (R.c i) * ad L K (R.z i) - ad L K (R.z i) * ad L K (R.c i) = (2 : K) • ad L K (R.z i) ∧
    ad L K (R.c i) * ad L K (R.z (R.conjIndex2 i)) - ad L K (R.z (R.conjIndex2 i)) * ad L K (R.c i) = (-2 : K) • ad L K (R.z (R.conjIndex2 i)) := by
  refine ⟨(PureShimura2.L.ad_bracket_eq_commutator _ _).symm, ?_, ?_⟩
  · rw [← PureShimura2.L.ad_bracket_eq_commutator, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).1, root_eval_own_coroot, PureShimura2.L.ad_smul]
  · rw [← PureShimura2.L.ad_bracket_eq_commutator, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 (R.conjIndex2 i)).1, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).2, root_eval_own_coroot, PureShimura2.L.ad_smul]
    all_goals norm_num

theorem ad_root_mul_idem_zero {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hBoxRow : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    (i : Fin R.m) (h : ∀ s ∈ T, R.α i (e *ᵥ s) = 0) : ad L K (R.z i) * e = 0 := by
  have hi : e *ᵥ R.z i = 0 := by
    rcases idem_rootVec_fixed_or_zero R he hT i with h1 | h1
    · have := root_eval_proj_torus R hComm3 hT h1 (coroot_mem_torus2 R i)
      rw [h (R.c i) (coroot_mem_torus2 R i), root_eval_own_coroot] at this
      exact absurd this.symm two_ne_zero
    · exact h1
  have hz : ∀ j, e *ᵥ R.z j = R.z j → ad L K (R.z i) *ᵥ R.z j = 0 := by
    intro j hj
    have hng := idem_fix_negRoot R he hComm3 hT hj
    have hij : i ≠ j := fun h' => rootVec_ne_zero R i (by rw [← h'] at hj; rw [← hj, hi])
    have hinj : i ≠ R.conjIndex2 j := fun h' => rootVec_ne_zero R i (by rw [← h'] at hng; rw [← hng, hi])
    have hcj : R.α i (R.c j) = 0 := by rw [← idem_fix_coroot R he hComm3 hT hj]; exact h _ (coroot_mem_torus2 R j)
    obtain ⟨t1, t2, hEstimate13⟩ := sl2_triple_root_commutators R j
    have hWitness : ad L K (R.c j) *ᵥ R.z i = 0 := by rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R j)).2 i).1, hcj, zero_smul]
    have h1 : ad L K (R.z j) *ᵥ (ad L K (R.z j) *ᵥ R.z i) = 0 := hBoxRow j i hj hij hinj
    have h2 : ad L K (R.z (R.conjIndex2 j)) *ᵥ (ad L K (R.z (R.conjIndex2 j)) *ᵥ R.z i) = 0 :=
      hBoxRow (R.conjIndex2 j) i hng hinj (by rw [negRoot_involutive]; exact hij)
    set w := ad L K (R.z j) *ᵥ R.z i with hw
    have hwt : ∀ s ∈ T, ad L K s *ᵥ w = (R.α i s + R.α j s) • w := by
      intro s hs
      rw [hw, PureShimura2.L.base_scale_input, ((R.norm_charpoly_root_le s hs).2 j).1, PureShimura2.L.ad_smul, smul_mulVec3, ((R.norm_charpoly_root_le s hs).2 i).1, mulVec_smul,
        add_smul]
      abel
    have h3 : ad L K (R.z (R.conjIndex2 j)) *ᵥ (ad L K (R.z (R.conjIndex2 j)) *ᵥ w) = 0 := by
      have hb : R.α i (R.c j) + R.α j (R.c j) ≠ 0 := by rw [hcj, root_eval_own_coroot]; norm_num
      obtain ⟨d1, d2⟩ := eigen_decomp_root_proj R hwt (coroot_mem_torus2 R j) hb
      rw [d1, mulVec_sum, mulVec_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : R.π k *ᵥ w = 0
      · rw [hk, mulVec_zero, mulVec_zero]
      · have hak := d2 k hk
        obtain ⟨c, hc⟩ := proj_mem_span_root R k w
        have hkj : k ≠ R.conjIndex2 j := by
          intro h'
          have := hak _ (coroot_mem_torus2 R j)
          rw [h', ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R j)).2 j).2, hcj, root_eval_own_coroot] at this
          norm_num at this
        have hkj' : k ≠ R.conjIndex2 (R.conjIndex2 j) := by
          rw [negRoot_involutive]
          intro h'
          obtain ⟨s, hs, hNonzero⟩ := exists_torus_root_ne_zero R i
          have := hak s hs
          rw [h'] at this
          exact hNonzero (by linear_combination -this)
        rw [hc, mulVec_smul, mulVec_smul, hBoxRow (R.conjIndex2 j) k hng hkj hkj', smul_zero]
    rw [PureShimura2.L.ad_mul_vec_antisymm (L := L) (R.z i) (R.z j), sl2_raise_zero_of_weight_zero t1 t2 hEstimate13 hWitness h1 h2 h3, neg_zero]
  refine matrix_ext_mulVec2 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
    rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
  rw [hd, mulVec_add, mulVec_sum]
  have ht : ad L K (R.z i) *ᵥ (e *ᵥ (y - ∑ j, R.π j *ᵥ y)) = 0 := by
    have hT' := proj_mulVec_mem_torus R hT (R.dec y).1
    rw [PureShimura2.L.ad_mul_vec_antisymm, ((R.norm_charpoly_root_le _ hT').2 i).1, h _ (R.dec y).1, zero_smul, neg_zero]
  rw [ht, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := proj_mem_span_root R j y
  rw [hc, mulVec_smul, mulVec_smul]
  rcases idem_rootVec_fixed_or_zero R he hT j with hj | hj
  · rw [hj, hz j hj, smul_zero]
  · rw [hj, mulVec_zero, smul_zero]

end SectionC

section SectionD
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem no_infinite_weight_string {H : SquareMatrix N K} (a : K) (w : ℕ → Vec2 N K) (hw : ∀ j, w j ≠ 0) (hH : ∀ j : ℕ, H *ᵥ w j = (a + 2 * j) • w j) :
    False := by
  have hli : LinearIndependent K w := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' H) (fun j : ℕ => a + 2 * j) ?_ w fun j => ?_
    · intro i j hij
      have : (2 : K) * i = 2 * j := by simpa using hij
      exact_mod_cast (mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, hH]), hw j⟩
  have := hli.finite
  exact not_finite ℕ

theorem lowest_weight_contradiction {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    {u : Vec2 N K} (hu : u ≠ 0) (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0)
    (hl : ∀ j : ℕ, ((j : K) + 1) * (lam + j) ≠ 0) : False := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHE
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  let w : ℕ → Vec2 N K := fun j => (E ^ j) *ᵥ u
  have hPowSucc2 : ∀ j, w (j + 1) = E *ᵥ w j := fun j => by
    simp only [w]; rw [pow_succ', ← mulVec_mulVec]
  have hHEigen : ∀ j : ℕ, H *ᵥ w j = (lam + 2 * j) • w j := by
    intro j
    induction j with
    | zero => simpa [w] using hH
    | succ j ih =>
      rw [hPowSucc2, B, ih, mulVec_smul, ← add_smul]
      congr 1; push_cast; ring
  have hFCommute : ∀ j : ℕ, F *ᵥ w (j + 1) = (-(((j : K) + 1) * (lam + j))) • w j := by
    intro j
    induction j with
    | zero =>
      rw [hPowSucc2]
      have := A (w 0)
      simp only [w, pow_zero, one_mulVec] at this ⊢
      rw [hF, mulVec_zero] at this
      rw [hH] at this
      have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
      rw [h2]; simp
    | succ j ih =>
      rw [hPowSucc2 (j + 1)]
      have := A (w (j + 1))
      rw [ih, mulVec_smul, ← hPowSucc2 j, hHEigen] at this
      have h2 : F *ᵥ (E *ᵥ w (j + 1)) = (-(((j : K) + 1) * (lam + j))) • w (j + 1) - (lam + 2 * ((j + 1 : ℕ) : K)) • w (j + 1) := by
        rw [this]; abel
      rw [h2, ← sub_smul]
      congr 1
      push_cast; ring
  have hnz : ∀ j, w j ≠ 0 := by
    intro j
    induction j with
    | zero => simpa [w] using hu
    | succ j ih =>
      intro h0
      have := hFCommute j
      rw [h0, mulVec_zero] at this
      exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (hl j)))
  exact no_infinite_weight_string lam w hnz hHEigen

theorem sl2_weight_le_one {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : Vec2 N K} (hvNe5 : v ≠ 0) (m : ℤ) (hWitness : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : m ≤ 1 := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHE
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  have C : ∀ x, H *ᵥ (F *ᵥ x) = F *ᵥ (H *ᵥ x) + (-2 : K) • (F *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hhf
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  by_contra hm
  push_neg at hm
  have hNeZero : ∀ (k : ℤ), 1 ≤ k → ∀ j : ℕ, ((j : K) + 1) * ((k : K) + j) ≠ 0 := by
    intro k hk j
    have e1 : ((j : K) + 1) * ((k : K) + j) = (((j + 1 : ℤ) * (k + j) : ℤ) : K) := by push_cast; ring
    rw [e1, Int.cast_ne_zero]
    have : (0 : ℤ) < (j + 1) * (k + j) := by apply mul_pos <;> omega
    exact this.ne'
  have hHF : H *ᵥ (F *ᵥ v) = ((m - 2 : ℤ) : K) • (F *ᵥ v) := by
    rw [C, hWitness, mulVec_smul, ← add_smul]; congr 1; push_cast; ring
  by_cases hu : F *ᵥ v = 0
  · exact lowest_weight_contradiction hef hHE hvNe5 (m : K) hWitness hu (hNeZero m (by omega))
  by_cases hThreeLe9 : 3 ≤ m
  · exact lowest_weight_contradiction hef hHE hu _ hHF h2 (hNeZero (m - 2) (by omega))
  have hMTwo : m = 2 := by omega
  subst hMTwo
  have hHFZero : H *ᵥ (F *ᵥ v) = 0 := by rw [hHF]; all_goals norm_num
  have hFEFZero : F *ᵥ (E *ᵥ (F *ᵥ v)) = 0 := by
    have := A (F *ᵥ v)
    rw [h2, mulVec_zero, hHFZero, add_zero] at this
    exact this.symm
  have hHEF : H *ᵥ (E *ᵥ (F *ᵥ v)) = ((2 : ℤ) : K) • (E *ᵥ (F *ᵥ v)) := by
    rw [B, hHFZero, mulVec_zero, zero_add]; all_goals norm_num
  have hEFZero : E *ᵥ (F *ᵥ v) = 0 := by
    by_contra hNonzero
    exact lowest_weight_contradiction hef hHE hNonzero _ hHEF hFEFZero (hNeZero 2 (by norm_num))
  have hFCommute : F *ᵥ (E *ᵥ v) = (-2 : K) • v := by
    have := A v
    rw [hEFZero, hWitness] at this
    have h' : F *ᵥ (E *ᵥ v) = -(((2 : ℤ) : K) • v) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h']; all_goals norm_num
  have hHEigen : H *ᵥ (E *ᵥ v) = (4 : K) • (E *ᵥ v) := by
    rw [B, hWitness, mulVec_smul, ← add_smul]; all_goals norm_num
  have hEFE : E *ᵥ (F *ᵥ (E *ᵥ v)) = (4 : K) • (E *ᵥ v) := by rw [A, h1, mulVec_zero, zero_add, hHEigen]
  have hHFE : H *ᵥ (F *ᵥ (E *ᵥ v)) = (2 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [C, hHEigen, mulVec_smul, ← add_smul]; all_goals norm_num
  have hEFFE : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = (6 : K) • (F *ᵥ (E *ᵥ v)) := by
    rw [A, hEFE, mulVec_smul, hHFE, ← add_smul]; all_goals norm_num
  have h0 : E *ᵥ (F *ᵥ (F *ᵥ (E *ᵥ v))) = 0 := by
    rw [hFCommute, mulVec_smul, mulVec_smul, hEFZero, smul_zero]
  rw [h0, hFCommute, smul_smul] at hEFFE
  have := (smul_eq_zero.1 hEFFE.symm).resolve_right hvNe5
  norm_num at this

theorem sl2_abs_weight_le_one {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : Vec2 N K} (hvNe5 : v ≠ 0) (m : ℤ) (hWitness : H *ᵥ v = (m : K) • v)
    (h1 : E *ᵥ (E *ᵥ v) = 0) (h2 : F *ᵥ (F *ᵥ v) = 0) : |m| ≤ 1 := by
  have a1 := sl2_weight_le_one hef hHE hhf hvNe5 m hWitness h1 h2
  have a2 := sl2_weight_le_one (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hHE, neg_smul])
    hvNe5 (-m) (by rw [neg_mulVec, hWitness]; push_cast; rw [neg_smul]) h2 h1
  rw [abs_le]; constructor <;> omega

end SectionD

section SectionE
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)} (R : RootDecomposition L T)

theorem abs_cartan_entry_le_one {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hBoxRow : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) (h1 : j ≠ i) (h2 : j ≠ R.conjIndex2 i) : |R.A i j| ≤ 1 := by
  obtain ⟨t1, t2, hEstimate13⟩ := sl2_triple_root_commutators R i
  have hng := idem_fix_negRoot R he hComm3 hT hi
  refine sl2_abs_weight_le_one t1 t2 hEstimate13 (rootVec_ne_zero R j) (R.A i j) ?_ (hBoxRow i j hi h1 h2) (hBoxRow (R.conjIndex2 i) j hng ?_ ?_)
  · rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 j).1, root_eval_coroot]
  · exact h2
  · rw [negRoot_involutive]; exact h1

theorem cartan_neg_root_eq (i : Fin R.m) : R.A i (R.conjIndex2 i) = -2 := by
  have h := root_eval_coroot R i (R.conjIndex2 i)
  rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).2, root_eval_own_coroot] at h
  exact_mod_cast h.symm

theorem cartan_diag_eq_two2 (i : Fin R.m) : R.A i i = 2 := (R.co i).2.1

theorem coroot_spectrum_bound_two {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hBoxRow : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) : residualTerm2 L 2 (R.c i) := by
  have hA : ∀ j, R.A i j ∈ Set.Icc (-(2 : ℕ) : ℤ) (2 : ℕ) := by
    intro j
    by_cases h1 : j = i
    · subst h1; rw [cartan_diag_eq_two2]; norm_num
    by_cases h2 : j = R.conjIndex2 i
    · subst h2; rw [cartan_neg_root_eq]; norm_num
    have := abs_cartan_entry_le_one R he hComm3 hT hBoxRow hi j h1 h2
    rw [abs_le] at this
    constructor <;> push_cast <;> omega
  rw [residualTerm2, eq_top_iff]
  intro y _
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · refine Submodule.mem_iSup_of_mem (0 : ℤ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, (R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).1 _ (R.dec y).1]
    simp
  · refine Submodule.mem_iSup_of_mem (R.A i j) (Submodule.mem_iSup_of_mem (hA j) ?_)
    rw [wt, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    obtain ⟨c, hc⟩ := proj_mem_span_root R j y
    rw [hc, mulVec_smul, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 j).1, root_eval_coroot, smul_comm]

end SectionE

section SectionF
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K]

theorem eq_zero_of_fixed_killed {e : SquareMatrix n K} {e' : SquareMatrix n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : productCoeff L L' e e' ψ) :
    ∀ a, e *ᵥ a = a → ψ *ᵥ a = 0 → a = 0 := by
  obtain ⟨⟨he, -, hComm3, -, hProj10⟩, ⟨-, -, -, ⟨a', ha'⟩, -⟩, hpe, hr, hpa⟩ := hp
  let V : Submodule K (Vec2 n K) := LinearMap.ker ψ.mulVecLin ⊓ LinearMap.range e.mulVecLin
  have hV : V ≤ LinearMap.range e.mulVecLin := inf_le_right
  have hinv : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hy1, ⟨y', hy'⟩⟩ := hy
    have hPsiY : ψ *ᵥ y = 0 := hy1
    have hEy : e *ᵥ y' = y := hy'
    have hIdem12 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine ⟨?_, ⟨ad L K (e *ᵥ a) *ᵥ y', ?_⟩⟩
    · show ψ *ᵥ (ad L K (e *ᵥ a) *ᵥ y) = 0
      rw [mulVec_mulVec, hpa, ← mulVec_mulVec, hPsiY, mulVec_zero]
    · show e *ᵥ (ad L K (e *ᵥ a) *ᵥ y') = ad L K (e *ᵥ a) *ᵥ y
      rw [← mulVec_comm_of_commute2 (hComm3 _ hIdem12), hEy]
  rcases hProj10 V hV hinv with h0 | h1
  · intro a ha haFix
    have : a ∈ V := ⟨haFix, ⟨a, ha⟩⟩
    rw [h0] at this
    exact (Submodule.mem_bot K).1 this
  · exfalso
    have hψ : ψ = 0 := by
      refine rect_matrix_ext_mulVec fun y => ?_
      have : e *ᵥ y ∈ V := by rw [h1]; exact ⟨y, rfl⟩
      have h2 : ψ *ᵥ (e *ᵥ y) = 0 := this.1
      rw [← hpe, ← mulVec_mulVec, h2, zero_mulVec]
    have hEPrimeZero : e' = 0 := by
      refine rect_matrix_ext_mulVec fun y => ?_
      have : e' *ᵥ y ∈ LinearMap.range e'.mulVecLin := ⟨y, rfl⟩
      rw [← hr, hψ] at this
      obtain ⟨x, hx⟩ := this
      have hx' : (0 : Matrix (Fin n') (Fin n) K) *ᵥ x = e' *ᵥ y := hx
      rw [zero_mulVec] at hx'
      rw [← hx', zero_mulVec]
    apply ha'
    rw [hEPrimeZero, zero_mulVec, PureShimura2.L.ad_zero, zero_mul]

end SectionF

section SectionG
variable {K : Type} [Field K] [CharZero K] {N : ℕ}

theorem raise_shifts_weight {H E : SquareMatrix N K} (hHE : H * E - E * H = (2 : K) • E) {v : Vec2 N K} {μ : K} (hWitness : H *ᵥ v = μ • v) :
    ∀ j : ℕ, H *ᵥ ((E ^ j) *ᵥ v) = (μ + 2 * j) • ((E ^ j) *ᵥ v) := by
  have B : ∀ x, H *ᵥ (E *ᵥ x) = E *ᵥ (H *ᵥ x) + (2 : K) • (E *ᵥ x) := fun x => by
    have := congrArg (fun M => M *ᵥ x) hHE
    simp only [sub_mulVec, ← mulVec_mulVec, smul_mulVec3] at this
    exact sub_eq_iff_eq_add'.1 this
  intro j
  induction j with
  | zero => simpa using hWitness
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, B, ih, mulVec_smul, ← add_smul]
    congr 1; push_cast; ring

theorem lower_raise_formula {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    {u : Vec2 N K} (lam : K) (hH : H *ᵥ u = lam • u) (hF : F *ᵥ u = 0) :
    ∀ j : ℕ, F *ᵥ ((E ^ (j + 1)) *ᵥ u) = (-(((j : K) + 1) * (lam + j))) • ((E ^ j) *ᵥ u) := by
  have A : ∀ x, E *ᵥ (F *ᵥ x) = F *ᵥ (E *ᵥ x) + H *ᵥ x := fun x => by
    have := congrArg (fun M => M *ᵥ x) hef
    simp only [sub_mulVec, ← mulVec_mulVec] at this
    exact sub_eq_iff_eq_add'.1 this
  have hHEigen := raise_shifts_weight hHE hH
  have hPowSucc2 : ∀ j : ℕ, (E ^ (j + 1)) *ᵥ u = E *ᵥ ((E ^ j) *ᵥ u) := fun j => by rw [pow_succ', ← mulVec_mulVec]
  intro j
  induction j with
  | zero =>
    rw [hPowSucc2]
    have := A u
    simp only [pow_zero, one_mulVec] at this ⊢
    rw [hF, mulVec_zero, hH] at this
    have h2 : F *ᵥ (E *ᵥ u) = -(lam • u) := by rw [eq_neg_iff_add_eq_zero, ← this]
    rw [h2]; simp
  | succ j ih =>
    rw [hPowSucc2 (j + 1)]
    have := A ((E ^ (j + 1)) *ᵥ u)
    rw [ih, mulVec_smul, ← hPowSucc2 j, hHEigen] at this
    have h2 : F *ᵥ (E *ᵥ ((E ^ (j + 1)) *ᵥ u)) = (-(((j : K) + 1) * (lam + j))) • ((E ^ (j + 1)) *ᵥ u) -
        (lam + 2 * ((j + 1 : ℕ) : K)) • ((E ^ (j + 1)) *ᵥ u) := by
      rw [this]; abel
    rw [h2, ← sub_smul]
    congr 1
    push_cast; ring

theorem exists_highest_weight_vec {H E : SquareMatrix N K} (hHE : H * E - E * H = (2 : K) • E) {v : Vec2 N K} (hvNe5 : v ≠ 0) (μ : K)
    (hWitness : H *ᵥ v = μ • v) : ∃ k : ℕ, (E ^ k) *ᵥ v ≠ 0 ∧ E *ᵥ ((E ^ k) *ᵥ v) = 0 := by
  classical
  have hex : ∃ j, (E ^ j) *ᵥ v = 0 := by
    by_contra h
    push_neg at h
    exact no_infinite_weight_string μ (fun j => (E ^ j) *ᵥ v) h (raise_shifts_weight hHE hWitness)
  have hj0 : (E ^ Nat.find hex) *ᵥ v = 0 := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mulVec] at hj0
    exact hvNe5 hj0
  refine ⟨Nat.find hex - 1, Nat.find_min hex (by omega), ?_⟩
  rw [mulVec_mulVec, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact hj0

theorem sl2_weight_integral_le {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : Vec2 N K} (hvNe5 : v ≠ 0) (μ : K) (hWitness : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ k + 1 ≤ N := by
  obtain ⟨k, hk2, hPowZero⟩ := exists_highest_weight_vec hHE hvNe5 μ hWitness
  have hHEigen : H *ᵥ ((E ^ k) *ᵥ v) = (μ + 2 * k) • ((E ^ k) *ᵥ v) := raise_shifts_weight hHE hWitness k
  have hFE : F * E - E * F = -H := by rw [← hef]; abel
  have hNegHComm : (-H) * F - F * (-H) = (2 : K) • F := by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg]
  have hNegHEigen : (-H) *ᵥ ((E ^ k) *ᵥ v) = (-(μ + 2 * k)) • ((E ^ k) *ᵥ v) := by rw [neg_mulVec, hHEigen, neg_smul]
  have c2 := lower_raise_formula hFE hNegHComm (-(μ + 2 * k)) hNegHEigen hPowZero
  obtain ⟨J, hJ, hJ1⟩ := exists_highest_weight_vec hNegHComm hk2 _ hNegHEigen
  have hFPowZero : (F ^ (J + 1)) *ᵥ ((E ^ k) *ᵥ v) = 0 := by rw [pow_succ', ← mulVec_mulVec]; exact hJ1
  have hc := c2 J
  rw [hFPowZero, mulVec_zero] at hc
  have hRootEq : ((J : K) + 1) * (-(μ + 2 * k) + J) = 0 := by
    have := (smul_eq_zero.1 hc.symm).resolve_right hJ
    linear_combination -this
  have hJSuccNe : (J : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero J
  have hμ : μ = (J : K) - 2 * k := by
    have := (mul_eq_zero.1 hRootEq).resolve_left hJSuccNe
    linear_combination -this
  have hnz : ∀ j : Fin (J + 1), (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v) ≠ 0 := by
    intro j h0
    apply hJ
    have hj : (j : ℕ) ≤ J := Nat.lt_succ_iff.1 j.2
    rw [show J = (J - j) + j by omega, pow_add, ← mulVec_mulVec, h0, mulVec_zero]
  have hli : LinearIndependent K (fun j : Fin (J + 1) => (F ^ (j : ℕ)) *ᵥ ((E ^ k) *ᵥ v)) := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (-H))
      (fun j : Fin (J + 1) => -(μ + 2 * k) + 2 * (j : ℕ)) ?_ _ fun j => ?_
    · intro i j hij
      have : (2 : K) * (i : ℕ) = 2 * (j : ℕ) := by simpa using hij
      have := mul_right_injective₀ (two_ne_zero : (2 : K) ≠ 0) this
      exact Fin.ext (by exact_mod_cast this)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply, raise_shifts_weight hNegHComm hNegHEigen]), hnz j⟩
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
  refine ⟨(J : ℤ) - 2 * k, by rw [hμ]; push_cast; ring, by omega⟩

theorem sl2_abs_weight_integral_le {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) {v : Vec2 N K} (hvNe5 : v ≠ 0) (μ : K) (hWitness : H *ᵥ v = μ • v) :
    ∃ k : ℤ, μ = k ∧ |k| + 1 ≤ N := by
  obtain ⟨k, hk, hPowZero⟩ := sl2_weight_integral_le hef hHE hhf hvNe5 μ hWitness
  obtain ⟨k', hk', hKSpec⟩ := sl2_weight_integral_le (H := -H) (E := F) (F := E) (by rw [← hef]; abel)
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hhf, neg_smul, neg_neg])
    (by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, hHE, neg_smul])
    hvNe5 (-μ) (by rw [neg_mulVec, hWitness, neg_smul])
  have : k' = -k := by
    have : ((k' : ℤ) : K) = ((-k : ℤ) : K) := by push_cast; rw [← hk', hk]
    exact_mod_cast this
  refine ⟨k, hk, ?_⟩
  rcases abs_cases k with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega

theorem multiset_nat_sum_bound {F : Type} [Field F] [CharZero F] (D : ℕ) (s : Multiset F) (h : ∀ ρ ∈ s, ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, s.sum = q ∧ q ≤ Multiset.card s * D ∧ ((4 : F) ∈ s → 4 ≤ q) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨q, hq, hDegree23, hq4⟩ := ih fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)
    obtain ⟨t, ht2, rfl⟩ := h a (by simp)
    refine ⟨t + q, by rw [Multiset.sum_cons, hq]; push_cast; ring, ?_, ?_⟩
    · rw [Multiset.card_cons]
      calc t + q ≤ D + Multiset.card s * D := Nat.add_le_add ht2 hDegree23
        _ = (Multiset.card s + 1) * D := by ring
    · intro h4
      rcases Multiset.mem_cons.1 h4 with h4 | h4
      · have : t = 4 := by exact_mod_cast h4.symm
        omega
      · have := hq4 h4
        omega

theorem map_mulVec_comp6 {F : Type} [Field F] (f : K →+* F) {M : ℕ} (S : SquareMatrix M K) (v : Vec2 M K) :
    S.map f *ᵥ (f ∘ v) = f ∘ (S *ᵥ v) := by
  funext i; simp [mulVec, dotProduct, map_sum]

theorem trace_nat_bound_of_eigen (S : SquareMatrix N K) (D : ℕ)
    (hS : ∀ (ρ : AlgebraicClosure K) (v : Vec2 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ D ∧ ρ = t) :
    ∃ q : ℕ, S.trace = q ∧ q ≤ N * D ∧ ((∃ v : Vec2 N K, v ≠ 0 ∧ S *ᵥ v = (4 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hEigenvec : ∀ ρ : AlgebraicClosure K, S'.charpoly.IsRoot ρ → ∃ v, v ≠ 0 ∧ S' *ᵥ v = ρ • v := by
    intro ρ hρ
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hρ
    obtain ⟨v, hvNe5, hWitness⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hρ
    refine ⟨v, hvNe5, ?_⟩
    rw [sub_mulVec, sub_eq_zero] at hWitness
    rw [← hWitness]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  have hRootsNat : ∀ ρ ∈ S'.charpoly.roots, ∃ t : ℕ, t ≤ D ∧ ρ = t := by
    intro ρ hρ
    obtain ⟨v, hvNe5, hWitness⟩ := hEigenvec ρ ((Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero).1 hρ)
    exact hS ρ v hvNe5 hWitness
  obtain ⟨q, hq, hDegree23, hq4⟩ := multiset_nat_sum_bound D _ hRootsNat
  have hcard : Multiset.card S'.charpoly.roots = N := by
    rw [Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hTrace : f S.trace = q := by
    rw [← hq, ← Matrix.trace_eq_sum_roots_charpoly]
    simp [S', Matrix.trace, map_sum]
  refine ⟨q, f.injective (by rw [hTrace, map_natCast]), by rw [← hcard]; exact hDegree23, ?_⟩
  rintro ⟨v, hvNe5, hWitness⟩
  apply hq4
  have hv' : S' *ᵥ (f ∘ v) = (4 : AlgebraicClosure K) • (f ∘ v) := by
    rw [map_mulVec_comp6, hWitness]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_ofNat]
  have hNonzero : f ∘ v ≠ 0 := by
    intro h
    apply hvNe5
    funext i
    have := congrFun h i
    simpa using this
  rw [Polynomial.mem_roots (Matrix.charpoly_monic S').ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly]
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨f ∘ v, hNonzero, ?_⟩
  rw [sub_mulVec, hv', sub_eq_zero]
  ext i
  simp [Matrix.scalar_apply, mulVec_diagonal]

theorem map_commutator_smul {F : Type} [Field F] (f : K →+* F) {A B C : SquareMatrix N K} (c : K) (h : A * B - B * A = c • C) :
    A.map f * B.map f - B.map f * A.map f = f c • C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply, Matrix.smul_apply] using this

theorem map_commutator {F : Type} [Field F] (f : K →+* F) {A B C : SquareMatrix N K} (h : A * B - B * A = C) :
    A.map f * B.map f - B.map f * A.map f = C.map f := by
  ext i j
  have := congrArg (fun M => f (M i j)) h
  simpa [Matrix.mul_apply, map_sum, Matrix.sub_apply] using this

theorem trace_sq_h_bound {H E F : SquareMatrix N K} (hef : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E)
    (hhf : H * F - F * H = (-2 : K) • F) :
    ∃ q : ℕ, (H * H).trace = q ∧ q ≤ N ^ 3 ∧ ((∃ v : Vec2 N K, v ≠ 0 ∧ H *ᵥ v = (2 : K) • v) → 4 ≤ q) := by
  classical
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  set f := algebraMap K (AlgebraicClosure K)
  have t1 := map_commutator f hef
  have t2 := map_commutator_smul f 2 hHE
  have hEstimate13 := map_commutator_smul f (-2) hhf
  rw [map_ofNat] at t2
  rw [map_neg, map_ofNat] at hEstimate13
  obtain ⟨q, hq, hDegree23, hq4⟩ := trace_nat_bound_of_eigen (H * H) (N ^ 2) fun ρ v hvNe5 hWitness => by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq ρ (n := 2) (by norm_num)
    rw [Matrix.map_mul, ← mulVec_mulVec] at hWitness
    set mappedH := H.map f
    have key : ∃ μ : AlgebraicClosure K, (μ = σ ∨ μ = -σ) ∧ ∃ w, w ≠ 0 ∧ mappedH *ᵥ w = μ • w := by
      by_cases hw : mappedH *ᵥ v + σ • v = 0
      · refine ⟨-σ, Or.inr rfl, v, hvNe5, ?_⟩
        rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hw
      · refine ⟨σ, Or.inl rfl, _, hw, ?_⟩
        rw [mulVec_add, mulVec_smul, hWitness, ← hσ, smul_add, smul_smul, pow_two, add_comm]
    obtain ⟨μ, hμ, w, hw0, hw⟩ := key
    obtain ⟨k, hk, hPowZero⟩ := sl2_abs_weight_integral_le t1 t2 hEstimate13 hw0 μ hw
    refine ⟨k.natAbs ^ 2, ?_, ?_⟩
    · have h0 : (k.natAbs : ℤ) + 1 ≤ N := by rw [Int.natCast_natAbs]; exact hPowZero
      have : k.natAbs + 1 ≤ N := by exact_mod_cast h0
      calc k.natAbs ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = N ^ 2 := rfl
    · rw [← hσ]
      have : σ ^ 2 = μ ^ 2 := by rcases hμ with h | h <;> rw [h]; ring
      rw [this, hk]
      have h1 : ((k.natAbs : ℕ) : AlgebraicClosure K) = ((|k| : ℤ) : AlgebraicClosure K) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs]
      rw [Nat.cast_pow, h1, ← Int.cast_pow, ← Int.cast_pow, sq_abs]
  refine ⟨q, hq, by calc q ≤ N * N ^ 2 := hDegree23
      _ = N ^ 3 := by ring, ?_⟩
  rintro ⟨v, hvNe5, hWitness⟩
  exact hq4 ⟨v, hvNe5, by rw [← mulVec_mulVec, hWitness, mulVec_smul, hWitness, smul_smul]; norm_num⟩

end SectionG

section SectionH
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K]

def pulledKillingForm (L' : LieLattice2 n') (ψ : Matrix (Fin n') (Fin n) K) (a b : Vec2 n K) : K :=
  (ψ *ᵥ a) ⬝ᵥ killingMatrix2 L' K *ᵥ (ψ *ᵥ b)
def restrictedTraceForm (L : LieLattice2 n) (e : SquareMatrix n K) (a b : Vec2 n K) : K := (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace
def formDifference (L : LieLattice2 n) (L' : LieLattice2 n') (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : Vec2 n K) : K :=
  (q : K) * pulledKillingForm L' ψ a b - (q' : K) * restrictedTraceForm L e a b

def formDifferenceLeft (L : LieLattice2 n) (L' : LieLattice2 n') (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (b : Vec2 n K) :
    Vec2 n K →ₗ[K] K where
  toFun a := formDifference L L' e ψ q q' a b
  map_add' x y := by
    simp only [formDifference, pulledKillingForm, restrictedTraceForm, mulVec_add, add_dotProduct, PureShimura2.L.ad_add, add_mul, Matrix.trace_add]
    ring
  map_smul' c x := by
    simp only [formDifference, pulledKillingForm, restrictedTraceForm, mulVec_smul, smul_dotProduct, PureShimura2.L.ad_smul, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem formDifferenceLeft_apply (e : SquareMatrix n K) (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a b : Vec2 n K) :
    formDifferenceLeft L L' e ψ q q' b a = formDifference L L' e ψ q q' a b := rfl

theorem formDifference_ad_invariant {e : SquareMatrix n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e)
    (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hpa : ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ) (q q' : ℕ) (x y b : Vec2 n K) :
    formDifference L L' e ψ q q' (ad L K (e *ᵥ x) *ᵥ y) b = -formDifference L L' e ψ q q' y (ad L K (e *ᵥ x) *ᵥ b) := by
  have h1 : ∀ z, ψ *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L' K (ψ *ᵥ x) *ᵥ (ψ *ᵥ z) := fun z => by
    rw [mulVec_mulVec, hpa, ← mulVec_mulVec]
  have hex : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have hX := hComm3 _ hex
  have h2 : ∀ z, e *ᵥ (ad L K (e *ᵥ x) *ᵥ z) = ad L K (e *ᵥ x) *ᵥ (e *ᵥ z) := fun z => (mulVec_comm_of_commute2 hX z).symm
  have hInvariantForm : pulledKillingForm L' ψ (ad L K (e *ᵥ x) *ᵥ y) b = -pulledKillingForm L' ψ y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [pulledKillingForm]
    rw [h1, h1, PureShimura2.L.killing_ad_mulVec_left]
  have hInvariantE : restrictedTraceForm L e (ad L K (e *ᵥ x) *ᵥ y) b = -restrictedTraceForm L e y (ad L K (e *ᵥ x) *ᵥ b) := by
    simp only [restrictedTraceForm]
    rw [h2, h2, PureShimura2.L.ad_bracket_eq_commutator, PureShimura2.L.ad_bracket_eq_commutator]
    set X := ad L K (e *ᵥ x)
    set Y := ad L K (e *ᵥ y)
    set Z := ad L K (e *ᵥ b)
    have key : (Y * (Z * (X * e))).trace = (X * (Y * (Z * e))).trace := by
      rw [hX, ← mul_assoc Z e X, ← mul_assoc Y (Z * e) X, Matrix.trace_mul_comm]
    simp only [sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [key]; ring
  simp only [formDifference]
  rw [hInvariantForm, hInvariantE]; ring

theorem formDifference_symm {e : SquareMatrix n K} (ψ : Matrix (Fin n') (Fin n) K) (he : e * e = e)
    (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a) (q q' : ℕ) (a b : Vec2 n K) :
    formDifference L L' e ψ q q' a b = formDifference L L' e ψ q q' b a := by
  have hA := hComm3 _ (show e *ᵥ (e *ᵥ a) = e *ᵥ a by rw [mulVec_mulVec, he])
  have s2 : restrictedTraceForm L e a b = restrictedTraceForm L e b a := by
    simp only [restrictedTraceForm]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, ← hA, ← mul_assoc]
  have s1 : pulledKillingForm L' ψ a b = pulledKillingForm L' ψ b a := PureShimura2.L.killing_symm _ _
  simp only [formDifference]; rw [s1, s2]

theorem formDifference_proj_left {e : SquareMatrix n K} {ψ : Matrix (Fin n') (Fin n) K} (he : e * e = e) (hpe : ψ * e = ψ) (q q' : ℕ)
    (a b : Vec2 n K) : formDifference L L' e ψ q q' (e *ᵥ a) b = formDifference L L' e ψ q q' a b := by
  have h1 : ψ *ᵥ (e *ᵥ a) = ψ *ᵥ a := by rw [mulVec_mulVec, hpe]
  have h2 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
  simp only [formDifference, pulledKillingForm, restrictedTraceForm]
  rw [h1, h2]

theorem formDifference_zero_right {e : SquareMatrix n K} (ψ : Matrix (Fin n') (Fin n) K) (q q' : ℕ) (a : Vec2 n K) :
    formDifference L L' e ψ q q' a 0 = 0 := by
  simp [formDifference, pulledKillingForm, restrictedTraceForm, PureShimura2.L.ad_zero]

theorem cubic_poly_mulVec {N : ℕ} (S : SquareMatrix N K) (x w : Vec2 N K) (a : K) (h1 : S *ᵥ x = a • w) (h2 : S *ᵥ w = a • w) :
    (S * S * S - (5 : K) • (S * S) + (4 : K) • S) *ᵥ x = (a * (a * a) - 5 * (a * a) + 4 * a) • w := by
  have e1 : S *ᵥ (S *ᵥ x) = (a * a) • w := by rw [h1, mulVec_smul, h2, smul_smul]
  have e2 : S *ᵥ (S *ᵥ (S *ᵥ x)) = (a * (a * a)) • w := by rw [e1, mulVec_smul, h2, smul_smul, mul_assoc]
  simp only [add_mulVec, sub_mulVec, smul_mulVec3, ← mulVec_mulVec]
  rw [e2, e1, h1]
  simp only [smul_smul, add_smul, sub_smul]

theorem eigen_nat_le_four_of_cubic {N : ℕ} (S : SquareMatrix N K) (hP : S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0) :
    ∀ (ρ : AlgebraicClosure K) (v : Vec2 N (AlgebraicClosure K)), v ≠ 0 →
      S.map (algebraMap K (AlgebraicClosure K)) *ᵥ v = ρ • v → ∃ t : ℕ, t ≤ 4 ∧ ρ = t := by
  intro ρ v hvNe5 hWitness
  set f := algebraMap K (AlgebraicClosure K)
  set S' := S.map f
  have hP' : S' * S' * S' - (5 : AlgebraicClosure K) • (S' * S') + (4 : AlgebraicClosure K) • S' = 0 := by
    ext i j
    have := congrArg (fun M => f (M i j)) hP
    simpa [S', Matrix.mul_apply, map_sum, Finset.sum_mul, Finset.mul_sum, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, map_ofNat] using this
  have := cubic_poly_mulVec S' v v ρ hWitness hWitness
  rw [hP', zero_mulVec] at this
  have hr := (smul_eq_zero.1 this.symm).resolve_right hvNe5
  have h3 : ρ * ((ρ - 1) * (ρ - 4)) = 0 := by linear_combination hr
  rcases mul_eq_zero.1 h3 with h | h
  · exact ⟨0, by norm_num, by simp [h]⟩
  rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, by norm_num, by simp [sub_eq_zero.1 h]⟩
  · exact ⟨4, le_refl _, by simp [sub_eq_zero.1 h]⟩

end SectionH

section SectionI
variable {n n' : ℕ} {L : LieLattice2 n} {L' : LieLattice2 n'} {K : Type} [Field K] [CharZero K] {T : Submodule K (Vec2 n K)}
  (R : RootDecomposition L T)

theorem cartan_entry_bounds {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hBoxRow : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) (j : Fin R.m) : -2 ≤ R.A i j ∧ R.A i j ≤ 2 := by
  by_cases h1 : j = i
  · subst h1; rw [cartan_diag_eq_two2]; norm_num
  by_cases h2 : j = R.conjIndex2 i
  · subst h2; rw [cartan_neg_root_eq]; norm_num
  have := abs_cartan_entry_le_one R he hComm3 hT hBoxRow hi j h1 h2
  rw [abs_le] at this
  constructor <;> omega

theorem exists_fixed_rootVec {e : SquareMatrix n K} (he : e * e = e) (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hnab : ∃ a, ad L K (e *ᵥ a) * e ≠ 0) : ∃ i, e *ᵥ R.z i = R.z i := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha⟩ := hnab
  apply ha
  have hy : ∀ y, e *ᵥ y ∈ T := by
    intro y
    have hd : e *ᵥ y = e *ᵥ (y - ∑ j, R.π j *ᵥ y) + ∑ j, e *ᵥ (R.π j *ᵥ y) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd]
    refine Submodule.add_mem _ (proj_mulVec_mem_torus R hT (R.dec y).1) (Submodule.sum_mem _ fun j _ => ?_)
    obtain ⟨c, hc⟩ := proj_mem_span_root R j y
    rw [hc, mulVec_smul, (idem_rootVec_fixed_or_zero R he hT j).resolve_left (h j), smul_zero]
    exact Submodule.zero_mem _
  refine matrix_ext_mulVec2 fun y => ?_
  rw [← mulVec_mulVec, zero_mulVec]
  exact (R.norm_charpoly_root_le _ (hy a)).1 _ (hy y)

theorem coroot_ad_cubic_relation {e : SquareMatrix n K} (he : e * e = e) (hComm3 : ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a)
    (hT : ∀ s ∈ T, ad L K s * e = e * ad L K s)
    (hBoxRow : ∀ i j, e *ᵥ R.z i = R.z i → j ≠ i → j ≠ R.conjIndex2 i → ad L K (R.z i) *ᵥ ad L K (R.z i) *ᵥ R.z j = 0)
    {i : Fin R.m} (hi : e *ᵥ R.z i = R.z i) :
    let S := ad L K (R.c i) * ad L K (R.c i) * e
    S * S * S - (5 : K) • (S * S) + (4 : K) • S = 0 := by
  intro S
  have hS : ∀ x, S *ᵥ x = ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ (e *ᵥ x)) := fun x => by
    simp only [S, ← mulVec_mulVec]
  have hSFix : ∀ x, S *ᵥ (e *ᵥ x) = S *ᵥ x := fun x => by
    rw [hS, hS]
    have h2 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
    rw [h2]
  refine matrix_ext_mulVec2 fun y => ?_
  rw [zero_mulVec]
  have hy : y = (y - ∑ j, R.π j *ᵥ y) + ∑ j, R.π j *ᵥ y := by abel
  rw [hy, mulVec_add, mulVec_sum]
  have ht : S *ᵥ (y - ∑ j, R.π j *ᵥ y) = (0 : K) • (y - ∑ j, R.π j *ᵥ y) := by
    rw [hS, (R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).1 _ (proj_mulVec_mem_torus R hT (R.dec y).1), mulVec_zero, zero_smul]
  rw [cubic_poly_mulVec S _ _ 0 ht ht]
  simp only [mul_zero, sub_zero, add_zero, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨c, hc⟩ := proj_mem_span_root R j y
  rw [hc, mulVec_smul]
  have hAdSq : ad L K (R.c i) *ᵥ (ad L K (R.c i) *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • R.z j := by
    rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 j).1, mulVec_smul, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 j).1, smul_smul, root_eval_coroot]
  have h1 : S *ᵥ R.z j = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by
    rw [hS]
    rcases idem_rootVec_fixed_or_zero R he hT j with hj | hj
    · rw [hj, hAdSq]
    · rw [hj, mulVec_zero, mulVec_zero, smul_zero]
  have h2 : S *ᵥ (e *ᵥ R.z j) = ((R.A i j : K) * R.A i j) • (e *ᵥ R.z j) := by rw [hSFix, h1]
  rw [cubic_poly_mulVec S _ _ _ h1 h2]
  obtain ⟨hScaledLe, hTagCapacity⟩ := cartan_entry_bounds R he hComm3 hT hBoxRow hi j
  have hA : (R.A i j * R.A i j) * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) - 5 * ((R.A i j * R.A i j) * (R.A i j * R.A i j)) +
      4 * (R.A i j * R.A i j) = 0 := by
    interval_cases (R.A i j) <;> norm_num
  have hA' : ((R.A i j : K) * R.A i j) * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) -
      5 * (((R.A i j : K) * R.A i j) * ((R.A i j : K) * R.A i j)) + 4 * ((R.A i j : K) * R.A i j) = 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hA
  rw [hA', zero_smul, smul_zero]

theorem killing_forms_proportional {e : SquareMatrix n K} {e' : SquareMatrix n' K} {ψ : Matrix (Fin n') (Fin n) K} (hp : productCoeff L L' e e' ψ) (hBoxRow : R.BoxRow e) :
    ∃ q q' : ℕ, 0 < q ∧ q ≤ 4 * n ∧ 0 < q' ∧ q' ≤ n' ^ 3 ∧ ∀ a b, (q : K) * (ψ *ᵥ a) ⬝ᵥ killingMatrix2 L' K *ᵥ ψ *ᵥ b =
      q' * (ad L K (e *ᵥ a) * ad L K (e *ᵥ b) * e).trace := by
  have hinj := eq_zero_of_fixed_killed hp
  obtain ⟨⟨he, -, hComm3, hnab, hProj10⟩, -, hpe, -, hpa⟩ := hp
  obtain ⟨hT, hStepAux4, -⟩ := hBoxRow
  obtain ⟨i, hi⟩ := exists_fixed_rootVec R he hT hnab
  have hng := idem_fix_negRoot R he hComm3 hT hi
  have hFixed := idem_fix_coroot R he hComm3 hT hi
  have hψ : ∀ a, e *ᵥ a = a → ∀ y, ψ *ᵥ (ad L K a *ᵥ y) = ad L' K (ψ *ᵥ a) *ᵥ (ψ *ᵥ y) := by
    intro a ha y
    have := hpa a
    rw [ha] at this
    rw [mulVec_mulVec, this, ← mulVec_mulVec]
  have hAdCZ : ad L K (R.c i) *ᵥ R.z i = (2 : K) • R.z i := by rw [((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).1, root_eval_own_coroot]
  obtain ⟨q, hq, hqb, hq4⟩ := trace_nat_bound_of_eigen (ad L K (R.c i) * ad L K (R.c i) * e) 4
    (eigen_nat_le_four_of_cubic _ (coroot_ad_cubic_relation R he hComm3 hT hStepAux4 hi))
  have hFourLeQ : 4 ≤ q := hq4 ⟨R.z i, rootVec_ne_zero R i, by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hi, hAdCZ, mulVec_smul, hAdCZ, smul_smul]; norm_num⟩
  have hpc : ψ *ᵥ R.c i = ad L' K (ψ *ᵥ R.z i) *ᵥ (ψ *ᵥ R.z (R.conjIndex2 i)) := hψ _ hi _
  have u1 : ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.z (R.conjIndex2 i)) - ad L' K (ψ *ᵥ R.z (R.conjIndex2 i)) * ad L' K (ψ *ᵥ R.z i) =
      ad L' K (ψ *ᵥ R.c i) := by rw [hpc, PureShimura2.L.ad_bracket_eq_commutator]
  have hBracket : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z i) - ad L' K (ψ *ᵥ R.z i) * ad L' K (ψ *ᵥ R.c i) =
      (2 : K) • ad L' K (ψ *ᵥ R.z i) := by
    rw [← PureShimura2.L.ad_bracket_eq_commutator, ← hψ _ hFixed, hAdCZ, mulVec_smul, PureShimura2.L.ad_smul]
  have hBracketOpp : ad L' K (ψ *ᵥ R.c i) * ad L' K (ψ *ᵥ R.z (R.conjIndex2 i)) - ad L' K (ψ *ᵥ R.z (R.conjIndex2 i)) * ad L' K (ψ *ᵥ R.c i) =
      (-2 : K) • ad L' K (ψ *ᵥ R.z (R.conjIndex2 i)) := by
    rw [← PureShimura2.L.ad_bracket_eq_commutator, ← hψ _ hFixed, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 (R.conjIndex2 i)).1, ((R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).2 i).2, root_eval_own_coroot,
      mulVec_smul, PureShimura2.L.ad_smul]
  obtain ⟨q', hq', hQ, hQPrimeBound6⟩ := trace_sq_h_bound u1 hBracket hBracketOpp
  have hFourLeQPrime : 4 ≤ q' := hQPrimeBound6 ⟨ψ *ᵥ R.z i, fun h => rootVec_ne_zero R i (hinj _ hi h), by
    rw [← hψ _ hFixed, hAdCZ, mulVec_smul]⟩
  refine ⟨q, q', by omega, by omega, by omega, hQ, ?_⟩
  have hcc : formDifference L L' e ψ q q' (R.c i) (R.c i) = 0 := by
    simp only [formDifference, pulledKillingForm, restrictedTraceForm]
    rw [PureShimura2.L.killing_eq_trace_ad_mul, hq', hFixed, hq]; ring
  have hForm := formDifference_ad_invariant (L' := L') he hComm3 hpa q q'
  have hPairing3 := formDifference_symm (L' := L') ψ he hComm3 q q'
  have hSmul : ∀ (c : K) a b, formDifference L L' e ψ q q' (c • a) b = c * formDifference L L' e ψ q q' a b := fun c a b => by
    rw [← formDifferenceLeft_apply, map_smul, formDifferenceLeft_apply, smul_eq_mul]
  have hSmulRight : ∀ (c : K) a b, formDifference L L' e ψ q q' a (c • b) = c * formDifference L L' e ψ q q' a b := fun c a b => by
    rw [hPairing3, hSmul, hPairing3]
  have hZeroLeft : ∀ b, formDifference L L' e ψ q q' 0 b = 0 := fun b => by rw [← formDifferenceLeft_apply, map_zero]
  have hFixRight : ∀ a b, formDifference L L' e ψ q q' a (e *ᵥ b) = formDifference L L' e ψ q q' a b := fun a b => by
    rw [hPairing3, formDifference_proj_left he hpe, hPairing3]
  have hzs : ∀ s ∈ T, formDifference L L' e ψ q q' (R.z i) s = 0 := by
    intro s hs
    have h := hForm (R.c i) (R.z i) s
    rw [hFixed, hAdCZ, (R.norm_charpoly_root_le _ (coroot_mem_torus2 R i)).1 s hs, formDifference_zero_right, neg_zero, hSmul] at h
    exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  have hOppZero : formDifference L L' e ψ q q' (R.z i) (R.z (R.conjIndex2 i)) = 0 := by
    have h := hForm (R.z i) (R.z (R.conjIndex2 i)) (R.c i)
    have e0 : ad L K (R.z i) *ᵥ R.z (R.conjIndex2 i) = R.c i := rfl
    have e1 : ad L K (R.z i) *ᵥ R.c i = (-2 : K) • R.z i := by
      rw [PureShimura2.L.ad_mul_vec_antisymm, hAdCZ, neg_smul]
    rw [hi, e0, hcc, e1, hPairing3, hSmul] at h
    have h2 : (2 : K) * formDifference L L' e ψ q q' (R.z i) (R.z (R.conjIndex2 i)) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hOtherZero : ∀ j, e *ᵥ R.z j = R.z j → j ≠ R.conjIndex2 i → formDifference L L' e ψ q q' (R.z i) (R.z j) = 0 := by
    intro j hj hj2
    have : ∃ s ∈ T, R.α i s + R.α j s ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hj2 (R.inj j (R.conjIndex2 i) fun s hs => by rw [((R.norm_charpoly_root_le s hs).2 i).2]; linear_combination hc s hs)
    obtain ⟨s, hs, hNonzero⟩ := this
    have hs' := proj_mulVec_mem_torus R hT hs
    have h := hForm s (R.z i) (R.z j)
    rw [((R.norm_charpoly_root_le _ hs').2 i).1, ((R.norm_charpoly_root_le _ hs').2 j).1, root_eval_proj_torus R hComm3 hT hi hs, root_eval_proj_torus R hComm3 hT hj hs, hSmul, hSmulRight] at h
    have h2 : (R.α i s + R.α j s) * formDifference L L' e ψ q q' (R.z i) (R.z j) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left hNonzero
  have hZiZero : ∀ b, formDifference L L' e ψ q q' (R.z i) b = 0 := by
    intro b
    rw [← hFixRight, hPairing3]
    have hd : e *ᵥ b = e *ᵥ (b - ∑ j, R.π j *ᵥ b) + ∑ j, e *ᵥ (R.π j *ᵥ b) := by
      rw [← mulVec_sum, ← mulVec_add, sub_add_cancel]
    rw [hd, ← formDifferenceLeft_apply, map_add, map_sum, formDifferenceLeft_apply, hPairing3, hzs _ (proj_mulVec_mem_torus R hT (R.dec b).1), zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [formDifferenceLeft_apply]
    obtain ⟨c, hc⟩ := proj_mem_span_root R j b
    rw [hc, mulVec_smul, hSmul]
    rcases idem_rootVec_fixed_or_zero R he hT j with hj | hj
    · rw [hj, hPairing3]
      by_cases hj2 : j = R.conjIndex2 i
      · subst hj2; rw [hOppZero, mul_zero]
      · rw [hOtherZero j hj hj2, mul_zero]
    · rw [hj, hZeroLeft, mul_zero]
  let V : Submodule K (Vec2 n K) := LinearMap.range e.mulVecLin ⊓ ⨅ b, LinearMap.ker (formDifferenceLeft L L' e ψ q q' b)
  have hMemV : ∀ y, y ∈ V ↔ e *ᵥ y = y ∧ ∀ b, formDifference L L' e ψ q q' y b = 0 := by
    intro y
    simp only [V, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, formDifferenceLeft_apply]
    constructor
    · rintro ⟨⟨y', hy'⟩, h⟩
      exact ⟨by rw [← hy', mulVec_mulVec, he], h⟩
    · rintro ⟨h1, h⟩
      exact ⟨⟨y, h1⟩, h⟩
  have hVLeRange : V ≤ LinearMap.range e.mulVecLin := inf_le_left
  have hAdMem : ∀ a, ∀ y ∈ V, ad L K (e *ᵥ a) *ᵥ y ∈ V := by
    intro a y hy
    obtain ⟨hFix, hD⟩ := (hMemV y).1 hy
    have hIdem12 : e *ᵥ (e *ᵥ a) = e *ᵥ a := by rw [mulVec_mulVec, he]
    refine (hMemV _).2 ⟨by rw [← mulVec_comm_of_commute2 (hComm3 _ hIdem12) y, hFix], fun b => ?_⟩
    rw [hForm, hD, neg_zero]
  have hZMemV : R.z i ∈ V := (hMemV _).2 ⟨hi, hZiZero⟩
  rcases hProj10 V hVLeRange hAdMem with h0 | h1
  · exfalso
    rw [h0] at hZMemV
    exact rootVec_ne_zero R i ((Submodule.mem_bot K).1 hZMemV)
  · intro a b
    have : e *ᵥ a ∈ V := by rw [h1]; exact ⟨a, rfl⟩
    have h2 := ((hMemV _).1 this).2 b
    rw [formDifference_proj_left he hpe] at h2
    exact sub_eq_zero.1 h2

theorem structure_properties : structureProperties := by
  intro n n' L L' K _ _ T R e e' ψ _ _ hp hBoxRow
  have hp' := hp
  have hsl' := hBoxRow
  obtain ⟨hT, hStepAux4, -⟩ := hsl'
  obtain ⟨⟨he, -, hComm3, -, -⟩, -, -, -, -⟩ := hp'
  exact ⟨eq_zero_of_fixed_killed hp, killing_forms_proportional R hp hBoxRow, fun s hs => proj_mulVec_mem_torus R hT hs, fun i => ⟨idem_rootVec_fixed_or_zero R he hT i,
    ad_root_mul_idem_zero R he hComm3 hT hStepAux4 i, fun hi => ⟨idem_fix_negRoot R he hComm3 hT hi, coroot_spectrum_bound_two R he hComm3 hT hStepAux4 hi,
      fun j h1 h2 => abs_cartan_entry_le_one R he hComm3 hT hStepAux4 hi j h1 h2⟩⟩⟩

end SectionI

end PureShimura2.PadicLevelBounds
