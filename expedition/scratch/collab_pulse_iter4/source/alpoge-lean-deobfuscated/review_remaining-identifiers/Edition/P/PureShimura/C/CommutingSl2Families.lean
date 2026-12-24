/- Reading edition
Studies eigenspaces of adjoint actions for families of commuting sl2 triples, proving
additivity of eigenvalues, commutation of coroots, bounds on eigenvalues,
diagonalizability, and preservation of eigenspaces under closure operations.
-/

import Mathlib

set_option autoImplicit false

noncomputable section
namespace PureShimura2.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem mem_realSpan_adjoin {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def IsDiagonalizable (h : G) : Prop := ⨆ c, ev h c = ⊤
def IsAdInvariant (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def lieCenter (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def bracketImage (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem mem_centralizer_iff2 {S : Submodule ℝ G} {x : G} : x ∈ lieCenter S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [lieCenter]

theorem lie_eigen_add {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem isStable_eigenspace_of_commute {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : IsAdInvariant h (ev h' c) := fun x hx =>
  mem_realSpan_adjoin.2 (by simpa using lie_eigen_add (e.trans (zero_smul ℝ h).symm) (mem_realSpan_adjoin.1 hx))
theorem IsAdInvariant.inf2 {h : G} {S T : Submodule ℝ G} (a : IsAdInvariant h S) (b : IsAdInvariant h T) : IsAdInvariant h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem isStable_iSup {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, IsAdInvariant h (S i)) : IsAdInvariant h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem eigenvalue_unique {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem integer_vector_abs_sum_le_two {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, mulVec_eq_zero_of_det_ne_zero, hSupport33⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' hSupport33 with e | ⟨b, τ, m'', t1, t2, hEstimate13, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem le_of_eigen_mem {h : G} {S P : Submodule ℝ G} (d : IsDiagonalizable h) (s : IsAdInvariant h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (mem_realSpan_adjoin.1 hx.2))

def logHeight2 {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure Frame2 {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  hIdem4 : ∀ i j, ⁅e i, e j⁆ = 0
  thetaPowerProducts : ∀ i j, ⁅f i, f j⁆ = 0
  hBracketEF : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅logHeight2 e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅logHeight2 e f i, f i⁆ = (-2 : ℝ) • f i
  isDiagonalizable : ∀ i, IsDiagonalizable (logHeight2 e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅logHeight2 e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem coroot_lie_eq_zero_of_commute {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅logHeight2 e f i, x⁆ = 0 := by
  simp [logHeight2, a, b]

namespace Frame2
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : Frame2 e f)
def corootSum (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, logHeight2 e f i
def weightedProductSum (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • logHeight2 e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem lie_corootSum_eigen {m : ι → ℝ} {x : G} (h : ∀ i, ⁅logHeight2 e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅corootSum e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [corootSum, sum_lie, h, Finset.sum_smul]
theorem lie_weightedCoroot_eigen {m : ι → ℝ} {x : G} (h : ∀ i, ⁅logHeight2 e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅weightedProductSum e f l, x⁆ = (∑ i, l i * m i) • x := by simp [weightedProductSum, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem heBound2 {i j : ι} (n : i ≠ j) : ⁅logHeight2 e f i, e j⁆ = 0 :=
  coroot_lie_eq_zero_of_commute (F.hIdem4 i j) (by rw [← lie_skew, F.hBracketEF j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅logHeight2 e f i, f j⁆ = 0 := coroot_lie_eq_zero_of_commute (F.hBracketEF i j n) (F.thetaPowerProducts i j)
theorem stabilizer_proj_eq_of_cond_indep (i j : ι) : ⁅logHeight2 e f i, logHeight2 e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [logHeight2.eq_1 e f j, lie_smul, leibniz_lie, F.heBound2 n, F.hf' n]
    simp
theorem corootSum_lie_coroot_comm (s : Finset ι) (j : ι) : ⁅corootSum e f s, logHeight2 e f j⁆ = 0 := by simp [corootSum, sum_lie, F.stabilizer_proj_eq_of_cond_indep]
theorem weightedCoroot_lie_coroot_comm (l : ι → ℝ) (j : ι) : ⁅weightedProductSum e f l, logHeight2 e f j⁆ = 0 := by simp [weightedProductSum, sum_lie, F.stabilizer_proj_eq_of_cond_indep]
end
include F

theorem indicator2 {S P : Submodule ℝ G} (st : ∀ i, IsAdInvariant (logHeight2 e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅logHeight2 e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, IsAdInvariant (logHeight2 e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅logHeight2 e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => le_of_eigen_mem (F.isDiagonalizable i) (st i) fun c x a b => ih (S ⊓ ev (logHeight2 e f i) c)
        (fun j => (st j).inf2 (isStable_eigenspace_of_commute (F.stabilizer_proj_eq_of_cond_indep i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, mem_realSpan_adjoin.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ mem_realSpan_adjoin.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem hundred_le_lam {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅corootSum e f s, x⁆ = c • x) : x = 0 :=
  F.indicator2 (P := ⊥) (fun i => isStable_eigenspace_of_commute (F.corootSum_lie_coroot_comm s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (eigenvalue_unique n (mem_realSpan_adjoin.1 a) (lie_corootSum_eigen b s) ▸ not_le.2 hc)) (mem_realSpan_adjoin.2 h)

theorem eq_zero_of_eigen_gt_two {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅logHeight2 e f i, x⁆ = c • x) : x = 0 :=
  F.hundred_le_lam (s := {i}) hc (by rwa [corootSum, Finset.sum_singleton])

theorem agreeOff {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅corootSum e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅logHeight2 e f j, x⁆ = 0 := F.indicator2 (P := LinearMap.ker (ad (logHeight2 e f j))) (fun i => isStable_eigenspace_of_commute (F.corootSum_lie_coroot_comm s i) c)
  (fun m x a n0 b => by
    have k := eigenvalue_unique n0 (mem_realSpan_adjoin.1 a) (lie_corootSum_eigen b s)
    have : m j = 0 := by
      rcases integer_vector_abs_sum_le_two (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, mulVec_eq_zero_of_det_ne_zero, hSupport33, -⟩
      · exact z j
      · rw [hSupport33] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (mem_realSpan_adjoin.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (corootSum e f s) 2 ≤ ev (corootSum e f t) 2 := fun x hx => mem_realSpan_adjoin.2 (by
  rw [corootSum, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.agreeOff (Or.inl rfl) (mem_realSpan_adjoin.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact mem_realSpan_adjoin.1 hx)

theorem corootSum_diagonalizable (s : Finset ι) : IsDiagonalizable (corootSum e f s) := top_le_iff.1 (F.indicator2 (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (mem_realSpan_adjoin.2 (lie_corootSum_eigen b s)))

theorem diagonal_equalizer_stable {l : ι → ℝ} (lie_sub_eq_zero : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, IsAdInvariant (logHeight2 e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅weightedProductSum e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    IsAdInvariant z (ev (corootSum e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.indicator2 (P := (ev (corootSum e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (lie_weightedCoroot_eigen b l)
  have k2 : 0 ≤ ∑ i ∈ s, m i := by
    rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, hSupport33, hFrame7⟩
    · simp [z]
    · rw [hFrame7] at k
      rw [hSupport33]
      have h1 := And.intro (lie_sub_eq_zero a) (lie_sub_eq_zero b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have hComparison := lie_eigen_add (mem_realSpan_adjoin.1 hu) (lie_corootSum_eigen b s)
  rcases k2.eq_or_lt with z | z
  · exact mem_realSpan_adjoin.2 (by rwa [← z, add_zero] at hComparison)
  · exact mem_realSpan_adjoin.2 (hComparison.trans (by simp [F.hundred_le_lam (lt_abs.2 (Or.inl (by linarith))) hComparison]))
end Frame2

structure IsLatticeClosed (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  lieCenter : ∀ S, 𝓡 S → 𝓡 (lieCenter S)
  bracketImage : ∀ S, 𝓡 S → 𝓡 (bracketImage S)

omit [FiniteDimensional ℝ G] in
theorem IsLatticeClosed.inf_closed {𝓡 : Submodule ℝ G → Prop} (C : IsLatticeClosed 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem Frame2.embed2 {r : ℕ} {e f : Fin r → G} (F : Frame2 e f) {l : Fin r → ℝ} (lie_sub_eq_zero : ∀ i, 0 < l i) (hAnalytic2 : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : IsLatticeClosed 𝓡) (R : ∀ c, 𝓡 (ev (Frame2.weightedProductSum e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (Frame2.corootSum e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅logHeight2 e f i, x⁆ = c • x →
      ⁅logHeight2 e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.agreeOff (s := {i}) hc (by rwa [Frame2.corootSum, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (logHeight2 e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.inf_closed (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.inf_closed (C.lieCenter _ (ih j j.2 2 (Or.inl rfl))) (C.lieCenter _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (Frame2.weightedProductSum e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (logHeight2 e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => mem_realSpan_adjoin.2 ?_)) (F.indicator2 (fun k => (isStable_eigenspace_of_commute (F.weightedCoroot_lie_coroot_comm l k) _).inf2
          fun x hx => (mem_iInf _).2 fun j => isStable_eigenspace_of_commute (F.stabilizer_proj_eq_of_cond_indep _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ lieCenter (ev (logHeight2 e f j) c') := fun j c' h =>
          mem_centralizer_iff2.2 fun u hu => by
            have a1 := lie_eigen_add (mem_realSpan_adjoin.1 hu) (off hc (mem_realSpan_adjoin.1 hx))
            have a2 := lie_eigen_add (off h (mem_realSpan_adjoin.1 hu)) (mem_realSpan_adjoin.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := eigenvalue_unique n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨mem_realSpan_adjoin.2 (by simpa using Frame2.lie_weightedCoroot_eigen (fun j => off hc (mem_realSpan_adjoin.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact coroot_lie_eq_zero_of_commute (mem_centralizer_iff2.1 hx.1 _ (mem_realSpan_adjoin.2 (F.he _))) (mem_centralizer_iff2.1 hx.2 _ (mem_realSpan_adjoin.2 (F.hf _)))
      · have k := eigenvalue_unique n (mem_realSpan_adjoin.1 a.1) (Frame2.lie_weightedCoroot_eigen b l)
        have hEarlierZero : ∀ j, j < i → m j = 0 := fun j h => eigenvalue_unique n (b j) (mem_realSpan_adjoin.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := lie_sub_eq_zero i
          rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, mulVec_eq_zero_of_det_ne_zero, -, hFrame7⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [hFrame7] at k
            have h1 := And.intro (lie_sub_eq_zero a) (lie_sub_eq_zero b)
            have h2 := And.intro (hEarlierZero a) (hEarlierZero b)
            have h3 := And.intro (@hAnalytic2 i a) (@hAnalytic2 i b)
            rw [mulVec_eq_zero_of_det_ne_zero, mulVec_eq_zero_of_det_ne_zero] at h2
            rw [mulVec_eq_zero_of_det_ne_zero]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact mem_realSpan_adjoin.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (logHeight2 e f j) - 1) * (ad (logHeight2 e f j) - 2) * ad (Frame2.weightedProductSum e f l)
  have hEigenvectorAux : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅logHeight2 e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, Frame2.lie_weightedCoroot_eigen b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have hKerInvariant : ∀ i j, IsAdInvariant (logHeight2 e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (logHeight2 e f i) - ad (logHeight2 e f i) * K j) := F.indicator2 (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, hEigenvectorAux b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have hSupLeKer : ∀ j, bracketImage (ev (logHeight2 e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.indicator2 (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => lie_eigen_add (off (Or.inl rfl) (mem_realSpan_adjoin.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [hEigenvectorAux b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.eq_zero_of_eigen_gt_two h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, mulVec_eq_zero_of_det_ne_zero, -, hFrame7⟩
    · simp [z]
    · rw [hFrame7]
      have := mulVec_eq_zero_of_det_ne_zero j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (logHeight2 e f p.1) 2 else bracketImage (ev (logHeight2 e f p.1) 2) ⊓
    bracketImage (ev (logHeight2 e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (Frame2.weightedProductSum e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.indicator2 (fun i => isStable_eigenspace_of_commute (F.corootSum_lie_coroot_comm s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := eigenvalue_unique n (mem_realSpan_adjoin.1 a) (Frame2.lie_corootSum_eigen b s)
      have hMemSupOfWeightOne : ∀ j, m j = 1 → x ∈ bracketImage (ev (logHeight2 e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (mem_realSpan_adjoin.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, logHeight2, smul_lie, lie_lie, F.eq_zero_of_eigen_gt_two (by rw [h]; norm_num) (lie_eigen_add (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, mulVec_eq_zero_of_det_ne_zero, hSupport33, hFrame7⟩
      · simp [z] at k
      · rw [hSupport33] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := mulVec_eq_zero_of_det_ne_zero a
        have := mulVec_eq_zero_of_det_ne_zero a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact mem_realSpan_adjoin.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨hMemSupOfWeightOne a (by grind), hMemSupOfWeightOne a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [hFrame7]; linarith [lie_sub_eq_zero a, lie_sub_eq_zero a']⟩ (mem_realSpan_adjoin.2 (Frame2.lie_weightedCoroot_eigen b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [Frame2.corootSum, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (hSupLeKer j) (hSupLeKer k))).trans (F.indicator2 (fun i => ((hKerInvariant i j).inf2 (hKerInvariant i k)).inf2
        (isStable_iSup fun c => isStable_eigenspace_of_commute (F.weightedCoroot_lie_coroot_comm l i) _))
        fun m x a n b => mem_realSpan_adjoin.2 ((Frame2.lie_corootSum_eigen b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (Frame2.weightedProductSum e f l)).eigenspaces_iSupIndep 0) x
        (mem_realSpan_adjoin.2 (z ▸ Frame2.lie_weightedCoroot_eigen b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (Frame2.weightedProductSum e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have hFactorZero := (mul_eq_zero.1 ((smul_eq_zero.1 ((hEigenvectorAux b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have k2 := (mul_eq_zero.1 ((smul_eq_zero.1 ((hEigenvectorAux b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases integer_vector_abs_sum_le_two (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, mulVec_eq_zero_of_det_ne_zero, hSupport33, -⟩
      · simp [z] at hFactorZero
      · rw [hSupport33]
        have := mulVec_eq_zero_of_det_ne_zero j
        have := mulVec_eq_zero_of_det_ne_zero k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.inf_closed (C.inf_closed (C.bracketImage _ (v _)) (C.bracketImage _ (v _))) (C.sup _ fun c => R _)]

end PureShimura2.N.A
