module

public import AbcConjecture.Foundations.JetTheory.PowerMap.Rotation
public import AbcConjecture.Foundations.JetTheory.PowerMap.DiagonalAction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
open HCone Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {L : Type}

theorem indep_e {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (eStar p i) hst, by simpa [h.symm] using congrArg (eStar p j) hst⟩

theorem keepsAt {X Y : Member a} (h : Compat X Y) (i j : ℕ) : Y.KeepsAt i (X.f j) ∧ Y.KeepsAt i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.keepsF (finForm_eStar i) (by simp) (e_ne_zero i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.keepsH (finForm_eStar i) (by simp) (finForm_eStar i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.keepsF (finForm_eStar i) (by simp) (e_ne_zero j) (.inl (by simp [ne])),
      h.keepsH (finForm_eStar i) (by simp) (finForm_eStar j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : Apart t) {δ : FinitaryGL p →* FinitaryGL p} (hδ : IsDiag t Finset.univ δ)
include ht hδ
theorem isMember_block (X : Member a) (l : L) :
    IsMember (a.comp δ) (fun d => X.F (upV (t l) d)) fun φ => X.H (upF (t l) φ) :=
  { isMember_res X (t l) with
    F_g g d hd := by rw [Act.comp_fil, X.F_g _ _ (up_ne_zero hd), (hδ g).1 l (Finset.mem_univ l)]
    H_g g φ hφ := (X.H_g _ _ (hφ.upF _)).trans (congrArg X.H (hδ.coact ht g l φ)) }
def block (X : Member a) (l : L) : Member (a.comp δ) := (isMember_block ht hδ X l).member
theorem block_f (X : Member a) (l : L) (i : ℕ) : (block ht hδ X l).f i = X.f (t l i) := res_f X (t l) i
theorem block_h (X : Member a) (l : L) (i : ℕ) : (block ht hδ X l).h i = X.h (t l i) := res_h X (t l) i
theorem compat_block_block {X Y : Member a} (h : Compat X Y) (l l' : L) : Compat (block ht hδ X l) (block ht hδ Y l') := by
  simp only [Compat, KeepsAt, block_f, block_h]
  exact ⟨(keepsAt h _ _).1, (keepsAt h _ _).2, (keepsAt h _ _).1, (keepsAt h _ _).2⟩
theorem lineInner_block [DecidableEq L] {X Y : Member a} (h : Compat X Y) (l l' : L) :
    ipL (block ht hδ X l) (block ht hδ Y l') = if l = l' then ipL X Y else 0 := by
  rw [ipL, block_f, block_f]
  split_ifs with e
  · exact e ▸ h.inner_line_line (e_ne_zero _)
  · exact h.orthF (indep_e fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : BoundedBorelProfile (p := p) → X}
  (hf : ∀ γ γ', ip (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem map_add_of_inner {γ γ' γ'' : BoundedBorelProfile} (h : ∀ μ, γ''.1 μ = γ.1 μ + γ'.1 μ) : f γ'' = f γ ⊞₂ f γ' := by
  have add : ∀ η, ip (f η) (f γ'') = ip (f η) (f γ) + ip (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (integrable_mul supp η.2 γ.2) (integrable_mul supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : nrm (f γ ⊞₂ f γ') ^ 2 = nrm (f γ'') ^ 2 := by
    rw [nrm_box_sq, ← coneInner_self, ← coneInner_self, ← coneInner_self, add, coneInner_comm (f γ''), coneInner_comm (f γ''), add, add,
      coneInner_comm (f γ') (f γ)]
    ring
  exact eq_box ((sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 sq.ge) (by rw [sq, ← coneInner_self, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_smul_of_inner {c : ℝ≥0} {γ γ' : BoundedBorelProfile} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, ip (f η) (f γ') = c * ip (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, coneInner_smul_smul, coneInner_smul_right, mul, coneInner_comm (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def bandSystemOfInnerProducts (P : BoundedBorelProfile (p := p) → Member a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', Compat (P γ) (P γ'))
    (hip : ∀ γ γ', ipL (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (unstable₂ : ∀ (I : Set ℝ) (γ : BoundedBorelProfile), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).Unstable) :
    BandSystem (P (.const 1)) :=
  have hip' := fun γ γ' => ((hc γ γ').inner_hyperplane_hyperplane (finForm_eStar 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, prof := P, ip_eq := hip, one := ⟨rfl, rfl⟩, unstable := unstable₂
    add γ γ' _ h := ⟨hc γ γ', map_add_of_inner supp hip h, map_add_of_inner supp hip' h⟩
    smul _ _ _ h := ⟨map_smul_of_inner hip h, map_smul_of_inner hip' h⟩ }

variable [IsAlgClosed K]
private theorem exists_sum_list (hM : M.mass = 1) (X₀ : Member a) (Y : L → Member a) (hc : ∀ i j, Compat (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : Member a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, Compat (Y i) V) → Compat Z V ∧ ipL Z V = (s.map fun i => ipL (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → ipL (Y i) (Y j) = 0) → (∀ i, (Y i).Unstable) → Z.Unstable) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [ipL, Member.f]⟩, fun _ _ => unstable_zero hM X₀⟩
    have : V.KeepsAt 0 0 := (V.opp.keeps_iff 0).2 (by simp)
    simp only [Compat, smul_F, smul_H, HCone.zero_smul, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨cZ, ipZ⟩ := hV (Y i) fun j => hc j i
    have sum := isSum_box cZ.symm
    refine ⟨(Y i).box Z cZ.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.compat (h i) (hV V h).1, ?_⟩, fun orth unstable₂ => Unstable.sum hM sum ?_ (unstable₂ i) (hU orth unstable₂)⟩
    · rw [sum.ipL (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [ipL, coneInner_comm]
      refine ipZ.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact orth j i fun e => hi (e ▸ hj)

theorem exists_sum [Fintype L] (hM : M.mass = 1) (X₀ : Member a) (Y : L → Member a)
    (hc : ∀ i j, Compat (Y i) (Y j)) : ∃ Z : Member a, (∀ d, Z.F d = finsetBoxSum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = finsetBoxSum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, Compat (Y i) V) → Compat Z V ∧ ipL Z V = ∑ i, ipL (Y i) V) ∧
      ((∀ i j, i ≠ j → ipL (Y i) (Y j) = 0) → (∀ i, (Y i).Unstable) → Z.Unstable) := by
  simpa only [Finset.sum_map_toList, finsetBoxSum] using exists_sum_list hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end AbcFoundations.JetTheory.PowerMap
