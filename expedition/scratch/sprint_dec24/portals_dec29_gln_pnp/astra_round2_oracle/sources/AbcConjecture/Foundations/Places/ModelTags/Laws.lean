module

public import AbcConjecture.Foundations.Places.ModelNorms.Defs
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.NormalExcess

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AbcFoundations

variable {N : Type} [Alphabet N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}
  {ρ κ ρ' κ' : Type}

namespace Sys
def win [DecidableEq ρ] (s : Sys N ρ κ) (φ : ℝ) : Sys N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => LeveledPartitionParty.zero, Sum.elim s.β fun _ => -φ⟩
def two (x : LeveledPartitionParty N) (β : ℝ) (x' : LeveledPartitionParty N) (β' : ℝ) : Sys N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem valid_window [DecidableEq ρ] {s : Sys N ρ κ} (hz : Q LeveledPartitionParty.zero) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.win φ).Valid Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [win, one_apply]⟩⟩
theorem valid_two {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (two x β x' β').Valid Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem valid_diag [DecidableEq ρ] {x : ρ → LeveledPartitionParty N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (diag x β).Valid Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [diag, one_apply]⟩⟩
theorem Valid.sum [DecidableEq ρ] [DecidableEq ρ'] {s : Sys N ρ κ} {s' : Sys N ρ' κ'} (h : s.Valid Q)
    (h' : s'.Valid Q) : (s.sum s').Valid Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [Sys.sum, block, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [Sys.sum, block, hi]⟩
theorem Valid.block [DecidableEq ρ] [DecidableEq ρ'] {s : Sys N ρ κ} {s' : Sys N ρ' κ'} (h : s.Valid Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.block u s').Valid Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [Sys.block, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [Sys.block, hi, hi']⟩
end Sys

namespace Laws
variable (h : Laws Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem le_of_cols {s : Sys N ρ κ} {s' : Sys N ρ' κ'} (hs : s.Valid Q) (hs' : s'.Valid Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (hv : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (sel ℤ e) (sel ℤ e.symm) (sel ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [sel_mul_sel_eq_sel_comp, e.symm_comp_self, sel_id_eq_one]
  · rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm, sel_id_eq_one]
  · classical
    ext j i
    simp [mul_apply, sel, hv]
  · obtain rfl : i = c i' := by simpa [sel] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem eq_of_equiv {s : Sys N ρ κ} {s' : Sys N ρ' κ'} (hs : s.Valid Q) (hs' : s'.Valid Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (hv : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.le_of_cols hs hs' e c hv hx fun i => (hβ i).le)
    (h.le_of_cols hs' hs e.symm c.symm (by simp [hv]) (by simp [hx]) (by simp [hβ]))

theorem two_eq_pair {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (Sys.two x β x' β') = f (Sys.pair x x' (β' - β)) + β := by
  have e := h.raise (Sys.two x 0 x' (β' - β)) β (Sys.valid_two hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [Sys.two, Sys.withβ]
  congr 2
  funext b
  cases b <;> simp

theorem two_comm {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (Sys.two x β x' β') = f (Sys.two x' β' x β) :=
  h.eq_of_equiv (Sys.valid_two hx' hx _ _) (Sys.valid_two hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem two_self {x : LeveledPartitionParty N} (hx : Q x) (β : ℝ) : f (Sys.two x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := Sys.valid_diag (fun _ : Unit => hx) fun _ => β
  have ht := Sys.valid_two hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.le_of_cols hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.le_of_cols ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem mapAtoms_one {s : Sys N ρ κ} (hs : s.Valid Q) [DecidableEq κ] (i : κ) {x' : LeveledPartitionParty N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (Sys.two (s.x i) (s.β i) x' β') := by
  let a : Sys N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.Valid Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : Sys N Unit Unit := Sys.diag (fun _ => s.x i) fun _ => s.β i
  have hd : d.Valid Q := Sys.valid_diag (fun _ => hs.1 i) _
  have ht := Sys.valid_two (hs.1 i) hx' (s.β i) β'
  have hb : (d.block (fromCols 0 1) a).Valid Q :=
    hd.block hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.le_of_cols ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.tri d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.block (fromCols 0 1) a) ≤ f ((Sys.two (s.x i) (s.β i) x' β').sum s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.sum hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [Sys.block, Sys.sum, Sys.two, d, a, Sys.diag, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [Sys.block, Sys.sum, Sys.two, d, a, Sys.diag, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem mapAtoms_le {s : Sys N ρ κ} (hs : s.Valid Q) {x' : κ → LeveledPartitionParty N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (Sys.two (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (Sys.two (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : Sys N ρ κ).Valid Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.mapAtoms_one hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem le_apply_window {s : Sys N ρ κ} (hz : Q LeveledPartitionParty.zero) (hs : s.Valid Q) (φ : ℝ) : f s ≤ f (s.win φ) :=
  h.le_of_cols (Sys.valid_window hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end Laws

section Model
variable [DecidableEq N] (hQ : IsLeveledPartitionClass Q)
include hQ

theorem IsLeveledPartitionClass.pair_zero_le (hp : ∀ I x x' ϑ, Q x → Q x' → LeveledPartitionParty.OneChain I x x' →
      f (Sys.pair x x' ϑ) ≤ ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ) {x : LeveledPartitionParty N} (hx : Q x) (ϑ : ℝ) :
    f (Sys.pair x LeveledPartitionParty.zero ϑ) - ϑ ≤ normalExcess x.norm ϑ ∧
      f (Sys.pair LeveledPartitionParty.zero x ϑ) - ϑ ≤ normalExcess x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : LeveledPartitionParty.entropyDist I LeveledPartitionParty.zero x = LeveledPartitionParty.entropyDist I x LeveledPartitionParty.zero := by simp only [LeveledPartitionParty.entropyDist, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.oneChain_zero
  have h₂ := hp I _ x ϑ hQ.zero hx hI.oneChain_zero.symm
  rw [e] at h₂
  rw [hI.entropyDist_zero] at h₁ h₂
  constructor <;> linarith

variable (h : IsModel Q J Δ) (hf : Under Q J f)
include h hf
omit hQ in
theorem Under.pair_le (I : Finset N) (x x' : LeveledPartitionParty N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : LeveledPartitionParty.OneChain I x x') :
    f (Sys.pair x x' ϑ) ≤ ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ :=
  (hf.le _ (Sys.valid_two hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem Under.pair_zero_le {x : LeveledPartitionParty N} (hx : Q x) (ϑ : ℝ) :
    f (Sys.pair x LeveledPartitionParty.zero ϑ) - ϑ ≤ normalExcess x.norm ϑ ∧
      f (Sys.pair LeveledPartitionParty.zero x ϑ) - ϑ ≤ normalExcess x.norm ϑ := hQ.pair_zero_le (hf.pair_le h) hx ϑ

theorem Under.tendsto_apply_window [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Sys N ρ κ} (hs : s.Valid Q) :
    Tendsto (fun φ => f (s.win φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.Valid Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : Sys N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.Valid Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.laws.le_of_cols hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.win φ) ≤ f s + ∑ j, normalExcess (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.laws.mapAtoms_le hd (Sys.valid_window hQ.zero hs.1 φ).1 (s.win φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, Sys.win, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.laws.two_self (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.pair_zero_le hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.laws.two_comm (hs.1 _) hQ.zero, hf.laws.two_eq_pair hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.laws.le_apply_window hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_normalExcess (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end AbcFoundations
