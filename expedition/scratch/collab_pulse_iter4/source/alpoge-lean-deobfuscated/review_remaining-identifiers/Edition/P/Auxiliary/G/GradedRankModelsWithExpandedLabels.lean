/- Reading edition
Proves positivity and monotonicity facts for a graded rank function, then extends it to
labels in WithTop by expanding over a finite label set, verifying the axioms of a rank
structure.
-/

module
public import P.Auxiliary.S.ShiftDataAndRealizationsPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GradedRankModels
variable {T : Type} [Preorder T] (τ : ShiftData T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem r_zero_le (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.rank_mul_right_le φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0 (0 : Matrix (Fin 0) κ ℤ) l fun i => i.elim0
  rwa [Matrix.zero_mul, τ.rank_empty_columns φ (0 : Matrix ρ (Fin 0) ℤ) Fin.elim0] at h

theorem r_nonneg (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.rank_mul_right_le φ v l (0 : Matrix κ (Fin 0) ℤ) Fin.elim0 fun _ i => i.elim0
  rwa [τ.rank_empty_columns φ (v * (0 : Matrix κ (Fin 0) ℤ)) Fin.elim0] at h

theorem r_submatrix_cols_le (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ)
    (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (1 : Matrix κ κ ℤ).submatrix id f = v.submatrix id f := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← e]
  refine τ.rank_mul_right_le φ v l _ l' fun k i hk => ?_
  obtain rfl : k = f i := by_contra fun hNe => hk (Matrix.one_apply_ne hNe)
  exact h i

theorem r_submatrix_cols_of_surjective (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (r_submatrix_cols_le τ φ v (l := l) (l' := l ∘ f) f fun _ => le_rfl) ?_
  have key := r_submatrix_cols_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) (Function.surjInv hf)
    fun k => (congrArg l (Function.surjInv_eq hf k)).ge
  have e : (v.submatrix id f).submatrix id (Function.surjInv hf) = v := by
    ext i k; simp [Function.surjInv_eq hf]
  rwa [e] at key

def ImportedBelow (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def expandedLabel (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if ImportedBelow 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem expanded_label_of_below {l : T} (h : ImportedBelow 𝓛 l) (m : 𝓛) : expandedLabel 𝓛 l m = l := by
  simp [expandedLabel, h]

theorem expanded_label_of_not_below {s : WithTop T} (h : ¬ ImportedBelow 𝓛 s) (m : 𝓛) : expandedLabel 𝓛 s m = m.1 := by
  simp [expandedLabel, h]

theorem ImportedBelow.exists_coe {s : WithTop T} (h : ImportedBelow 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  rcases s with _ | l
  · exact absurd hm (WithTop.not_top_le_coe _)
  · exact ⟨l, rfl⟩

theorem exists_expanded_label_ge {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) :
    ∃ m', expandedLabel 𝓛 s m ≤ expandedLabel 𝓛 s' m' := by
  by_cases hb : ImportedBelow 𝓛 s'
  ·
    have ha : ImportedBelow 𝓛 s := let ⟨m₀, hm₀⟩ := hb; ⟨m₀, h.trans hm₀⟩
    obtain ⟨x, rfl⟩ := ha.exists_coe
    obtain ⟨y, rfl⟩ := hb.exists_coe
    exact ⟨m, by rw [expanded_label_of_below ha, expanded_label_of_below hb]; exact WithTop.coe_le_coe.1 h⟩
  by_cases ha : ImportedBelow 𝓛 s
  ·
    obtain ⟨x, rfl⟩ := ha.exists_coe
    obtain ⟨m₀, hm₀⟩ := id ha
    exact ⟨m₀, by rw [expanded_label_of_below ha, expanded_label_of_not_below hb]; exact WithTop.coe_le_coe.1 hm₀⟩
  exact ⟨m, (expanded_label_of_not_below ha m).trans_le (expanded_label_of_not_below hb m).ge⟩

def expandedRank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => expandedLabel 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem rank_nonneg2 (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ expandedRank τ 𝓛 φ a t := r_nonneg τ φ _ _

theorem rank_zero2 (a : κ → WithTop T) : expandedRank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 := by
  refine le_antisymm ?_ (rank_nonneg2 τ 𝓛 φ a 0)
  rw [expandedRank, Matrix.submatrix_zero]
  exact r_zero_le τ φ _

theorem rank_mul_left_le2 {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    expandedRank τ 𝓛 φ a (s * t) ≤ expandedRank τ 𝓛 φ a t := τ.rank_mul_left_le φ s (t.submatrix id Prod.fst) _

theorem rank_mul_right_le2 (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : expandedRank τ 𝓛 φ a (s * t) ≤ expandedRank τ 𝓛 φ b s := by
  classical
  let g : κ → κ' → 𝓛 → 𝓛 := fun k i m' =>
    if hki : a i ≤ b k then (exists_expanded_label_ge hki m').choose else m'
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' =>
    if p.2 = g p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  unfold expandedRank
  refine Eq.trans_le ?_ (τ.rank_mul_right_le φ (s.submatrix id Prod.fst) _ q (fun p => expandedLabel 𝓛 (a p.1) p.2)
    fun ⟨k, m⟩ ⟨i, m'⟩ hq => ?_)
  · congr 1
    refine Matrix.ext fun r ⟨i, m'⟩ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  have hki : t k i ≠ 0 := fun h0 => hq (by simp [q, h0])
  have hm : m = g k i m' := by_contra fun hm => hq (by simp [q, hm])
  rw [hm]
  simp only [g, h k i hki, ↓reduceDIte]
  exact (exists_expanded_label_ge (h k i hki) m').choose_spec

theorem rank_from_blocks_eq_expanded {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    expandedRank τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => expandedLabel 𝓛 (a p.1) p.2) fun p => expandedLabel 𝓛 (a' p.1) p.2) := by
  unfold expandedRank
  rw [← r_submatrix_cols_of_surjective τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (r | r) (⟨k, m⟩ | ⟨k, m⟩) <;> rfl
  · funext p; rcases p with ⟨k, m⟩ | ⟨k, m⟩ <;> rfl

def extendedGradedRank : GradedRankFunction ℤ (WithTop T) where
  rk _ a t := ⟨expandedRank τ 𝓛 φ a t, rank_nonneg2 τ 𝓛 φ a t⟩
  rank_zero3 _ a := NNReal.eq (rank_zero2 τ 𝓛 φ a)
  rank_comp _ b a s t _ h := ⟨rank_mul_right_le2 τ 𝓛 φ b a s t h, rank_mul_left_le2 τ 𝓛 φ a s t⟩
  transfer13 _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((rank_from_blocks_eq_expanded τ 𝓛 φ a a' t 0 t').trans (τ.rank_blockDiagonal φ _ _ _ _)),
      (τ.add_rank_le_blockTriangular φ _ _ _ _ _).trans (rank_from_blocks_eq_expanded τ 𝓛 φ a a' t w t').ge⟩

theorem rank_eq_original_of_below (hNonempty12 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, ImportedBelow 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    expandedRank τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have := hNonempty12.to_subtype
  unfold expandedRank
  rw [← r_submatrix_cols_of_surjective τ φ v l (Prod.fst_surjective (β := 𝓛))]
  congr 1
  funext p
  exact expanded_label_of_below (hl p.1) p.2

end AuxiliaryTheory.GradedRankModels
