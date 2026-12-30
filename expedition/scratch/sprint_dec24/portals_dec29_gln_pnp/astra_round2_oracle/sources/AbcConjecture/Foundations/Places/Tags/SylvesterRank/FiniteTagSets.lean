module

public import AbcConjecture.Foundations.Places.Tags.Defs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.TagRank
variable {T : Type} [Preorder T] (τ : TagSys T) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ']

theorem r_zero_le (φ : ℝ) (l : κ → T) : τ.r φ (0 : Matrix ρ κ ℤ) l ≤ 0 := by
  have h := τ.r_mul_right φ (0 : Matrix ρ Empty ℤ) Empty.elim (0 : Matrix Empty κ ℤ) l fun i => i.elim
  rwa [τ.r_empty (κ := Empty), Matrix.zero_mul] at h

theorem r_nonneg (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) : 0 ≤ τ.r φ v l := by
  have h := τ.r_mul_right φ v l (0 : Matrix κ Empty ℤ) Empty.elim fun _ i => i.elim
  rwa [τ.r_empty] at h

theorem r_cols_le (φ : ℝ) (v : Matrix ρ κ ℤ) {l : κ → T} {l' : κ' → T} (f : κ' → κ) (h : ∀ i, l' i ≤ l (f i)) :
    τ.r φ (v.submatrix id f) l' ≤ τ.r φ v l := by
  classical
  have e : v * (Matrix.of fun i i' => if i = f i' then (1 : ℤ) else 0) = v.submatrix id f := by
    ext j i'
    simp [Matrix.mul_apply]
  rw [← e]
  refine τ.r_mul_right φ v l _ l' fun i i' hq => ?_
  obtain rfl : i = f i' := by simpa using hq
  exact h i'

theorem r_cols_eq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → T) {f : κ' → κ} (hf : Function.Surjective f) :
    τ.r φ (v.submatrix id f) (l ∘ f) = τ.r φ v l := by
  refine le_antisymm (r_cols_le τ φ v f fun _ => le_rfl) ?_
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have h := r_cols_le τ φ (v.submatrix id f) (l := l ∘ f) (l' := l) g fun i => (congrArg l (hg i)).ge
  rwa [Matrix.submatrix_submatrix, hg.comp_eq_id, Function.id_comp, Matrix.submatrix_id_id] at h

def Below (𝓛 : Finset T) (s : WithTop T) : Prop := ∃ m : 𝓛, s ≤ (m.1 : WithTop T)

open Classical in
def copyTag (𝓛 : Finset T) (s : WithTop T) (m : 𝓛) : T := if Below 𝓛 s then s.untopD m.1 else m.1

variable {𝓛 : Finset T}

theorem copyTag_coe {l : T} (h : Below 𝓛 l) (m : 𝓛) : copyTag 𝓛 l m = l := by
  rw [copyTag, ite_eq_left h, WithTop.untopD_coe]

theorem copyTag_of_not {s : WithTop T} (h : ¬ Below 𝓛 s) (m : 𝓛) : copyTag 𝓛 s m = m.1 := ite_eq_right h

theorem Below.exists_coe {s : WithTop T} (h : Below 𝓛 s) : ∃ l : T, s = l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨l, rfl, -⟩ := WithTop.le_coe_iff.1 hm
  exact ⟨l, rfl⟩

theorem exists_copyTag_le {s s' : WithTop T} (h : s ≤ s') (m : 𝓛) : ∃ m', copyTag 𝓛 s m ≤ copyTag 𝓛 s' m' := by
  by_cases h' : Below 𝓛 s'
  · have hs : Below 𝓛 s := h'.imp fun _ => h.trans
    obtain ⟨l, rfl⟩ := hs.exists_coe
    obtain ⟨l', rfl⟩ := h'.exists_coe
    exact ⟨m, by rw [copyTag_coe hs, copyTag_coe h']; exact WithTop.coe_le_coe.1 h⟩
  by_cases hs : Below 𝓛 s
  · obtain ⟨l, rfl⟩ := hs.exists_coe
    obtain ⟨m', hm'⟩ := id hs
    exact ⟨m', by rw [copyTag_coe hs, copyTag_of_not h']; exact WithTop.coe_le_coe.1 hm'⟩
  · exact ⟨m, by rw [copyTag_of_not hs, copyTag_of_not h']⟩

def rank (𝓛 : Finset T) (φ : ℝ) (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : ℝ :=
  τ.r φ (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) fun p => copyTag 𝓛 (a p.1) p.2

variable (𝓛) (φ : ℝ)

theorem rank_nonneg (a : κ → WithTop T) (t : Matrix ρ κ ℤ) : 0 ≤ rank τ 𝓛 φ a t := r_nonneg τ φ _ _

theorem rank_zero (a : κ → WithTop T) : rank τ 𝓛 φ a (0 : Matrix ρ κ ℤ) = 0 :=
  le_antisymm (r_zero_le τ φ _) (rank_nonneg τ 𝓛 φ a 0)

theorem rank_mul_le_right {μ : Type} [Fintype μ] (a : κ → WithTop T) (s : Matrix μ ρ ℤ) (t : Matrix ρ κ ℤ) :
    rank τ 𝓛 φ a (s * t) ≤ rank τ 𝓛 φ a t :=
  τ.r_mul_left φ s (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) _

theorem rank_mul_le_left (b : κ → WithTop T) (a : κ' → WithTop T) (s : Matrix ρ κ ℤ) (t : Matrix κ κ' ℤ)
    (h : ∀ k i, t k i ≠ 0 → a i ≤ b k) : rank τ 𝓛 φ a (s * t) ≤ rank τ 𝓛 φ b s := by
  classical
  have dom : ∀ k i (m : 𝓛), ∃ m', t k i ≠ 0 → copyTag 𝓛 (a i) m ≤ copyTag 𝓛 (b k) m' := fun k i m => by
    by_cases ht : t k i = 0
    · exact ⟨m, fun h' => absurd ht h'⟩
    · exact (exists_copyTag_le (h k i ht) m).imp fun _ h' _ => h'
  choose σ hσ using dom
  let q : Matrix (κ × 𝓛) (κ' × 𝓛) ℤ := Matrix.of fun p p' => if p.2 = σ p.1 p'.1 p'.2 then t p.1 p'.1 else 0
  have e : s.submatrix id (Prod.fst : κ × 𝓛 → κ) * q = (s * t).submatrix id Prod.fst := by
    ext j p'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [q, Matrix.mul_apply]
  rw [rank, ← e]
  refine τ.r_mul_right φ _ _ q _ fun p p' hq => ?_
  obtain ⟨h₁, h₂⟩ : p.2 = σ p.1 p'.1 p'.2 ∧ t p.1 p'.1 ≠ 0 := by simpa [q] using hq
  rw [h₁]
  exact hσ _ _ _ h₂

theorem rank_fromBlocks {ρ' : Type} [Fintype ρ'] (a : κ → WithTop T) (a' : κ' → WithTop T) (t : Matrix ρ κ ℤ)
    (w : Matrix ρ κ' ℤ) (t' : Matrix ρ' κ' ℤ) :
    rank τ 𝓛 φ (Sum.elim a a') (Matrix.fromBlocks t w 0 t') =
      τ.r φ (Matrix.fromBlocks (t.submatrix id (Prod.fst : κ × 𝓛 → κ)) (w.submatrix id (Prod.fst : κ' × 𝓛 → κ')) 0
        (t'.submatrix id Prod.fst))
        (Sum.elim (fun p => copyTag 𝓛 (a p.1) p.2) fun p => copyTag 𝓛 (a' p.1) p.2) := by
  rw [rank, ← r_cols_eq τ φ _ _ (Equiv.sumProdDistrib κ κ' 𝓛).symm.surjective]
  congr 1
  · ext (j | j) (p | p) <;> rfl
  · ext (p | p) <;> rfl

def sylvester : Sylvester ℤ (WithTop T) where
  rk _ a t := ⟨rank τ 𝓛 φ a t, rank_nonneg τ 𝓛 φ a t⟩
  rk_zero _ a := NNReal.eq (rank_zero τ 𝓛 φ a)
  rk_mul _ b a s t _ h := ⟨rank_mul_le_left τ 𝓛 φ b a s t h, rank_mul_le_right τ 𝓛 φ a s t⟩
  rk_block _ _ a a' t t' w _ _ _ :=
    ⟨NNReal.eq ((rank_fromBlocks τ 𝓛 φ a a' t 0 t').trans (τ.r_fromBlocks φ _ _ _ _)),
      (τ.r_triangular φ _ _ _ _ _).trans (rank_fromBlocks τ 𝓛 φ a a' t w t').ge⟩

theorem rank_coe (h𝓛 : 𝓛.Nonempty) {l : κ → T} (hl : ∀ i, Below 𝓛 (l i)) (v : Matrix ρ κ ℤ) :
    rank τ 𝓛 φ (fun i => l i) v = τ.r φ v l := by
  have : Nonempty 𝓛 := h𝓛.coe_sort
  rw [rank, ← r_cols_eq τ φ v l (Prod.fst_surjective (β := 𝓛))]
  exact congrArg _ (funext fun p => copyTag_coe (hl p.1) p.2)

end AbcFoundations.TagRank
