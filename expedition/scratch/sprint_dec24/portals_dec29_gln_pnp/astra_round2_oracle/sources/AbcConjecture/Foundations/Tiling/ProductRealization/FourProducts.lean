module

public import AbcConjecture.Foundations.Tiling.ProductRealization.Steps

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub

variable {r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} {I I' : Finset Bit} (w : SymbolProductModel r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem isProd : IsProd w.A.r w.B.r w.r := w.mul

theorem belowC₁ {u : w.A.C} (hu : Src w.A u) (u' : w.B.C) : w.r.BelowC (u, u') (w.A.pc LeveledPartitionParty.zero, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [belowC_refl _, w.belowC₁ x b u' hx hσ]

theorem belowC₂ (u : w.A.C) {u' : w.B.C} (hu : Src w.B u') : w.r.BelowC (u, u') (u, w.B.pc LeveledPartitionParty.zero) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [belowC_refl _, w.belowC₂ x b u hx hσ]

theorem belowR₁ {τ : w.A.R} (hτ : Tgt w.A τ) (τ' : w.B.R) : w.r.BelowR (τ, τ') (w.A.pr LeveledPartitionParty.zero, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [belowR_refl _, w.belowR₁ x b τ' hx hσ]

theorem belowR₂ (τ : w.A.R) {τ' : w.B.R} (hτ : Tgt w.B τ') : w.r.BelowR (τ, τ') (τ, w.B.pr LeveledPartitionParty.zero) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [belowR_refl _, w.belowR₂ x b τ hx hσ]

theorem unit_rank_one {I : Finset Bit} (F : SymFactor r₀ I) :
    F.r.N (lev 0 fun _ => F.pr LeveledPartitionParty.zero) (lev 0 fun _ => F.pc LeveledPartitionParty.zero) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using unit_rank F Unit)

theorem embedding_fst_factor : Emb w.A w.r (fun u => (u, w.B.pc LeveledPartitionParty.zero)) fun τ => (τ, w.B.pr LeveledPartitionParty.zero) where
  shifts := w.shifts
  N_eq {ι κ} _ _ b a m := by
    have h := w.mul b a m (lev 0 fun _ : Unit => w.B.pr LeveledPartitionParty.zero) (lev 0 fun _ : Unit => w.B.pc LeveledPartitionParty.zero) 1
    rw [unit_rank_one, mul_one,
      ← w.r.reindex _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, lev]
    · funext i; simp [Tag.map, Tag.mul, lev]
    · ext k i; simp
  belowC _ hu := belowC₁ w hu _
  belowR _ hτ := belowR₁ w hτ _

theorem embedding_snd_factor : Emb w.B w.r (fun u => (w.A.pc LeveledPartitionParty.zero, u)) fun τ => (w.A.pr LeveledPartitionParty.zero, τ) where
  shifts := w.shifts
  N_eq {ι κ} _ _ b a m := by
    have h := w.mul (lev 0 fun _ : Unit => w.A.pr LeveledPartitionParty.zero) (lev 0 fun _ : Unit => w.A.pc LeveledPartitionParty.zero) 1 b a m
    rw [unit_rank_one, one_mul,
      ← w.r.reindex _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, lev]
    · funext i; simp [Tag.map, Tag.mul, lev]
    · ext k i; simp
  belowC _ hu := belowC₂ w _ hu
  belowR _ hτ := belowR₂ w _ hτ

variable {w} {ρ : LengthRealization w.r}
  (W : RealizationSubquotient ρ (w.A.pc LeveledPartitionParty.zero, w.B.pc LeveledPartitionParty.zero) (w.A.pr LeveledPartitionParty.zero, w.B.pr LeveledPartitionParty.zero))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, Src w.A (a i)) (ha' : ∀ i, Src w.B (a' i)) (hb : ∀ k, Tgt w.A (b k)) (hb' : ∀ k, Tgt w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem length_sum_tensor_kernel : FiniteLengthSystem.lg (M := W.N) ((cols q fun i => img W (a i, w.B.pc LeveledPartitionParty.zero)).tens
      (rows p' fun k => ker W (w.A.pr LeveledPartitionParty.zero, b' k))) =
    FiniteLengthSystem.lg (M := W.N) (cols q fun i => img W (a i, w.B.pc LeveledPartitionParty.zero)) *
      FiniteLengthSystem.lg (M := W.N) (rows p' fun k => ker W (w.A.pr LeveledPartitionParty.zero, b' k)) := by
  classical
  rw [(embedding_fst_factor w).length_cols₂ W ha, (embedding_snd_factor w).length_rows₂ W hb', tens_eq, left_cols, right_rows,
    length_image_inf_kernel (a := fun i : ι × μ' => (a i.1, w.B.pc LeveledPartitionParty.zero))
      (b := fun k : μ × κ' => (w.A.pr LeveledPartitionParty.zero, b' k.2)) (fun i => belowC₁ w (ha i.1) _)
      (fun k => belowR₂ w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) a q (fun _ => w.B.pr LeveledPartitionParty.zero) (fun _ => w.B.pc LeveledPartitionParty.zero) 1,
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) a q b' (fun _ => w.B.pc LeveledPartitionParty.zero) p', unit_rank, mul_sub]

include hb ha' in
theorem length_kernel_tensor_sum : FiniteLengthSystem.lg (M := W.N) ((rows p fun k => ker W (b k, w.B.pr LeveledPartitionParty.zero)).tens
      (cols q' fun i => img W (w.A.pc LeveledPartitionParty.zero, a' i))) =
    FiniteLengthSystem.lg (M := W.N) (rows p fun k => ker W (b k, w.B.pr LeveledPartitionParty.zero)) *
      FiniteLengthSystem.lg (M := W.N) (cols q' fun i => img W (w.A.pc LeveledPartitionParty.zero, a' i)) := by
  classical
  rw [(embedding_fst_factor w).length_rows₂ W hb, (embedding_snd_factor w).length_cols₂ W ha', tens_eq, left_rows, right_cols, inf_comm,
    length_image_inf_kernel (a := fun i : μ × ι' => (w.A.pc LeveledPartitionParty.zero, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr LeveledPartitionParty.zero)) (fun i => belowC₂ w _ (ha' i.2))
      (fun k => belowR₁ w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) (fun _ => w.A.pc LeveledPartitionParty.zero) 1
      (fun _ => w.B.pr LeveledPartitionParty.zero) a' q',
    IsProd.lev (isProd w) b (fun _ => w.A.pc LeveledPartitionParty.zero) p (fun _ => w.B.pr LeveledPartitionParty.zero) a' q', unit_rank, sub_mul]

include ha ha' in
theorem length_sum_tensor_sum : FiniteLengthSystem.lg (M := W.N) ((cols q fun i => img W (a i, w.B.pc LeveledPartitionParty.zero)).tens
      (cols q' fun i => img W (w.A.pc LeveledPartitionParty.zero, a' i))) =
    FiniteLengthSystem.lg (M := W.N) (cols q fun i => img W (a i, w.B.pc LeveledPartitionParty.zero)) *
      FiniteLengthSystem.lg (M := W.N) (cols q' fun i => img W (w.A.pc LeveledPartitionParty.zero, a' i)) := by
  classical
  rw [(embedding_fst_factor w).length_cols₂ W ha, (embedding_snd_factor w).length_cols₂ W ha', tens_eq, left_cols, right_cols]
  have h := FiniteLengthSystem.length_modular₂ (M := W.N)
    (cols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => img W (a i.1, w.B.pc LeveledPartitionParty.zero))
    (cols ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => img W (w.A.pc LeveledPartitionParty.zero, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => img W (a i.1, w.B.pc LeveledPartitionParty.zero))
      fun i : μ × ι' => img W (w.A.pc LeveledPartitionParty.zero, a' i.2)) =
      fun i => img W (joinTags (w.A.pc LeveledPartitionParty.zero) (w.B.pc LeveledPartitionParty.zero) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← cols_fromCols, e, subquotient_length_cols (by rintro (i | i); exacts [belowC₁ w (ha i.1) _, belowC₂ w _ (ha' i.2)]),
    rank_join w.shifts (isProd w) (pureCol _ ha q) (pureCol _ ha' q') (unit_rank _ μ) (unit_rank _ μ')
      (fun i => belowC₁ w (ha i)) fun u j => belowC₂ w u (ha' j),
    subquotient_length_cols (a := fun i : ι × μ' => (a i.1, w.B.pc LeveledPartitionParty.zero)) fun i => belowC₁ w (ha i.1) _,
    subquotient_length_cols (a := fun i : μ × ι' => (w.A.pc LeveledPartitionParty.zero, a' i.2)) fun i => belowC₂ w _ (ha' i.2),
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) a q (fun _ => w.B.pr LeveledPartitionParty.zero) (fun _ => w.B.pc LeveledPartitionParty.zero) 1,
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) (fun _ => w.A.pc LeveledPartitionParty.zero) 1
      (fun _ => w.B.pr LeveledPartitionParty.zero) a' q',
    unit_rank, unit_rank] at h
  linarith

include hb hb' in
theorem length_kernel_tensor_kernel : FiniteLengthSystem.lg (M := W.N) ((rows p fun k => ker W (b k, w.B.pr LeveledPartitionParty.zero)).tens
      (rows p' fun k => ker W (w.A.pr LeveledPartitionParty.zero, b' k))) =
    FiniteLengthSystem.lg (M := W.N) (rows p fun k => ker W (b k, w.B.pr LeveledPartitionParty.zero)) *
      FiniteLengthSystem.lg (M := W.N) (rows p' fun k => ker W (w.A.pr LeveledPartitionParty.zero, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => ker W (b k.1, w.B.pr LeveledPartitionParty.zero))
      fun k : μ × κ' => ker W (w.A.pr LeveledPartitionParty.zero, b' k.2)) =
      fun k => ker W (joinTags (w.A.pr LeveledPartitionParty.zero) (w.B.pr LeveledPartitionParty.zero) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(embedding_fst_factor w).length_rows₂ W hb, (embedding_snd_factor w).length_rows₂ W hb', tens_eq, left_rows, right_rows, ← rows_fromRows, e,
    subquotient_length_rows (by rintro (k | k); exacts [belowR₁ w (hb k.1) _, belowR₂ w _ (hb' k.2)]),
    rank_meet w.shifts (isProd w) (pureRow _ hb p) (pureRow _ hb' p') (unit_rank _ μ) (unit_rank _ μ')
      (fun k => belowR₁ w (hb k)) fun τ k => belowR₂ w τ (hb' k), ← Matrix.one_kronecker_one,
    IsProd.lev (isProd w) (fun _ => w.A.pr LeveledPartitionParty.zero) (fun _ => w.A.pc LeveledPartitionParty.zero) 1 (fun _ => w.B.pr LeveledPartitionParty.zero)
      (fun _ => w.B.pc LeveledPartitionParty.zero) 1, unit_rank, unit_rank]
  ring

theorem length_tensor_of_realized {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, Realized (F := w.A) (fun u => (u, w.B.pc LeveledPartitionParty.zero)) (fun τ => (τ, w.B.pr LeveledPartitionParty.zero)) W (U i))
    (hU' : ∀ i, Realized (F := w.B) (fun u => (w.A.pc LeveledPartitionParty.zero, u)) (fun τ => (w.A.pr LeveledPartitionParty.zero, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = cols q U) ∨ ∃ p, S = rows p U)
    (hT : (∃ q, T = cols q U') ∨ ∃ p, T = rows p U') : FiniteLengthSystem.lg (M := W.N) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := cols_realized hU q
    obtain ⟨a', q', ha', e'⟩ := cols_realized hU' q'
    rw [e, e']; exact length_sum_tensor_sum W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := cols_realized hU q
    obtain ⟨b', p', hb', e'⟩ := rows_realized hU' p'
    rw [e, e']; exact length_sum_tensor_kernel W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := rows_realized hU p
    obtain ⟨a', q', ha', e'⟩ := cols_realized hU' q'
    rw [e, e']; exact length_kernel_tensor_sum W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := rows_realized hU p
    obtain ⟨b', p', hb', e'⟩ := rows_realized hU' p'
    rw [e, e']; exact length_kernel_tensor_kernel W hb hb' p p'

def tagHom {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def Pairs (I I' : Finset Bit) : Type := {p : LeveledPartitionParty Bit × LeveledPartitionParty Bit // ChainPartitionOn I p.1 ∧ ChainPartitionOn I' p.2}

def pullSum (I I' : Finset Bit) (ρ₀ : LengthRealization r₀) :=
  ρ₀.pull (tagHom fun p : Pairs I I' => p.1.1.add p.1.2) (tagHom fun p : Pairs I I' => p.1.1.add p.1.2)

def pullPair (ρ : LengthRealization w.r) :=
  ρ.pull (tagHom fun p : Pairs I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tagHom fun p : Pairs I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def Pairs.zero (I I' : Finset Bit) : Pairs I I' := ⟨(LeveledPartitionParty.zero, LeveledPartitionParty.zero), chainPartyOn_zero_partition I, chainPartyOn_zero_partition I'⟩

theorem link (ρ₀ : LengthRealization r₀) (ρ : LengthRealization w.r) :
    Link (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) ⟨Pairs.zero I I', 0⟩ ⟨Pairs.zero I I', 0⟩
      (ρ₀.U ⟨LeveledPartitionParty.zero, 0⟩ ⊔ ρ₀.K ⟨LeveledPartitionParty.zero, 0⟩) (ρ₀.K ⟨LeveledPartitionParty.zero, 0⟩)
      (ρ.U ⟨(w.A.pc LeveledPartitionParty.zero, w.B.pc LeveledPartitionParty.zero), 0⟩ ⊔ ρ.K ⟨(w.A.pr LeveledPartitionParty.zero, w.B.pr LeveledPartitionParty.zero), 0⟩)
      (ρ.K ⟨(w.A.pr LeveledPartitionParty.zero, w.B.pr LeveledPartitionParty.zero), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (add_zero' LeveledPartitionParty.zero).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (add_zero' LeveledPartitionParty.zero).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : LengthRealization r₀} (m : Model0 ρ₀)

theorem same_step {x : LeveledPartitionParty Bit} (hx : x.Chain) (γ : ℝ → Pairs I I') (h₀ : γ 0 = Pairs.zero I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = partitionRay x y) (b : ℝ) :
    Same (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) ⟨Pairs.zero I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.cut ⟨(w.A.pr LeveledPartitionParty.zero, w.B.pr LeveledPartitionParty.zero), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := link ρ₀ ρ
  rw [← h₀] at L
  have e : (pullSum I I' ρ₀).cut ⟨γ 0, 0⟩ γ 0 b = partitionStep ρ₀ x 0 b := by
    rw [partitionStep, ← funext hγ, ← (add_zero' LeveledPartitionParty.zero).1, h₀]
    rfl
  have h := Link.cut (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem exists_same_fst_factor (h : Level0 r₀) {S : m.W.N.Sub μ} (hS : Basic (stepsOn LeveledPartitionParty.Chain m.F I) μ S) :
    ∃ S' : W.N.Sub μ, Same (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) ⟨Pairs.zero I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, Realized (F := w.A) (fun u => (u, w.B.pc LeveledPartitionParty.zero)) (fun τ => (τ, w.B.pr LeveledPartitionParty.zero)) W (U k)) ∧
        ((∃ q, S' = cols q U) ∨ ∃ p, S' = rows p U) := by
  refine Link.basic (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) (link ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : ChainPartitionOn I x := ⟨hx, hI⟩
  exact ⟨_, same_step W m hx (fun y => ⟨(partitionRay x y, LeveledPartitionParty.zero), hx'.chainPartyOn_partitionRay y, chainPartyOn_zero_partition I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (add_zero' _).1) b, (embedding_fst_factor w).realized_cut W h hx' b⟩

theorem exists_same_snd_factor (h : Level0 r₀) {T : m.W.N.Sub μ} (hT : Basic (stepsOn LeveledPartitionParty.Chain m.F I') μ T) :
    ∃ T' : W.N.Sub μ, Same (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) ⟨Pairs.zero I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, Realized (F := w.B) (fun u => (w.A.pc LeveledPartitionParty.zero, u)) (fun τ => (w.A.pr LeveledPartitionParty.zero, τ)) W (U k)) ∧
        ((∃ q, T' = cols q U) ∨ ∃ p, T' = rows p U) := by
  refine Link.basic (ρ := pullSum I I' ρ₀) (ρ' := pullPair ρ) (link ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : ChainPartitionOn I' x := ⟨hx, hI⟩
  exact ⟨_, same_step W m hx (fun y => ⟨(LeveledPartitionParty.zero, partitionRay x y), chainPartyOn_zero_partition I, hx'.chainPartyOn_partitionRay y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (add_zero' _).2) b, (embedding_snd_factor w).realized_cut W h hx' b⟩

end AbcFoundations.Tiling.ProductColumnRowCalculus
