import GaussianModel.Foundations.CodesAndCurves.Rigidity.ImageSlopes
import GaussianModel.Foundations.Graphs.Heights.Main

noncomputable section
namespace GaussianFoundations.Rigid
open Finset Lin.Sub Sheaf Heights Filter Topology
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] [Places L] {Z : Flow} {c : Curve L Z} {φ : PartialRankEmbedding c.Alg K} {ι : Type} [Finite ι]
  {U : ℕ → Set Site} {k m d : ℕ} {a a' r t w μ : ℝ}

theorem exists_between {B : ℕ → K.Sub Unit} {G : Finset ℕ → K.Sub ι} (h : Letters U B) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m)
    (n : ∀ S, Neutral (G S)) (o : ∀ S, ∀ i ∉ S, On (U i)ᶜ (G S)) (j : ℕ) :
    let ℒ j := (pairs m j).sup fun p => G p.1 ⊓ (p.2.inf B).pow ι
    ∃ X, High ⊥ X (-(15 * a)) ∧ X ≤ ℒ j ∧ exc (ℒ (j + d)) X ≤ r * Nat.card ι := by
  have off {j p} (hp : p ∈ pairs m j) i (hi : i ∈ p.2) := o _ i (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi)
  refine ⟨(pairs m j).sup fun p => G p.1 ⊓ (pruned B (15 * a) p.2).pow ι,
    sup_induction (p := (High ⊥ · _)) (.self Bdl.bot _) (fun _ x _ y => by simpa using x.sup y) fun p hp => ?_,
    sup_mono_fun fun p _ => inf_le_inf_left _ fun _ x => mem_pow.2 fun i => h.pruned_le (mem_pow.1 x i), ?_⟩
  · have i : Indep (G p.1) (pruned B (15 * a) p.2) := (Indep.step .bot_left
      (Indep.of_apart (Class.finsetInf _ fun i hi => ⟨_, h.on i, off hp i hi⟩)) (isSubbundlePair_bot (h.isBundle_finset_inf _)) _).symm
    have A := adds_pow_sub (isSubbundlePair_bot (n p.1).1) (h.finiteHeight_pruned (w := 15 * a) (S := p.2))
    rw [bot_inf_eq] at A
    exact ⟨A.isSubbundlePair_tensor, by simpa using A.ge (slopesGe_neutral (n _) _) h.slopes_pruned⟩
  have := h.prune (p := false) (N := ⊤) (H := ⊥) (Y := (pairs m j).sup fun p => sheaf ((pruned B (15 * a) p.2).pow _) ⊓ sheaf (G p.1))
    P a0 ha (by simp) (by simp) bot_le (pairs m (j + d)) (·.2) (fun p => sheaf (G p.1))
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, le_top, fun i hi => lies_sheaf (off hp i hi)⟩)
    fun p hp T hT c => le_sup_of_le (swap_mem_pairs (subset_mem_pairs (swap_mem_pairs hp) hT c)) le_rfl
  simpa [gap, sat_sheaf (n _).1, sat_sheaf (Bdl.pow h.finiteHeight_pruned), sat_sheaf (Bdl.pow (h.isBundle_finset_inf _)), inf_comm] using this

theorem IsImage.prune (H : IsImage c.C.toClass φ) {B B' : ℕ → L.Sub Unit} (h : Alphabet c.σ U B) (h' : Alphabet c.σ U B') (alg : ∀ i, c.Alg (B' i))
    (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B' i) ≤ a / m ∧ Bdl (φ (B' i)) ∧ ht (φ (B' i)) ≤ a / m) {V} (v : c.Alg V) (w w₀ : ℝ) (j : ℕ) :
    let 𝒦 := span c.σ k w (pruned B w₀) (pruned B' (15 * a)) m
    ∃ X Y, High ⊥ X (-(15 * a)) ∧ c.Alg Y ∧ 𝒦 (j + d + d) ≤ Y ∧ exc (φ Y) X ≤ r * k ∧ exc X (φ V) ≤ r * k + exc (𝒦 j) V := by
  have const S := const_sec c.σ k w (sheaf (pruned B w₀ S))
  have alg' S := c.alg_of_const (const S)
  obtain ⟨X, x, l, e⟩ := exists_between ⟨h.disjoint, fun i => H.on (alg i) (h'.on i), fun i => (ha i).2.1⟩ P a0 (fun i => (ha i).2.2)
    (fun S => H.neutral (const S)) (fun S i n => H.on (alg' S) (On.mono (on_sec c.σ (lies_sheaf (h.on_pruned (h.subset_compl n))))
      (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))) (j + d)
  have A j : c.Alg (span c.σ k w (pruned B w₀) (·.inf B') m j) := by unfold span; in_class
  have E j : φ (span c.σ k w (pruned B w₀) (·.inf B') m j) =
      (pairs m j).sup fun p => φ (sec c.σ k w (sheaf (pruned B w₀ p.1))) ⊓ (p.2.inf fun i => φ (B' i)).pow _ := by
    simp (disch := (intros; in_class)) [span]
  simp only [← E, Nat.card_fin] at l e
  refine ⟨X, _, x, A _, h'.span_pruned_le _, e, ?_⟩
  grw [l, φ.exc_apply_apply (A _) v, ← h.exc_span_pruned_le (w := w) (w₀ := w₀) (j := j) h' P a0 fun i => (ha i).1]; exact excess_triangle₄ ..

variable [RegularDivisors L]

theorem IsImage.kernel (H : IsImage c.C.toClass φ) {B B' : ℕ → L.Sub Unit} {V : ∀ k, L.Sub (Fin k)} (ker : IsKernel c B B' t V μ) (t1 : t ≤ 1)
    (e : ∀ m, c.Expr (B m)) (e' : ∀ m, c.Expr (B' m)) (a0 : 0 < a) (a0' : 0 < a') (ha : ∀ m > 0, ht (B m) ≤ a / m)
    (ha' : ∀ m > 0, ht (B' m) ≤ a' / m ∧ Bdl (φ (B' m)) ∧ ht (φ (B' m)) ≤ a' / m) (l : 30 * a ≤ w) (hk : w ≤ k) :
    High ⊥ (φ (V k ⊓ c.σ.T k w)) (-(15 * a')) := by
  obtain ⟨S, cS, o⟩ := exists_on_family (Sum.elim B B')
  obtain ⟨g, cp, off⟩ := exists_copies ℕ Set.countable_empty cS c.σ.countable (by simp)
  have A {B : L.Sub Unit} (o : On S B) (e : c.Expr B) : Alphabet c.σ (g · '' S) fun i => perm (g i) B :=
    ⟨⟨cp.pairwise, fun _ => On.image o _, by simpa using c.isBundle_of_expr e⟩, fun i => (off i).subset_compl_left,
      fun _ => c.reg_of_alg (c.alg_perm.2 (c.alg_of_expr e))⟩
  have h m := A (o (.inl m)) (e m); have h' m := A (o (.inr m)) (e' m); have alg m := c.alg_of_expr (e' m)
  dsimp only [Sum.elim_inl, Sum.elim_inr] at h h'
  obtain ⟨m, d, r, hm, hd, hr, P⟩ := exists_prunes
  obtain ⟨j, hj⟩ : ∃ j : ℕ → ℕ, Tendsto (fun n => (j n : ℝ) / m n) atTop (𝓝 (1 - t)) := ⟨_, (tendsto_level t1).comp hm⟩
  have lim j hj := tendsto_iff_dist_tendsto_zero.1 (ker.tendsto (j := j) h h' alg a0 a0' ha (fun m p => (ha' m p).1) hm hd hr P hj l hk).2
  have T := ((lim j hj).const_mul 2).add ((lim (fun n => j n + d n + d n) (by simpa [add_div] using (hj.add hd).add hd)).add (hr.mul_const (4 * k : ℝ)))
  simp only [mul_zero, zero_mul, add_zero] at T
  have v := c.Alg.inf (ker.alg k) (c.alg_of_const (c.σ.const_T k w))
  generalize V k ⊓ c.σ.T k w = V at v T ⊢
  choose X Y x y le low up using fun n b => H.prune ((h (m n)).half b) ((h' (m n)).half b) (fun _ => c.alg_perm.2 (alg _)) (P n) a0'
    (fun i => by have k := ha' _ (P n).pos; rwa [half, H.map_perm _ (alg _), subbundle_perm_iff, ht_perm _ k.2.1, ht_perm _ (c.isBundle_of_expr (e' _))])
    v w (15 * a) (j n)
  refine .of_tendsto (Z := fun n => X n true ⊔ X n false) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (fun n => ?_) T))
    tendsto_const_nhds (.of_forall fun n => by simpa using (x n true).sup (x n false))
  have h₁ := excess_triangle₄ (φ V) (φ (Y n true ⊔ Y n false)) (X n true ⊔ X n false)
  grw [φ.exc_apply_apply v (c.Alg.sup (y n _) (y n _)), φ.map_sup (y n _) (y n _), excess_sup_sup, low, low, ← le, ← le, excess_le_dist₂ V, dist_comm] at h₁
  have h₂ b := (up n b).trans (add_le_add_right ((excess_mono₃ (le_sup (f := fun b => span c.σ k w (pruned (half b fun i => perm (g i) (B (m n))) (15 * a))
    (pruned (half b fun i => perm (g i) (B' (m n))) (15 * a')) (m n) (j n)) (mem_univ _)) le_rfl).trans (excess_le_dist₂ ..)) _)
  simp only [Fintype.univ_bool, sup_insert, sup_singleton] at h₂ ⊢
  rw [dist_eq_excess_add_excess]; linarith [h₂ true, h₂ false, excess_sup_le₂ (X n true) (X n false) (φ V)]

def Grows (φ : PartialRankEmbedding c.Alg K) (X : L.Sub ι) : Prop := ∃ C, ∀ z, Bdl (φ (c.tr z X)) ∧ ht (φ (c.tr z X)) ≤ C * Z.exp z

omit [Sheaves K] [RegularDivisors L] in
theorem IsImage.grows (H : IsImage c.C.toClass φ) (h : Grows φ (c.A 1)) {X : L.Sub ι} (e : c.Expr X) : Grows φ X := by
  refine (c.expr_le (P := c.Alg.sep (Grows φ) ⟨0, by simp⟩ ?_ ?_ ?_) (fun _ _ X k => ⟨c.alg_of_const k, 0, ?_⟩) (fun g u => ⟨by simp, ?_⟩) e).2
  · refine fun X Y x y ⟨C, k⟩ ⟨C', k'⟩ => ⟨C + C', fun z => ?_⟩
    rw [(c.tr z).map_inf x y, φ.map_inf (by simpa) (by simpa)]
    exact ⟨Bdl.inf (k z).1 (k' z).1, by linarith [ht_inf_le (k z).1 (k' z).1, k z, k' z]⟩
  · refine fun f X x ⟨C, k⟩ => ⟨C, fun z => ?_⟩
    rw [(c.tr z).map_map f x, φ.map_map f (by simpa)]; exact ⟨Bdl.map (k z).1, (ht_map_le f (k z).1).trans (k z).2⟩
  · refine fun f X x ⟨C, k⟩ => ⟨C, fun z => ?_⟩
    rw [(c.tr z).map_comap f x, φ.map_comap f (by simpa)]; exact ⟨Bdl.comap (k z).1, (ht_comap_le f (k z).1).trans (k z).2⟩
  · simp [k, (H.neutral k).1, (H.neutral k).2]
  · obtain ⟨C, h⟩ := h
    simp only [c.tr_code, one_mul] at h
    exact ⟨C * Z.exp u, fun z => by simpa [H.map_perm g (c.alg_code _), ht_perm g (h _).1, mul_assoc] using h (u * z)⟩

theorem IsImage.high_K [MovingDivisors c] [Graphs c] (H : IsImage c.C.toClass φ) (g : Grows φ (c.A 1)) : ∃ C > 0, ∀ {t h w : ℝ} {k : ℕ} (u),
    c.S.t₁ < t → t < c.S.γ → 0 < h → C * h ≤ w → w ≤ k → High ⊥ (φ (c.K k (h • Z.shift u (c.S.bump t)) ⊓ c.σ.T k w)) (-(C * h * Z.exp u)) := by
  obtain ⟨C', g⟩ := H.grows g c.expr_B
  obtain ⟨C, l, l'⟩ := exists_ge_ge c.S.C₀ C'
  have C0 := c.S.C₀_pos.trans_le l
  have E z := mul_pos C0 (Z.exp_pos z)
  have A (z : Z) m (p : m > 0) : let B := c.tr (low z m) c.B; ht B ≤ C * Z.exp z / m ∧ Bdl (φ B) ∧ ht (φ B) ≤ C * Z.exp z / m := by
    have := Z.exp_pos (low z m)
    rw [mul_div_assoc, ← exp_low z p]; exact ⟨(c.ht_B _).trans (by gcongr), (g _).1, (g _).2.trans (by gcongr)⟩
  refine ⟨30 * C, by positivity, fun {t h w k} u l l' p le hk => ?_⟩
  refine (H.kernel (isKernel_graph (((c.S.isProfile_bump l).shift u).smul p.le) fun _ F => F.cutsOut_shift l p u) (l'.le.trans c.S.γ_le_one)
    (fun _ => c.expr_tr _ c.expr_B) (fun _ => c.expr_tr _ c.expr_B) (E _) (E _) (fun m p => (A _ m p).1) (A _) ?_ hk).mono ?_ <;>
    simp only [Z.exp_mul, Z.exp_real, Real.exp_log p] <;> linarith [mul_pos p (E u)]

end GaussianFoundations.Rigid
