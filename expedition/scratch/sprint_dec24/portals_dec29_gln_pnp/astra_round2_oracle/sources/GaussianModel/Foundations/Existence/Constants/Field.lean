import GaussianModel.Foundations.Existence.VonNeumannAlgebra.Image
import GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section
namespace GaussianFoundations.Existence.Modules
open Matrix Filter Topology
variable {N : Type} [Hermitian N] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mulVec_eq_zero [DecidableEq ι] {g : Matrix κ ι N} {v} : g *ᵥ v = 0 ↔ ∃ y, (1 - matrixRangeProjection gᴴ) *ᵥ y = v := by
  refine ⟨fun h => ⟨v, ?_⟩, by rintro ⟨y, rfl⟩; simp [Matrix.mul_sub]⟩
  have := matrixRangeProjection_mul_eq_zero (f := g) (y := replicateCol Unit v)
  simpa [← replicateCol_mulVec, h, sub_mulVec] using this

theorem exists_preimage (g : Matrix μ ι N) (f : Matrix μ κ N) : ∃ h : Matrix ι (ι ⊕ κ) N, ∀ v, (∃ y, f *ᵥ y = g *ᵥ v) ↔ ∃ z, h *ᵥ z = v := by
  classical
  have e (w : ι ⊕ κ → N) : f *ᵥ (w ∘ .inr) = g *ᵥ (w ∘ .inl) ↔ fromCols (-g) f *ᵥ w = 0 := by rw [fromCols_mulVec, neg_mulVec, neg_add_eq_zero, eq_comm]
  simp only [mulVec_eq_zero] at e
  exact ⟨(1 - matrixRangeProjection (fromCols (-g) f)ᴴ).submatrix .inl id, fun v =>
    ⟨fun ⟨y, h⟩ => ((e (Sum.elim v y)).1 h).imp fun z h => by ext i; exact congrFun h (Sum.inl i), by rintro ⟨z, rfl⟩; exact ⟨_, (e _).2 ⟨z, rfl⟩⟩⟩⟩

variable (N) in
abbrev lin : Lin where
  M := N
  IsSub {ι} X := ∃ (κ : Type) (_ : Fintype κ) (f : Matrix ι κ N), ∀ v, v ∈ X ↔ ∃ y, f *ᵥ y = v
  top {ι} _ := by classical let := Fintype.ofFinite ι; exact ⟨ι, this, 1, by simp⟩
  inf := by
    rintro ι _ X Y ⟨κ, _, f, a⟩ ⟨μ, _, g, b⟩
    have := Fintype.ofFinite ι
    obtain ⟨h, e⟩ := exists_preimage f g
    refine ⟨_, inferInstance, f * h, fun v => ?_⟩
    simp only [AddSubgroup.mem_inf, a, b, ← mulVec_mulVec]
    exact ⟨by rintro ⟨⟨y, rfl⟩, k⟩; exact ((e y).1 k).imp fun _ => congrArg _, by rintro ⟨z, rfl⟩; exact ⟨⟨_, rfl⟩, (e _).2 ⟨z, rfl⟩⟩⟩
  map := by
    rintro ι κ _ _ m X ⟨μ, _, f, a⟩
    have := Fintype.ofFinite ι
    exact ⟨μ, ‹_›, m.over N * f, by simp [a, Mat.app_eq_mulVec]⟩
  comap := by
    rintro ι κ _ _ m X ⟨μ, _, f, a⟩
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    obtain ⟨h, e⟩ := exists_preimage (m.over N) f
    exact ⟨_, inferInstance, h, by simp [a, Mat.app_eq_mulVec, e]⟩

def span (f : Matrix ι κ N) : (lin N).Sub ι := ⟨(AddMonoidHom.mk' f.mulVec f.mulVec_add).range, κ, ‹_›, f, fun _ => .rfl⟩

variable {f : Matrix ι κ N} {g : Matrix ι μ N} {p : Matrix ι ι N}

theorem mem_span {v} : v ∈ span f ↔ ∃ y, f *ᵥ y = v := .rfl

theorem exists_span (X : (lin N).Sub ι) : ∃ (κ : Type) (_ : Fintype κ) (f : Matrix ι κ N), X = span f :=
  let ⟨κ, i, f, e⟩ := X.isSub; ⟨κ, i, f, Lin.Sub.ext e⟩

theorem matrixRangeProjection_of_le (l : span f ≤ span g) : matrixRangeProjection g * f = f := by
  classical exact ext_of_mulVec_single fun j => let ⟨y, e⟩ := mem_span.1 (l (mem_span.2 ⟨Pi.single j 1, rfl⟩)); by rw [← mulVec_mulVec, ← e]; simp

theorem map_span (m : Mat ι μ) : (span f).map m = span (m.over N * f) := by ext; simp [mem_span, Mat.app_eq_mulVec]

variable (N) in
theorem exists_prerank : ∃ r : Prerank (lin N), ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ N), r.rank (span f) = mrank f := by
  classical
  have (ι : Type) [Finite ι] (X : (lin N).Sub ι) : ∃ r, ∀ {κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ N), X = span f → r = mrank f := by
    have i := Fintype.ofFinite ι
    obtain ⟨κ, _, f, rfl⟩ := exists_span X
    refine ⟨mrank f, fun {μ} j _ g e => ?_⟩
    obtain rfl := Subsingleton.elim i j
    exact (mrank_mono (matrixRangeProjection_of_le e.le)).antisymm (mrank_mono (matrixRangeProjection_of_le e.ge))
  choose r e using this
  replace e {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ N) := e ι _ f rfl
  refine ⟨⟨fun X => r _ X, ?_, fun {ι μ} _ _ m X => ?_, fun {ι} _ X Y l => ?_⟩, e⟩
  · rw [show (⊤ : (lin N).Sub Unit) = span (1 : Matrix Unit Unit N) by ext; simp [mem_span], e, mrank_proj (.one _)]; simp [mτ_apply]
  · have := Fintype.ofFinite ι; have := Fintype.ofFinite μ
    obtain ⟨κ, _, f, rfl⟩ := exists_span X
    have : span f ⊓ .ker m = span (f * (1 - matrixRangeProjection (m.over N * f)ᴴ)) := by
      ext v
      simp only [Lin.Sub.mem_inf, mem_span, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.app_eq_mulVec, ← mulVec_mulVec]
      constructor
      · rintro ⟨⟨y, rfl⟩, k⟩; rw [mulVec_mulVec, mulVec_eq_zero] at k; exact k.imp fun _ => congrArg _
      · rintro ⟨z, rfl⟩; exact ⟨⟨_, rfl⟩, by rw [mulVec_mulVec, mulVec_eq_zero]; exact ⟨z, rfl⟩⟩
    simp only [this, map_span, e, mrank_exact, sub_add_cancel]
  · have := Fintype.ofFinite ι
    obtain ⟨κ, _, f, rfl⟩ := exists_span X; obtain ⟨μ, _, g, rfl⟩ := exists_span Y
    simpa only [e] using mrank_mono (matrixRangeProjection_of_le l)

variable (N) in
def prerank : Prerank (lin N) := (exists_prerank N).choose

def cls (f : Matrix ι κ N) : (prerank N).Quot.Sub ι := (prerank N).proj (span f)

theorem rk_cls : rk (cls f) = mrank f := ((prerank N).rk_proj _).trans ((exists_prerank N).choose_spec f)

theorem excess_cls_eq_mrank [DecidableEq ι] : exc (cls f) (cls g) = mrank ((1 - matrixRangeProjection g) * f) := by
  have : span f ⊔ span g = span (fromCols f g) := by
    ext v; simp only [Lin.Sub.mem_sup, mem_span, exists_exists_eq_and, fromCols_mulVec]
    exact ⟨fun ⟨a, b, e⟩ => ⟨Sum.elim a b, e⟩, fun ⟨_, e⟩ => ⟨_, _, e⟩⟩
  rw [exc, rk_cls, cls, cls, ← Hom.map_sup, this, ← cls, rk_cls, ← mrank_sub_proj (matrixRangeProjection_of_le (le_sup_right.trans this.le)), mrank, mrank,
    matrixRangeProjection_congr (g := (1 - matrixRangeProjection g) * f) fun y => ?_]
  rw [← fromCols_zero, mul_fromCols, mul_fromCols, fromCols_ext_iff]; simp [Matrix.sub_mul]

theorem cls_le : cls f ≤ cls g ↔ matrixRangeProjection g * f = f := by classical rw [← excess_eq_zero₂, excess_cls_eq_mrank, mrank_eq_zero, Matrix.sub_mul, sub_eq_zero, Matrix.one_mul, eq_comm]

theorem cls_eq : cls f = cls g ↔ matrixRangeProjection f = matrixRangeProjection g := by
  rw [le_antisymm_iff, cls_le, cls_le]
  exact ⟨fun h => proj_antisymm (isProj_matrixRangeProjection f) (isProj_matrixRangeProjection g) (mul_matrixRangeProjection_eq.2 h.2) (mul_matrixRangeProjection_eq.2 h.1), fun h => ⟨by simp [← h], by simp [h]⟩⟩

theorem exists_cls (A : (prerank N).Quot.Sub ι) : ∃ p : Matrix ι ι N, IsStarProjection p ∧ A = cls p := by
  obtain ⟨X, rfl⟩ := (prerank N).proj_surjective A
  obtain ⟨κ, _, f, rfl⟩ := exists_span X
  exact ⟨_, isProj_matrixRangeProjection f, cls_eq.2 (matrixRangeProjection_proj (isProj_matrixRangeProjection f)).symm⟩

def act (g : Equiv.Perm Site) {ι : Type} [Finite ι] (X : (lin N).Sub ι) : (lin N).Sub ι :=
  ⟨X.group.map (AddMonoidHom.compLeft (move (N := N) g : N →+ N) ι), by
    obtain ⟨κ, i, f, e⟩ := X.isSub
    refine ⟨κ, i, f.map (move g), fun v => .trans ?_ ((EquivLike.surjective (move (N := N) g)).comp_left.exists).symm⟩
    simp only [AddSubgroup.mem_map, e, exists_exists_eq_and]; simp [funext_iff, mulVec, dotProduct]⟩

theorem mem_act {g} {ι : Type} [Finite ι] {X : (lin N).Sub ι} {v} : v ∈ act g X ↔ (fun i => (move g).symm (v i)) ∈ X :=
  ⟨by rintro ⟨v, h, rfl⟩; simpa using h, fun h => ⟨_, h, by ext; simp⟩⟩

theorem act_span (g) : act g (span f) = span (f.map (move g)) := Lin.Sub.ext fun v => by
  rw [mem_act, mem_span, mem_span]
  refine .trans ?_ ((EquivLike.surjective (move (N := N) g)).comp_left.exists).symm
  exact exists_congr fun y => by
    simp only [funext_iff]; refine forall_congr' fun i => ?_
    rw [← (EquivLike.injective (move (N := N) g)).eq_iff]; simp [mulVec, dotProduct]

variable (N) in
def action : SiteAction (lin N) where
  act g := .mk' (act g) (by intros; ext; simp [mem_act])
    (fun {ι κ} _ _ m X => by
      have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
      obtain ⟨μ, _, f, rfl⟩ := exists_span X
      simp only [map_span, act_span]; congr 1; ext; simp [mul_apply, Mat.over])
    (fun m X => by ext v; simp only [mem_act, Lin.Sub.mem_comap]; exact iff_of_eq (congrArg (· ∈ X) (funext (m.app_natural ((move (N := N) g).symm : N →+ N) v))))
  one X := Lin.Sub.ext fun _ => mem_act.trans (by rw [map_one]; rfl)
  mul g h X := show act _ _ = act _ (act _ _) from Lin.Sub.ext fun _ => by simp only [mem_act, map_mul]; rfl
  exists_fixed {ι} _ X := by
    have := Fintype.ofFinite ι
    obtain ⟨μ, _, f, rfl⟩ := exists_span X
    choose T _ c h using fun i j => Hermitian.mem_univ (f i j)
    exact ⟨⋃ i, ⋃ j, T i j, by simpa, fun g e => (act_span g).trans <| congrArg span <| ext fun i j => h i j g fun s m => e s (Set.mem_iUnion₂.2 ⟨i, j, m⟩)⟩

theorem rk_act {ι : Type} [Finite ι] (g) (X : (lin N).Sub ι) : rk ((prerank N).proj (act g X)) = rk ((prerank N).proj X) := by
  have := Fintype.ofFinite ι
  obtain ⟨μ, _, f, rfl⟩ := exists_span X
  rw [act_span, ← cls, ← cls, rk_cls, rk_cls, mrank_move]

instance : Sited (prerank N).Quot := (action N).sited (prerank N).proj (prerank N).proj_surjective rk_act

theorem perm_cls (g) : perm g (cls f) = cls (f.map (move g)) :=
  ((action N).sited_perm (prerank N).proj (prerank N).proj_surjective rk_act g _).trans (congrArg ((prerank N).proj ·) (act_span g))

theorem mem_of_on {S} (h : IsStarProjection p) : On S (cls p) → ∀ i j, p i j ∈ alg S := fun ⟨T, l, c, e⟩ i j => ⟨T, l, c, fun g f => by
  specialize e g f; rw [perm_cls, cls_eq, matrixRangeProjection_move, matrixRangeProjection_proj h] at e; exact congrFun₂ e i j⟩

theorem mem_span_proj (h : IsStarProjection p) {v} : v ∈ span p ↔ p *ᵥ v = v := ⟨fun m => by obtain ⟨y, rfl⟩ := mem_span.1 m; simp [h.1.eq], fun e => ⟨v, e⟩⟩

instance : Tensor (prerank N).Quot where
  rk_tens {ι κ} _ _ S A B o o' := by
    classical
    have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
    obtain ⟨p, h, rfl⟩ := exists_cls A; obtain ⟨q, k, rfl⟩ := exists_cls B
    have m := mem_of_on h o; have m' := mem_of_on k o'
    let P : Matrix (ι × κ) (ι × κ) N := .of fun a b => if a.2 = b.2 then p a.1 b.1 else 0
    let Q : Matrix (ι × κ) (ι × κ) N := .of fun a b => if a.1 = b.1 then q a.2 b.2 else 0
    have hP : IsStarProjection P := ⟨by ext a b; simp [P, mul_apply, Fintype.sum_prod_type, ← congrFun₂ h.1.eq a.1 b.1],
      by ext a b; simp [P, apply_ite star, eq_comm, IsHermitian.apply h.2]⟩
    have hQ : IsStarProjection Q := ⟨by ext a b; simp [Q, mul_apply, Fintype.sum_prod_type, ← congrFun₂ k.1.eq a.2 b.2],
      by ext a b; simp [Q, apply_ite star, eq_comm, IsHermitian.apply k.2]⟩
    have e a b : (P * Q) a b = p a.1 b.1 * q a.2 b.2 := by simp [P, Q, mul_apply, Fintype.sum_prod_type]
    have c : Commute P Q := ext fun a b => by rw [e, Hermitian.commute (m ..) (m' ..)]; simp [P, Q, mul_apply, Fintype.sum_prod_type]
    have : (span p).tens (span q) = span (P * Q) := by
      ext v
      rw [mem_span_proj (hP.mul hQ c)]
      trans P *ᵥ v = v ∧ Q *ᵥ v = v
      · simp [mem_span_proj h, mem_span_proj k, funext_iff, mulVec, dotProduct, P, Q, Fintype.sum_prod_type, forall_comm (α := κ) (β := ι)]
      · exact ⟨fun e => by rw [← mulVec_mulVec, e.2, e.1], fun e =>
          ⟨by rw [← e, mulVec_mulVec, ← mul_assoc, hP.1], by rw [← e, c.eq, mulVec_mulVec, ← mul_assoc, hQ.1]⟩⟩
    rw [show (cls p).tens (cls q) = cls (P * Q) by simp [cls, ← this, Lin.Sub.tens], rk_cls, rk_cls, rk_cls, mrank_proj (hP.mul hQ c), mrank_proj h, mrank_proj k]
    simp [mτ_apply, e, Hermitian.τ_mul (m ..) (m' ..), τ_eq_tr (IsHermitian.apply h.2 _ _), Fintype.sum_prod_type, Finset.sum_mul_sum]

instance : Complete (prerank N).Quot := ⟨fun {ι} _ => Metric.complete_of_cauchySeq_tendsto fun A t => by
  classical
  have := Fintype.ofFinite ι
  let C (p : CStarMatrix ι ι N) := cls (CStarMatrix.ofMatrix.symm p)
  have ex {p q} (k : IsStarProjection q) : exc (C p) (C q) = rank ((1 - q) * p) := by
    rw [excess_cls_eq_mrank, matrixRangeProjection_proj (p := CStarMatrix.ofMatrix.symm q) k, mrank_eq_rank]; rfl
  obtain ⟨p, h, rfl⟩ : ∃ p : ℕ → CStarMatrix ι ι N, (∀ n, IsStarProjection (p n)) ∧ A = fun n => C (p n) := by
    choose p h e using fun n => exists_cls (A n); exact ⟨p, h, funext e⟩
  clear_value C
  rw [Metric.cauchySeq_iff] at t
  obtain ⟨q, k⟩ := exists_conv (fun n => (h n).norm_le) <| Metric.cauchySeq_iff.2 fun ε e => (t (ε ^ 2 / 4) (by positivity)).imp fun i d m a n b => by
    have r : rank (p m - p n) ≤ dist (C (p m)) (C (p n)) := by
      rw [dist_eq_excess_add_excess, ex (h n), ex (h m), ← rank_star (_ * p n)]
      exact le_of_eq_of_le (congrArg rank (by simp [sub_mul, (h _).2.star_eq])) (rank_sub_le _ _)
    rw [dist_toL2, ← sq_lt_sq₀ (by simp) e.le, ← supp_mul (p m - p n)]
    refine (pow_le_pow_left₀ (nrm_nonneg _) (nrm_mul_le' ..) 2).trans_lt ?_
    grw [mul_pow, nrm_proj (isProj_supp _), ← rank, r, norm_sub_le, (h m).norm_le, (h n).norm_le]; linarith [d m a n b]
  refine ⟨C q, Metric.tendsto_atTop.2 fun ε e => (t (ε / 3) (by positivity)).imp fun i d m a => ?_⟩
  rw [dist_eq_excess_add_excess, ex (h m), ex (k.isProj (.of_forall h))]
  have h₁ := (((Conv.const (x := 1)).sub k).mul_const (p m)).rank_le (eventually_atTop.2 ⟨i, fun n b => ex (h n) ▸ (excess_le_dist₂ ..).trans (d m a n b).le⟩)
  have h₂ := (k.const_mul (1 - p m)).rank_le (eventually_atTop.2 ⟨i, fun n b => ex (h m) ▸ (excess_le_dist₂ ..).trans (d n b m a).le⟩)
  linarith⟩

end Modules

open Modules in
instance nonempty_constants (N : Type) [Hermitian N] : Nonempty (Constants N) := by
  have (ι : Type) (A : (prerank N).Quot.Sub ι) : ∃ q, ∀ [Fintype ι] {p : Matrix ι ι N}, IsStarProjection p → A = cls p → q = p := by
    obtain i | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fintype ι)
    · exact ⟨0, fun {j} => i.elim j⟩
    obtain ⟨q, k, rfl⟩ := exists_cls A
    refine ⟨q, fun {j} p h e => ?_⟩
    obtain rfl := Subsingleton.elim i j
    rwa [cls_eq, matrixRangeProjection_proj h, matrixRangeProjection_proj k] at e
  choose P e using this
  replace e {ι : Type} [Fintype ι] {p : Matrix ι ι N} (h : IsStarProjection p) := e ι _ h rfl
  refine ⟨(prerank N).Quot, P _, fun A => ?_, fun h => ⟨_, e h⟩, fun {ι κ} _ _ m A B => ?_, fun A => ?_, fun {ι} _ g A => ?_⟩
  on_goal 4 => have := Fintype.ofFinite ι
  all_goals obtain ⟨p, h, rfl⟩ := exists_cls A
  · rwa [e h]
  · obtain ⟨q, k, rfl⟩ := exists_cls B
    rw [e h, e k, cls, ← Hom.map_map, map_span, ← cls, cls_le, matrixRangeProjection_proj k]
  · simp [e h, rk_cls, mrank_proj h, mτ_apply, tr_def]
  · rw [perm_cls, e h, e (by rw [← matrixRangeProjection_proj h, ← matrixRangeProjection_move]; exact isProj_matrixRangeProjection _)]

end GaussianFoundations.Existence
