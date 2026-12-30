import PCurvature.Hull.Words.Defs

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Module Real NNReal

variable {F : Type} [Field F] [NumberField F] {m σ α Λ I J R X : Type} {b : ℝ} {W M : ℕ}

def resize [Fintype σ] [Semiring R] (M : ℕ) : Jet m σ W R →ₗ[R] Jet m σ M R where
  toFun x k := if h : ∀ s, (k.2 s : ℕ) < W then x (k.1, fun s => ⟨k.2 s, h s⟩) else 0
  map_add' x y := by ext k; by_cases h : ∀ s, (k.2 s : ℕ) < W <;> simp [h]
  map_smul' c x := by ext k; simp

section
variable [Fintype σ] [Semiring R]

theorem resize_apply (x : Jet m σ W R) (k) :
    resize M x k = if h : ∀ s, (k.2 s : ℕ) < W then x (k.1, fun s => ⟨k.2 s, h s⟩) else 0 := rfl

theorem resize_resize (h : W ≤ M) (x : Jet m σ W R) : resize W (resize M x) = x := by
  ext k
  simp [resize_apply, fun s => (k.2 s).2.trans_le h]

theorem comp_resize {S : Type} [Semiring S] (f : R →+* S) (x : Jet m σ W R) : f ∘ resize M x = resize M (f ∘ x) := by
  ext k
  simp [resize_apply, apply_dite f]

theorem forall_resize {P : R → Prop} (h0 : P 0) {x : Jet m σ W R} (h : ∀ k, P (x k)) (k) : P (resize M x k) := by
  rw [resize_apply]
  split_ifs
  exacts [h _, h0]

theorem norm_resize_le [Fintype m] [DecidableEq σ] (x : Jet m σ W ℂ) : ‖resize M x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 <| forall_resize (P := (‖·‖ ≤ ‖x‖)) (by simp) (norm_le_pi_norm x)

end

inductive Cut
  | share (c : ℝ≥0)
  | degree (d : ℝ≥0)
  | width (w : ℕ)

def Cut.eval (N M : ℕ) : Cut → ℕ
  | share c => ⌊(c : ℝ) * M⌋₊
  | degree d => ⌊(d : ℝ) * N⌋₊ + 1
  | width w => w * N

structure Stage (F α : Type) [Field F] where
  (N M : ℕ)
  const : α → 𝓞 F

def Stage.env (s : Stage F α) : Env F Cut α := ⟨1, Cut.eval s.N s.M, s.const⟩

def Stage.Names (s : Stage F α) (num : I → J → α) (den : α) (A : I → J → F) : Prop :=
  s.const den ≠ 0 ∧ ∀ i j, (s.const (num i j) : F) = s.const den * A i j

def late (F α : Type) [Field F] [NumberField F] (b : ℝ) : Filter (Stage F α) :=
  comap (·.N) atTop ⊓ comap (fun s => (s.M / s.N : ℝ)) (𝓝 b) ⊓ (⨅ K > 0, 𝓟 {s | K ∣ s.M}) ⊓
    ⨅ a, ⨅ ε > 0, 𝓟 {s | house (s.const a : F) ≤ exp (ε * s.N)}

theorem tendsto_late {l : Filter X} {s : X → Stage F α} : Tendsto s l (late F α b) ↔ Tendsto (fun x => (s x).N) l atTop ∧
    Tendsto (fun x => ((s x).M / (s x).N : ℝ)) l (𝓝 b) ∧ (∀ K > 0, ∀ᶠ x in l, K ∣ (s x).M) ∧
    ∀ a, ∀ ε > 0, ∀ᶠ x in l, house ((s x).const a : F) ≤ exp (ε * (s x).N) := by
  simp only [late, tendsto_inf, tendsto_comap_iff, tendsto_iInf, tendsto_principal, and_assoc]
  rfl

theorem boxes_lemma2 : Tendsto (·.N) (late F α b) atTop := (tendsto_late.1 tendsto_id).1

theorem boxes_lemma10 : Tendsto (fun s => (s.M / s.N : ℝ)) (late F α b) (𝓝 b) := (tendsto_late.1 tendsto_id).2.1

theorem boxes_lemma4 {K : ℕ} (h : 0 < K) : ∀ᶠ s in late F α b, K ∣ s.M := (tendsto_late.1 tendsto_id).2.2.1 K h

theorem boxes_lemma3 (a : α) {ε : ℝ} (h : 0 < ε) : ∀ᶠ s in late F α b, house (s.const a : F) ≤ exp (ε * s.N) :=
  (tendsto_late.1 tendsto_id).2.2.2 a ε h

theorem boxes_lemma8 (c : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ s in late F α b, |c * s.M - c * b * s.N| ≤ ε * s.N := by
  filter_upwards [(boxes_lemma10.const_mul c).eventually (eventually_abs_sub_lt _ h), boxes_lemma2.eventually_gt_atTop 0] with s hs hN
  have hN : (0 : ℝ) < s.N := mod_cast hN
  rw [show c * s.M - c * b * s.N = (c * (s.M / s.N) - c * b) * s.N by field_simp, abs_mul, abs_of_pos hN]
  gcongr

theorem late_le (c : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ s in late F α b, c ≤ ε * s.N :=
  ((tendsto_natCast_atTop_atTop.comp boxes_lemma2).const_mul_atTop h).eventually_ge_atTop c

theorem boxes_lemma7 {d : ℝ} (h : d < b) (c : ℝ) : ∀ᶠ s in late F α b, d * s.N + c ≤ s.M := by
  have h : 0 < (b - d) / 2 := by linarith
  filter_upwards [boxes_lemma8 1 h, late_le c h] with s h1 h2
  linarith [(abs_le.1 h1).1]

theorem boxes_lemma1 (hb : 0 < b) : Tendsto (·.M) (late F α b) atTop :=
  tendsto_atTop.2 fun n => (boxes_lemma7 hb n).mono fun s h => by simpa using h

theorem late_width {w : ℕ} (h : w < b) : ∀ᶠ s in late F α b, w * s.N ≤ s.M :=
  (boxes_lemma7 h 0).mono fun _ h => mod_cast h

theorem boxes_lemma9 (C : ℝ) (k : ℕ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ s in late F α b, C * (s.M : ℝ) ^ k ≤ exp (ε * s.N) := by
  have h1 := (isLittleO_pow_exp_pos_mul_atTop k h).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp (boxes_lemma2 (F := F) (α := α) (b := b)))
  filter_upwards [(((boxes_lemma10.pow k).const_mul C).mul h1).eventually_le_const (u := 1) (by simp), boxes_lemma2.eventually_gt_atTop 0] with s hs hN
  refine (div_le_one (exp_pos _)).1 (le_of_eq_of_le ?_ hs)
  simp only [Function.comp, div_pow]
  field_simp

variable [Fintype σ] [DecidableEq σ]

def Stage.act (s : Stage F α) (φ : F →+* ℂ) : Word F σ Cut α →+* End ℂ ((σ → Fin s.M) → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := σ → Fin s.M)).toRingHom.comp (φ.mapMatrix.comp (Word.eval s.env s.M))

theorem Stage.act_apply (s : Stage F α) (φ : F →+* ℂ) (w : Word F σ Cut α) (x) :
    s.act φ w x = ((Word.eval s.env s.M w).map φ).mulVec x := rfl

theorem mat_mulVec {γ : Type} [Fintype J] (e : Env F γ α) (T : Matrix I J (Word F σ γ α)) (x : Jet J σ M F) (i k) :
    (e.mat M T).mulVec x (i, k) = ∑ j, (Word.eval e M (T i j)).mulVec (fun l => x (j, l)) k := by
  simp [Matrix.mulVec, dotProduct, Env.mat, Fintype.sum_prod_type]

theorem Stage.mat_mulVec [Fintype J] (s : Stage F α) (φ : F →+* ℂ) (T : Matrix I J (Word F σ Cut α)) (x : Jet J σ s.M ℂ) (i k) :
    ((s.env.mat s.M T).map φ).mulVec x (i, k) = ∑ j, s.act φ (T i j) (fun l => x (j, l)) k := by
  simp [act_apply, Matrix.mulVec, dotProduct, Env.mat, Fintype.sum_prod_type]

theorem mat_mul {γ : Type} [Fintype J] (e : Env F γ α) (S : Matrix I J (Word F σ γ α)) (T : Matrix J Λ (Word F σ γ α)) :
    e.mat M (S * T) = e.mat M S * e.mat M T := by
  ext i j
  simp [Env.mat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

def push {γ : Type} [Fintype m] (T : Matrix Λ m (Word F σ γ α)) (R : Recipe F m σ γ α) : Recipe F Λ σ γ α := {R with out := T * R.out}

theorem hull_push {γ : Type} [Fintype m] (T : Matrix Λ m (Word F σ γ α)) (R : Recipe F m σ γ α) (e : Env F γ α) (a : ℝ) :
    (push T R).hull e M a = (R.hull e M a).map (e.mat M T).mulVecLin := by
  rw [Recipe.hull, Recipe.hull, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← mat_mul]
  rfl

end PCurvatureTheory.Hull.Boxes
