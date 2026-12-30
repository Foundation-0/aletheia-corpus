module

public import AbcConjecture.Foundations.Tiling.NodeObjects.Images

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : NodeObjectPoint P B G)

theorem img_le_of_ne {S : Fam B Z' W' V' X'} {T : Fam B Z W V X} {y' : V' → P} {y : V → P} (h : Img S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : stepBy f κ c T ≠ 0 := fun h => h0 (by rw [h, fmap_zero])
  obtain ⟨-, -, x₀, -⟩ := fam_ne_zero.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.exists_tables x₀
  refine le_trans ?_ (ψ.step _ (step_stepBy f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := fam_ne_zero.1 h0
  exact fam_ne_zero.2 ⟨z, w, fun _ => x, hx⟩

def scal (B : Type) (c : ℚ) : Fam B Unit Unit Empty fun _ => Unit := Fam.ofTen B fun _ => c

theorem val_scal (c : ℚ) (y : Empty → P) : ψ.val (scal B c) y = 0 := ψ.onePlace _ _ fun u => u.elim

theorem img_scal_entry (T : Fam B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    Img (scal B (T z w x)) y₀ T y := by
  classical
  refine Img.trans ?_ (Img.close (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine Img.reads (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [scal, Fam.ofTen, Fam.close, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def entry (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : Fam B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem sum_entry (T : Fam B Z W V X) : T = ∑ i, entry i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [entry, Finset.sum_apply]

theorem img_entry_scal (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    Img (entry i c) y (scal B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.prod _ fun v _ => LocAt.loc (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [entry, fmap, kernelImage, stepBy, scal, Fam.ofTen, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem nonneg (T : Fam B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := fam_ne_zero.1 h0
  rw [← val_scal ψ (T z w x) Empty.elim]
  exact img_le_of_ne ψ (img_scal_entry T y _ z w x) (fam_ne_zero.2 ⟨default, default, default, h⟩)

theorem img_le {S : Fam B Z' W' V' X'} {T : Fam B Z W V X} {y' : V' → P} {y : V → P} (h : Img S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact nonneg ψ T y
  · exact img_le_of_ne ψ h h0

theorem img_eq {S : Fam B Z' W' V' X'} {T : Fam B Z W V X} {y' : V' → P} {y : V → P} (h : Img S y' T y)
    (h' : Img T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (img_le ψ h) (img_le ψ h')

theorem close_le (T : Fam B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (Fam.ofTen B (T.close u θ)) y ≤ ψ.val T y := img_le ψ (Img.close u θ)

theorem exp_sum_le {ι : Type} (t : Finset ι) (T : ι → Fam B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem sum_le (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → Fam B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := exp_sum_le ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem val_le (hG : 0 < G) (T : Fam B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := sum_le ψ hG (fun i => entry i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (img_le ψ (img_entry_scal i _ y Empty.elim)).trans (val_scal ψ _ _).le) (by rwa [← sum_entry])
  rwa [← sum_entry, zero_add] at this

theorem kronecker_ne_zero_of_ne_zero {Y : V → Type} {S : Fam B Z W V X} {T : Fam B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.kr T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := fam_ne_zero.1 hS
  obtain ⟨z', w', b, hb⟩ := fam_ne_zero.1 hT
  exact fam_ne_zero.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem img_product_familyTensor {Y : V → Type} [∀ v, Fintype (Y v)] (S : Fam B Z W V X) (T : Fam B Z' W' V Y) (y : V → P) :
    Img (S.kr T) y (familyTensor S T) (Sum.elim y y) :=
  Img.reads (.refl _) id (g := fun a => glue (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem img_familyTensor_product {Y : V → Type} [∀ v, Fintype (Y v)] (S : Fam B Z W V X) (T : Fam B Z' W' V Y) (y : V → P) :
    Img (familyTensor S T) (Sum.elim y y) (S.kr T) y :=
  Img.reads (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem img_push (h : V → V') (T : Fam B Z W V X) (y : V' → P) : Img (T.push h) y T (y ∘ h) :=
  Img.reads (.refl _) id (Reads.of_map (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem img_of_push (h : V → V') (T : Fam B Z W V X) (y : V' → P) : Img T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := fam_ne_zero.1 h0
  refine Img.reads (.refl _) id (g := fun a => spread h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases hv : h v = v'
    · simp only [spread, hv, ite_true]; exact H v (congrArg y hv)
    · simp only [spread, hv, ite_false]
  · simp [Fam.push, AbcFoundations.push, spread]

theorem val_familyTensor {S : Fam B Z W V X} {T : Fam B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (familyTensor S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := img_of_push (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := img_of_push (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.ne_zero hS) (r.ne_zero hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (img_eq ψ ?_ ?_) this
  · exact (l.familyTensor_right.trans r.familyTensor_left).trans (img_familyTensor_product ..)
  · exact (img_product_familyTensor ..).trans ((img_push ..).familyTensor_right.trans (img_push ..).familyTensor_left)

def prodF {n : ℕ} (T : Fin n → Fam B Z W V X) : Fam B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem prodF_ne_zero {n : ℕ} {T : Fin n → Fam B Z W V X} (h : ∀ i, T i ≠ 0) : prodF T ≠ 0 := by
  choose z w x hx using fun i => fam_ne_zero.1 (h i)
  exact fam_ne_zero.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem val_prodF {n : ℕ} (T : Fin n → Fam B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (prodF T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (nonneg ..)
    refine (img_le ψ ?_).trans (val_scal ψ 1 Empty.elim).le
    exact Img.reads (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [prodF, scal, Fam.ofTen]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (prodF_ne_zero fun i => h i.succ)]
    refine img_eq ψ ?_ ?_
    · refine Img.reads (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (Reads.of_map (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [prodF, Fin.prod_univ_succ]; rfl
    · refine Img.reads (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (Reads.of_map (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [prodF, Fin.prod_univ_succ]; rfl

theorem pow (T : Fam B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.pw n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (val_prodF ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.pw (n + 1) = 0 := by funext z w x; simp [h0, Fam.pw]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (val_prodF ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem exists_lim {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → NodeObjectPoint P B G) : ∃ ψ : NodeObjectPoint P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : Fam B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : Fam B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨nonneg (Ψ i) T y, val_le (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [NodeObjectPoint.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [NodeObjectPoint.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [NodeObjectPoint.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [NodeObjectPoint.onePlace _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end AbcFoundations.Tiling.NodeObjects
