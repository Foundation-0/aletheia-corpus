module

public import AbcConjecture.Foundations.Spectral.PlacedFunctional
public import AbcConjecture.Foundations.Spectral.Extension.SpectralPoint

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations.Extend

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def mean (F : PFun P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : Placed (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.comap (Sum.elim id (σ ω))).val x

variable (F : PFun P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem mean_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : Placed (P ⊕ Z)) : 0 ≤ mean F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (PFun.nonneg _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem mean_push (x : Placed (P ⊕ Z)) : mean F w σ (at' (push x.y x.T) id) = mean F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.comap (Sum.elim id (σ ω))).push' x.y x.T id)

theorem mean_kronecker {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    mean F w σ (at' (kr S T) id) = mean F w σ (at' S id) + mean F w σ (at' T id) := by
  simp only [mean, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (PFun.mul _ S T id hS hT)

theorem mean_one : mean F w σ (at' (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.comap (Sum.elim id (σ ω))).unit (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : unitOn (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [unitOn]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem val_contraction_le [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (at' (TensorPlane.cj f W) id) ≤ F.val (at' W (Sum.elim id s)) := by
  refine le_trans ?_ (F.res (S := TensorPlane.lf Z (TensorPlane.cj f W)) (lf_cj_restriction f W) (Sum.elim id s))
  exact F.le_of_reads (Sum.elim id s) (TensorPlane.cj f W) (TensorPlane.lf Z (TensorPlane.cj f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem val_contraction_le_mean [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (at' (TensorPlane.cj f W) id) ≤ mean F w σ (at' W id) :=
  calc F.val (at' (TensorPlane.cj f W) id) = ∑ ω, w ω * F.val (at' (TensorPlane.cj f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (val_contraction_le F f W (σ ω)) (hw ω)

def meanBounds (w : Ω → ℝ) (G : ℝ) : Set (SpectralPoints.BundledTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (mean F w σ (at' b.1.f id) / G) ≤ b.2)}

theorem bounds_mean [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    Bounds (F.toSpectralPoint id G) (meanBounds F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (mean F w σ (at' (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [mean_one, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (mean F w σ (at' (kr b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [mean_kronecker F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold PFun.toSpectralPoint
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [TensorPlane.cj, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (val_contraction_le_mean F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem mul_log_toSpectralPoint {G : ℝ} (hG : 0 < G) (x : Placed P) :
    G * Real.log (F.toSpectralPoint id G (SpectralPoints.tn (push x.y x.T))) = F.val x := by
  have hx : F.val (at' (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold PFun.toSpectralPoint
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem ext_finite [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : PFun (P ⊕ Z), G.comap Sum.inl = F ∧ ∀ x, G.val x ≤ mean F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.g_nonneg (id : P → P)]
  obtain ⟨φ, hφ, hu, hlf⟩ := (bounds_mean F σ hw hw1 hs).exists_spectralPoint_extension (F.isSpectralPoint_toSpectralPoint id (by linarith) hs)
  obtain ⟨G, hG⟩ := PFun.exists_of_spectralPoint hφ
  refine ⟨G.scale _ hs.le, PFun.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← mul_log_toSpectralPoint F hs x, ← hlf]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (at' T x.y)) hT).trans (G.zero _)
      rw [PFun.scale_val, this, mul_zero]
      exact mean_nonneg F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
      have hle := hu (SpectralPoints.tn (push x.y x.T), Real.exp (mean F w σ (at' (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [PFun.scale_val, hG, ← le_div_iff₀' hs, ← mean_push,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.one_le _ t ht))]
      exact hle

end finite

structure FiniteExt (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, PFun Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : PFun Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.comap f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : PFun P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : PFun (P ⊕ Z), 𝒞 G ∧ G.comap Sum.inl = F ∧ ∀ x, G.val x ≤ mean F w σ x

theorem FiniteExt.part [Nonempty P] {𝒞 : ∀ {Q : Type}, PFun Q → Prop} (h𝒞 : FiniteExt w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : PFun (P ⊕ Z), 𝒞 G ∧
      (∀ x : Placed P, (∀ v, .inl (x.y v) ∈ s) → (G.comap Sum.inl).val x = F.val x) ∧
      ∀ x : Placed (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ mean F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.comap ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.comap τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.comap τ).comap Sum.inl).val x = (G.comap Sum.inl).val (at' x.T (ρ ∘ x.y)) := rfl
      _ = F.val (at' x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (at' x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have hv := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at hv
      · exact hρ p hv
      · simp [ι, τ, hv]
    exact congrArg (fun y => w ω * F.val (at' x.T y)) e

theorem eventually_places {Q : Type} (x : Placed Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem FiniteExt.limit [Nonempty P] {𝒞 : ∀ {Q : Type}, PFun Q → Prop} (h𝒞 : FiniteExt w 𝒞) (hmem : 𝒞 F) :
    ∃ G : PFun (P ⊕ Z), (∀ O, (∀ H : PFun (P ⊕ Z), 𝒞 H → H.Mod O) → G.Mod O) ∧ G.comap Sum.inl = F ∧
      ∀ x, G.val x ≤ mean F w σ x := by
  classical
  choose H hH hF hle using h𝒞.part F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have hev : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ mean F w σ x := fun x =>
    ((eventually_places x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, hmod⟩ := PFun.exists_ultralimit₂ 𝒰 H fun p q => ⟨_, (hev _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => hmod O (.of_forall fun s => h _ (hH s)), PFun.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (hev x)⟩
  refine tendsto_nhds_unique (hG (at' x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((eventually_places (at' x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem ext_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : PFun (P ⊕ Z), G.comap Sum.inl = F ∧ ∀ x, G.val x ≤ mean F w σ x :=
  have all : FiniteExt w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (ext_finite F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.limit F σ trivial).imp fun _ h => h.2

theorem ext_empty_mod [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : PFun (P ⊕ Z), (∀ O, F.Mod O → G.Mod O) ∧
    G.comap Sum.inl = F ∧ ∀ x, G.val x ≤ mean F w σ x := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp at hw1
  refine ⟨F.comap (Sum.elim id (σ ω₀)), fun O h => PFun.Mod.comap h _, PFun.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (PFun.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (at' x.T y)) (Subsingleton.elim ..)

theorem ext_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : PFun (P ⊕ Z), G.comap Sum.inl = F ∧ ∀ x, G.val x ≤ mean F w σ x :=
  (ext_empty_mod F σ hw1).imp fun _ h => h.2

end AbcFoundations.Extend
