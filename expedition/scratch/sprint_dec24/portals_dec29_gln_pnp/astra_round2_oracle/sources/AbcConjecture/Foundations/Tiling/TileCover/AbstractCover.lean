module

public import AbcConjecture.Foundations.Tiling.Hull
public import AbcConjecture.Foundations.Tiling.TileCover.UnitTensors

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def spare (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def partner (N' M : Type) [Fintype N'] [Fintype M] (q : Q → E2) (δ : ℝ) : End (N' × Unit) :=
  (End.plain N').mul (unitTensorEnd M q δ)

def Covers (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → E2) (δ : ℝ) (e' : End B) (e : End A) : Prop :=
  (push (e'.mul (End.plain N)) (spare φ)).Img (e.mul (partner N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem spare_injective {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (spare φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem covers_of_det {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → E2) {δ : ℝ}
    {e' : End B} {e : End A} {ψ' ψ} (he' : Det e' ψ') (he : Det e ψ)
    (hknow : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (hlab : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.w0 ≤ e.w0 + δ) : Covers φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (partner N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have know : ∀ β β', (∀ l, (e.mul (partner N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (hknow _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine img_of_select (spare_injective hφ) (he'.mul (Det.plain N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (unitTensorEnd M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((Det.plain N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.eq_of_ne h₁
    have h₂ := (Det.plain N').eq_of_ne h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := hknow _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (hlab l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases hlab l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [know β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [know β β' h]
  · change e'.w0 + 0 ≤ e.w0 + (0 + δ)
    rwa [add_zero, zero_add]

theorem rad_plain (A : Type) [Fintype A] : (End.plain A).rad = 0 := by simp [End.rad, End.plain]

private theorem rad_partner {q : Q → E2} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (partner N' M q δ).rad ≤ R := by
  rw [partner, End.rad_mul, rad_plain]
  exact max_le hR (Real.iSup_le (norm_unitTensorEnd_le hR hq δ) hR)

theorem ex_pencil_covers (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → E2} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → End B} {a' : ι → End B} {b : κ → End A} {a : ι → End A} (hb : ∀ k, Covers φ M q δ (b' k) (b k))
    (ha : ∀ i, Covers φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).rad ≤ R) (ra' : ∀ i, (a' i).rad ≤ R)
    (rb : ∀ k, (b k).rad ≤ R) (ra : ∀ i, (a i).rad ≤ R) (m : Matrix κ ι ℚ) :
    (pencil 1 b' a' m).ex F 1 ≤ (pencil 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (ex_pencil_mul F (s := 1) one_pos b' a' m (fun _ : Unit => End.plain N) (fun _ : Unit => End.plain N) 1
    hR rb' ra' (fun _ => (rad_plain N).trans_le hR) fun _ => (rad_plain N).trans_le hR).1
  have down := (ex_pencil_mul F (s := 1) one_pos b a m (fun _ : Unit => partner N' M q δ)
    (fun _ : Unit => partner N' M q δ) 1 hR rb ra (fun _ => rad_partner hR hq δ) fun _ => rad_partner hR hq δ).2
  have mid := WeightedPlacedTensor.Img.ex_le F (pencil_img (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (pair 1 (partner N' M q δ) (partner N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [partner, ex_pair_mul, ex_pair_plain F zero_le_one, one_mul]
    exact ex_pair_unitTensorEnd F hR hq δ one_pos
  rw [ex_pencil_one, ex_pair_plain F zero_le_one, mul_one, ex_pencil_push F (spare_injective hφ)] at up
  rw [ex_pencil_one] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (WeightedPlacedTensor.ex_nonneg _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def Near (R : ℝ) (e' e : End A) : Prop := ∃ f, e'.IsIdleExtension R f ∧ f.HullOf e

theorem Near.up {R : ℝ} {e' e : End A} (h : Near R e' e) (c : ℝ) : Near R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem Near.mul {R : ℝ} {e' e : End A} {f' f : End B} (h : Near R e' e) (h' : Near R f' f) :
    Near R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def CoversNear (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → E2) (δ R : ℝ) (e' : End B) (e : End A) : Prop :=
  ∃ f' f, e'.Img f' ∧ Covers φ M q δ f' f ∧ Near R f e ∧ f'.rad ≤ R ∧ f.rad ≤ R

theorem ex_pencil_coversNear (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → E2} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → End B} {a' : ι → End B} {b : κ → End A} {a : ι → End A} (hb : ∀ k, CoversNear φ M q δ R (b' k) (b k))
    (ha : ∀ i, CoversNear φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (pencil 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (pencil 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ hb₃ rb₁ rb₂ using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ ra₁ ra₂ using ha
  choose b₃ hb₃ hb₄ using hb₃
  choose a₃ ha₃ ha₄ using ha₃
  have h₁ := WeightedPlacedTensor.Img.ex_le F (pencil_img (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := ex_pencil_covers F hφ hR hq hb₂ ha₂ rb₁ ra₁ rb₂ ra₂ m
  have h₃ := expValue_pencil_le_of_idle F (s := 1) one_pos hR hb₃ ha₃ m
  have h₄ := ex_pencil_hull F (s := 1) one_pos hb₄ ha₄ m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (WeightedPlacedTensor.ex_nonneg _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem exists_embed_low {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem exists_embed_high {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end AbcFoundations.Tiling.TileCover
