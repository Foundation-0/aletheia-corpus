module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Programs

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure FilteredAlphabet where
  W : Type
  [i1 : Fintype W] [i2 : Zero W]
  At : ℕ → ∀ Λ : Type, ((Λ → W) → WeightRing) → Prop
  ren : ∀ {i Λ Λ' f}, At i Λ f → ∀ r : Λ → Option Λ', At i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), At i Λ fun a => ind (a j = a k)
  cst : ∀ {i Λ} (c : WeightRing), c = 0 ∨ c = 1 → At i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → At i Λ f → At i' Λ f
  D : ℕ
  mo : ℕ
  lw : ℕ
  ep : ∀ {i Λ f}, At i Λ f → ∀ a, VariablesInRange 0 i (f a)
  nrm : ∀ {i Λ f}, At i Λ f → ∀ a, nrm D (f a) ≤ 2 ^ mo
  card : card W ≤ 2 ^ lw
attribute [instance] FilteredAlphabet.i1 FilteredAlphabet.i2
abbrev FilteredAlphabet.at (𝓕 : FilteredAlphabet) (i : ℕ) : WordAlphabet := ⟨𝓕.W, 𝓕.At i, 𝓕.ren, 𝓕.eq, 𝓕.cst⟩

structure SplittingSetting where
  𝓕 : FilteredAlphabet
  Lg : Type
  [fin : Fintype Lg]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : Ctx (Fin z) z
  P : SplittingParameters
  p : UseSizes
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (Lg → 𝓕.W) → WeightRing
attribute [instance] SplittingSetting.hz SplittingSetting.fin
abbrev SplittingSetting.toAlphabet (𝒜 : SplittingSetting) : WordAlphabet := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev SplittingSetting.W (𝒜 : SplittingSetting) := 𝒜.𝓕.W
abbrev SplittingSetting.At (𝒜 : SplittingSetting) := 𝒜.𝓕.At (𝒜.P.i₀ + 𝒜.k)
abbrev SplittingSetting.up (𝒜 : SplittingSetting) (c : ℕ) : SplittingSetting := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev SplittingSetting.next (𝒜 : SplittingSetting) (e : ℕ) : SplittingSetting := { 𝒜 with k := 𝒜.k + e }
def SplittingSetting.IsAdmissibleSplittingSetting (𝒜 : SplittingSetting) : Prop := 𝒜.𝓕.D = 𝒜.P.Fr.D ∧ 𝒜.P.Fr.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.mo + 𝒜.p.m + 3) + 𝒜.P.Fr.s ≤ 𝒜.P.h ∧ 𝒜.p.Fits 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def Good {R : Type} [Fintype R] (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j, cnt lab κ j ≤ σ₁

variable {𝒜 : SplittingSetting} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def IsSplittingState (𝒜 : SplittingSetting) (c N : ℕ) (Gd : (R → F) → Prop) (V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing)
    (Lk : (R → F) → (X → Λ → 𝒜.W) → WeightRing) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.Lg))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → WeightRing), card Λ ≤ 𝒜.Γ.sz c ∧ card C ≤ 𝒜.Γ.sz c ∧
    (∀ v i, IsLongObservable 𝒜.Γ c (st v i)) ∧ (∀ v j, IsLongObservable 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.At _ (op v j κ)) ∧
    (∀ κ, Gd κ → ∑ v, (nb (st v · κ ≠ none) + nb (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, ind (∀ i, Sat x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * Lk κ a

variable {Lk : (R → F) → (X → Λ → 𝒜.W) → WeightRing} {Gd : (R → F) → Prop} {V : (R → F) → (𝒜.Lg → 𝒜.W) → WeightRing}
lemma IsSplittingState.mono (h : IsSplittingState 𝒜 c N Gd V Lk) (hc : c ≤ c') (hN : N ≤ N') : IsSplittingState 𝒜 c' N' Gd V Lk := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (szl hc), h2.trans (szl hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (h6 κ hκ).trans hN, h7⟩
lemma IsSplittingState.up (h : IsSplittingState 𝒜 c N Gd V Lk) : IsSplittingState (𝒜.up c) 0 N Gd V Lk := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [Ctx.up, Ctx.sz]), h2.trans (by simp [Ctx.up, Ctx.sz]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma IsSplittingState.congr (h : IsSplittingState 𝒜 c N Gd V Lk) {Lk'} (e : ∀ ω a, Lk' ω a = Lk ω a) : IsSplittingState 𝒜 c N Gd V Lk' := by
  rwa [funext₂ e]
lemma cnt_inl_le (lab : R → Option (ℕ × Bool)) (lab' : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    cnt lab (fun r => ω (.inl r)) j ≤ cnt (Sum.elim lab lab') ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma Good.inl {σ₁ : ℕ} {lab : R → Option (ℕ × Bool)} {lab' : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : Good σ₁ (Sum.elim lab lab') ω) : Good σ₁ lab fun r => ω (.inl r) :=
  fun j => (cnt_inl_le lab lab' ω j).trans (h j)
lemma Good.zero (σ₁ : ℕ) (lab : R → Option (ℕ × Bool)) : Good σ₁ lab 0 := fun j => by simp [cnt]

private lemma nrm_local {𝓕 : FilteredAlphabet} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → WeightRing) (h : ∀ v j, 𝓕.At i _ (op v j)) (a : X → Λ → 𝓕.W) :
    nrm 𝓕.D ((∏ v, ind (t v) * ∏ j, op v j (a v)) * ind q) ≤ 2 ^ (card X * card C * 𝓕.mo) := by
  have node : ∀ v, nrm 𝓕.D (ind (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.mo) := fun v =>
    calc _ ≤ nrm 𝓕.D (ind (t v)) * nrm 𝓕.D (∏ j, op v j (a v)) := nrm_mul_le
      _ ≤ 1 * ∏ j, nrm 𝓕.D (op v j (a v)) :=
        mul_le_mul (nrm_ind_le _) (nrm_prod_le ..) (nrm_nonneg ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.mo :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => nrm_nonneg ..) fun j _ => 𝓕.nrm (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ nrm 𝓕.D (∏ v, ind (t v) * ∏ j, op v j (a v)) * nrm 𝓕.D (ind q) := nrm_mul_le
    _ ≤ (∏ v, nrm 𝓕.D (ind (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (nrm_prod_le ..) (nrm_ind_le _) (nrm_nonneg ..) (prod_nonneg fun _ _ => nrm_nonneg ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.mo)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => nrm_nonneg ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma card_terms (𝓕 : FilteredAlphabet) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem IsSplittingState.step {U B : Type} [Fintype U] [Fintype B] {lab : R → Option (ℕ × Bool)} (ok : 𝒜.IsAdmissibleSplittingSetting) (hk : 𝒜.k < 𝒜.km)
    (hR : Ref 𝒜.P 𝒜.k 𝒜.f lab V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → UseState → WeightRing) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → WeightRing)
    (hg : ∀ κ a u, Tri 𝒜.P.Fr.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, ind (∀ c, b (.inl c) = ind (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.sz c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : IsSplittingState 𝒜 c N (Good 𝒜.σ₁ lab) V fun κ a => ind (q κ a) * ∏ u, ind (I κ a u)) :
    ∃ V', Ref 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim lab fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      IsSplittingState (𝒜.next 1) c N (Good 𝒜.σ₁ (Sum.elim lab fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => ind (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, o1, o2, hAt, hN, hpin, hV⟩ := h
  obtain ⟨hD, hF, hc, hfit⟩ := ok
  let M : (R → F) → (𝒜.Lg → 𝒜.W) → (X → Λ → 𝒜.W) → WeightRing := fun κ x a =>
    (∏ v, ind (∀ i, Sat x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * ind (q κ a)
  have hep : ∀ κ x a, VariablesInRange 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (VariablesInRange.prod fun v _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun j _ => 𝒜.𝓕.ep (hAt v j κ) _)).mul (IsSignOrZero.ind _).ep
  have hXΛ : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have hnrm : ∀ x, ∑ κ, ∑ a, nrm 𝒜.P.Fr.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.mo)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.mo) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ nrm_local _ _ (op · · κ) (hAt · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.mo) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.mo) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_terms 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ hXΛ)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.Fr.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.sub le_rfl (by omega) (by omega)
  refine ⟨_, hR.step hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep hnrm (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) hfit, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => O.comp (o1 v i) Sum.inl,
    fun v j => O.comp (o2 v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (hAt ..),
    fun ω hω => hN _ hω.inl, fun ω => hpin _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma predicateCount_prod {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : nb p = ∑ a, nb fun b => p (a, b) := by
  simp only [predicateCount_eq_sum_ite, Fintype.sum_prod_type]
lemma predicateCount_sumType {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    nb p = nb (fun a => p (.inl a)) + nb fun b => p (.inr b) := by simp only [predicateCount_eq_sum_ite, Fintype.sum_sum_type]
lemma predicateCount_mono {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : nb p ≤ nb q :=
  predicateCount_le_of_surjOn id fun a ha => ⟨a, h a ha, rfl⟩

lemma sum_prod_eq_sum_prod_placed {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → WeightRing) (T' : X × S → (U → W) → WeightRing)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = ind (∀ u, w u = d))
    (G : (Y → U → W) → WeightRing) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_cells, ← sum_place (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_ind,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_placement_le {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma IsSplittingState.place {S : Type} [Fintype S] (h : IsSplittingState 𝒜 c N Gd V Lk) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, IsShortObservable 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    IsSplittingState 𝒜 (card S + c + 2 * c' + 414) N Gd V fun ω (a : X' → S × Λ → 𝒜.W) =>
      Lk ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.sz c → card S * m ≤ 𝒜.Γ.sz (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((mul_size_le_size_add _).trans (szl (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).ite (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).ite (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (h6 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [WordAlphabet.comp (𝓦 := 𝒜.toAlphabet) (h5 ..) _, 𝒜.𝓕.cst 1 (.inr rfl)]
  ·
    simp only [predicateCount_prod, ← sum_add_distrib]
    refine sum_placement_le _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (predicateCount_mono fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [h8, sum_prod_eq_sum_prod_placed 0 _ (hi κ) (fun v w => ind (∀ i, Sat x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => ind (∀ i,
      Sat x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, Sat]]
    simp only [prod_mul_distrib, prod_ind, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q Ow Vt P : Type} [Fintype Q] [Fintype Ow] [Fintype Vt] [Fintype P] {en : P → Bool → Vt} {c₁ c₂ : ℕ}
def Go' {𝓦 : WordAlphabet} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (Vt → Λ → 𝓦.W) → WeightRing)
    (g' : (Vt → Λ ⊕ U → 𝓦.W) → Prop) (lv : Vt → U → Prop) (op : Vt → C → (Λ ⊕ U → 𝓦.W) → WeightRing) : Prop :=
  (∀ v c, 𝓦.At _ (op v c)) ∧ ∑ v, (nb (lv v) + nb (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : Vt → U → 𝓦.W, (∏ v, ind (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * ind (g' fun v => Sum.elim (x v) (y v))
lemma IsSplittingState.rw1 {U C' : Type} [Fintype U] [Fintype C'] (hU : IsSmallType 𝒜.z c₂ U) (hC : IsSmallType 𝒜.z c₂ C')
    (vt : Q → Vt → Ow → X) (hv : ∀ q v, (vt q v).Injective)
    {g : Q → Ow → (R → F) → (Vt → Λ → 𝒜.W) → WeightRing} {g' : Q → Ow → (R → F) → (Vt → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → Ow → (R → F) → ℕ}
    {lv : Q → Ow → (R → F) → Vt → U → Prop} {op' : Q → Ow → (R → F) → Vt → C' → (Λ ⊕ U → 𝒜.W) → WeightRing}
    (o1 : ∀ q o v u, IsShortObservable 𝒜.Γ c₁ (lv q o · v u)) (o2 : ∀ q o v u, IsShortObservable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, Go' (𝓦 := 𝒜.toAlphabet) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, Gd ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : IsSplittingState 𝒜 c N Gd V fun ω a => Lk ω a * ∏ q, ∏ o, g q o ω fun v => a (vt q v o)) :
    IsSplittingState 𝒜 (c + card (Q × Vt) + c₁ + c₂ + 2) (N + N') Gd V
      fun ω (a : X → Λ ⊕ (Q × Vt) × U → 𝒜.W) => Lk ω (fun x l => a x (.inl l)) *
        ind (∀ q o, g' q o ω fun v l => a (vt q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let pl : (Q × Ow) × Vt → X × Q × Vt := fun s => (vt s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : vt q v o = vt q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [hv _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.sz c → IsSmallType 𝒜.z c₂ B →
      card (A ⊕ (Q × Vt) × B) ≤ 𝒜.Γ.sz (c + card (Q × Vt) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (sza a (le_trans ((IsSmallType.cst _).prod b) pow_le_size₂)).trans (szl (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × Vt → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → WeightRing),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have L3 : ∀ y, (∀ u, IsShortObservable 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, IsShortObservable 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.At _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨o1 _ _ _, o2 _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => IsShortObservable.const _, fun _ => IsShortObservable.const _, fun _ _ => 𝒜.𝓕.cst 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × Vt) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((L3 _).1 _).map fun p => if p then some none else none).isLongObservable_of_isShortObservable.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [IsLongObservable.mono (O.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((L3 _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).isLongObservable_of_isShortObservable.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [WordAlphabet.comp (𝓦 := 𝒜.toAlphabet) (h5 ..) _, WordAlphabet.comp (𝓦 := 𝒜.toAlphabet) ((L3 _).2.2 _ _) _]
  ·
    simp only [predicateCount_sumType, predicateCount_prod (α := Q × Vt), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (predicateCount_mono fun j => mt fun e => by rw [e]; rfl)) (h6 κ hκ)) (le_trans (sum_placement_le pl hi (fun s =>
      nb (lv s.1.1 s.1.2 κ s.2) + nb (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (predicateCount_mono (by simp)) (predicateCount_mono fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × Vt) × U → 𝒜.W) → WeightRing,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [h8, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : Ow) => _), ← sum_pi_prod, ← sum_curry]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := sum_prod_eq_sum_prod_placed 0 pl hi _ (fun s w => ind (∀ u, ¬ (L s ω).1 u → w u = 0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × Ow, ind (g' s.1 s.2 ω fun v => Sum.elim (a (vt s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × Ow), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have e3 : ∀ (p : Prop) w, Sat x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, Sat]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, e3, ← ind_mul, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × Vt), Prod.forall (α := Q × Vt), ← prod_ind (X := Q × Vt),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := Ow), ← prod_ind (X := Q), ← prod_ind (X := Ow), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => ind (g' q o ω w))
    (funext fun v => e2 (vt q v o) (q, v))]
  ring

lemma IsSplittingState.rw0 {U C' : Type} [Fintype U] [Fintype C'] (hU : IsSmallType 𝒜.z c₂ U) (hC : IsSmallType 𝒜.z c₂ C')
    (vt : Q → Vt → Ow → X) (hv : ∀ q v, (vt q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → Ow → (R → F) → (Vt → Λ → 𝒜.W) → WeightRing} {ld : Q → Ow → (R → F) → P → ℕ} {m : Q → Ow → (R → F) → ℕ}
    {lv : Q → Ow → (R → F) → Vt → U → Prop} {op' : Q → Ow → (R → F) → Vt → C' → (Λ ⊕ U → 𝒜.W) → WeightRing}
    (o1 : ∀ q o v u, IsShortObservable 𝒜.Γ c₁ (lv q o · v u)) (o2 : ∀ q o v u, IsShortObservable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, IsStaticGadget (𝓦 := 𝒜.toAlphabet) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, Gd ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : IsSplittingState 𝒜 c N Gd V fun ω a => Lk ω a * ∏ q, ∏ o, g q o ω fun v => a (vt q v o)) :
    IsSplittingState 𝒜 (c + card (Q × Vt) + c₁ + c₂ + 2) (N + N') Gd V
      fun ω (a : X → Λ ⊕ (Q × Vt) × U → 𝒜.W) => Lk ω (fun x l => a x (.inl l)) *
        ind (∀ q o, NetworkCondition en (ld q o ω) fun v s => a (vt q v o) (.inr ((q, v), cl s))) :=
  IsSplittingState.rw1 (g' := fun q o ω w => NetworkCondition en (ld q o ω) fun v s => w v (.inr (cl s))) hU hC vt hv o1 o2 hg hm h

lemma IsSplittingState.rw {T : Type} (vt : Q → Vt → Ow → X) (hv : ∀ q v, (vt q v).Injective)
    {ν : Q → Ow → (R → F) → T} (hν : ∀ q o, IsShortObservable 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (Vt → Λ → 𝒜.W) → WeightRing) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      IsRoutedProgram (𝓦 := 𝒜.toAlphabet) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, Gd ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : IsSplittingState 𝒜 c N Gd V fun ω a => Lk ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (vt q v o)) :
    IsSplittingState 𝒜 (c + card (Q × Vt) + c₁ + card P + 5) (N + card Vt * N') Gd V
      fun ω (a : X → Λ ⊕ (Q × Vt) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => Lk ω (fun x l => a x (.inl l)) *
        ind (∀ q o, NetworkCondition en (ld q (ν q o ω)) fun v s => a (vt q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : Vt → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      IsStaticGadget (𝓦 := 𝒜.toAlphabet) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card Vt * m q n) en (ld q n) (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.out (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact IsSplittingState.rw0 (((IsSmallType.cst P).prod IsSmallType.fin).sum IsSmallType.fin) (IsSmallType.fin.mono (by omega)) vt hv _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end AbcFoundations.Diagonal.Splitting
