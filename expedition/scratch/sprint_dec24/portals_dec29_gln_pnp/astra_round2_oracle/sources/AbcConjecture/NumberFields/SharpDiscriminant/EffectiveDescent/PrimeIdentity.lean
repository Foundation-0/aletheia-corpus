module
public import AbcConjecture.NumberFields.SharpDiscriminant.EffectiveDescent.Statements
public import AbcConjecture.NumberFields.Vojta.Cover.RootJets
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.SplitPointIdentity
public import AbcConjecture.NumberFields.SharpDiscriminant.DescentToRationals.PrimeIdentity

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc.Sized
open Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.Cover

def RootJetsAt (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, InSpan p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    InSpan p K n x c (WittVector.teichmuller p (θ.coeff 0)) → InSpan p K n x c (WittVector.teichmuller p u) →
    InSpan p K n x c' θ

def SplitPointIdentityAt (δ n cA : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (κ₀ k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : Tab (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : O K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.TableEntryRelations (cA * κ₀) (k2 cA κ₀ k) → T.vp.coeff 0 ≠ 0 →
    T.forms ⊆ Set.range r → R ∈ weightedDegreeLE p _ K 1 k → R ∈ weightedDegreeLE p _ K (Sum.elim 0 1) κ₀ →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ AbcNumberFields.V.Cover.jetSpan p K n r (2 * k2 cA κ₀ k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem rootJets_at (hs : SpanLaws) (G c n : ℕ) : RootJetsAt G c n (rootBound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg hroot hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, mulS, -, int, addneg, mulI, -⟩ := hs p K n η S x
  have inMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → InSpan p K n x a z → InSpan p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have zeroIn : ∀ a : ℕ, InSpan p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have powIn : ∀ {a : ℕ} {z : WittVector p S}, InSpan p K n x a z → ∀ m : ℕ,
      InSpan p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powJ : ∀ {a : ℝ} {y : S}, y ∈ jetSpan p K n x a → ∀ m : ℕ, y ^ m ∈ jetSpan p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact mulS _ _ _ _ ih hy
  have sumIn : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, InSpan p K n x C (f k)) →
      InSpan p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (InSpan p K n x C) (fun a b ha hb => (addneg C a b ha hb).1) (zeroIn C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ jetSpan p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powJ h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ jetSpan p K n x (rootBound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show rootBound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hθ' : InSpan p K n x (rootBound G c i) (lowPart θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [lowPart, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [lowPart, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hev : InSpan p K n x (c + G * rootBound G c i : ℕ) (g.eval (lowPart θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine sumIn _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact inMono (by gcongr) (mulI _ _ _ _ (hg k) (powIn hθ' k))
      have hid := coeff_eval_lowPart (j := i + 1) g θ (by omega)
      rw [hroot] at hid
      simp only [WittVector.zero_coeff] at hid
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hθj : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (lowPart θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hid.symm - θ.coeff (i + 1) * hD
      rw [hθj]
      refine Submodule.neg_mem _ ?_
      have hm := mulS _ _ _ _ (hu0 (i + 1) hj) (hev (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * rootBound G c i) ≤ rootBound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * rootBound G c i
        nlinarith [Nat.zero_le (rootBound G c i)]
      calc _ = ((c + (c + G * rootBound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c hj.le) (main j hj)

open AbcNumberFields.SharpDiscriminant.Loc.SplitPointIdentityOf in
theorem splitPointIdentity_at (hSL : SpanLaws) (hCI : ClearInverse) (hLag : Lagrange) (hTB : TraceBound) {δ n c₁ c₂ : ℕ}
    (hc₁ : RootJetsAt δ 2 n c₁) (hc₂ : RootJetsAt 1 (3 + δ * c₁) n c₂) : SplitPointIdentityAt δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ κ₀ k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE hOk hvp hforms hRk hRκ hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set vp0 := T.vp.coeff 0 with hvp0
  set k₂ := k2 (c₂ + 1) κ₀ k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.coefficientMap₄ a] (Sum.elim (T.y · a) fun v => ![T.th v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := family r t
  let u : A → Ω := fun _ => vp0⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, InSpan p K n x 1 (x l) := (hSL p K n _ _ x).2.2.2.1
  have hx' : ∀ o, InSpan p K n x' 1 (x' o) := (hSL p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, InSpan p K n x' c a → InSpan p K n x' c' b →
      InSpan p K n x' (c + c' : ℕ) (a * b) := (hSL p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, InSpan p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hteich : ∀ j, InSpan p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : InSpan p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, InSpan p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * vp0⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hteich j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => ofFun fun a => T.th i (T.s i a)
  have hpΘ : ∀ i a, proj a (Θ i) = T.th i (T.s i a) := fun i a => proj_ofFun _ a
  have hder : ∀ i τ, (derivative (∏ σ, (X - C (T.th i σ)))).eval (T.th i τ) = T.g' i τ := fun i τ => by
    have := hLag _ _ (T.th i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, Tab.g', ← this]
    simp
  have hΘ : ∀ i, InSpan p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.th i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * vp0⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegree_prod_le_card _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact inSpan_mono hSL (hconst l) (by norm_num)
    · refine ext_proj fun a => ?_
      rw [proj_eval, map_zero, hpΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (hOk.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply, derivative_map, proj_eval, hpΘ, hder]
      show (T.ia i a).coeff 0 * vp0⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact inSpan_mono hSL (hteich (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let lagW : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.lag i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (lagW i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (lagW i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => ofFun fun a => T.z i (T.s i a)
  have hpZ : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_ofFun _ a
  have hpL' : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval, hpΘ]; exact hLag _ _ (T.th i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval, hpΘ]; exact hLag _ _ (T.th i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, InSpan p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    inSpan_eval hSL x' _ (natDegree_map_le.trans ((natDegree_lagrange_le _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, InSpan p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    inSpan_eval hSL x' _ (natDegree_map_le.trans ((natDegree_lagrange_le _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZ : ∀ i, InSpan p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = vp0 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (hOk.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * vp0⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact inSpan_mono hSL (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact inSpan_mono hSL (((hSL p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact inSpan_mono hSL (inSpan_zero hSL x' 0) (by push_cast; positivity)
    · refine ext_proj fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hpL', hpL, hpZ]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_apply, hpL', WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * vp0⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * vp0⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_apply (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * vp0⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * vp0⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * vp0⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact inSpan_mono hSL (hmul' _ _ _ _ (hinv _) (inSpan_teich (hL i))) (by push_cast; linarith)
    · exact inSpan_mono hSL (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hv : InSpan p K n x 1 (WittVector.teichmuller p fun _ : A => vp0) := hx (.inr (.inl 1))
  have hclear := clear_mem hSL hCI hn x (fun _ => vp0) u (funext fun _ => mul_inv_cancel₀ hvp) hv Y (fun j => hx _)
    Z c₂ hZ R k κ₀ hRk hRκ
  have hqu := pow_mem hSL (coeff_zero_mem hn (hx (.inr (.inl 2)))) q
  have hvv := pow_mem hSL (coeff_zero_mem hn hv) (κ₀ * q)
  rw [pow_mul_inv] at hqu
  rw [Nat.cast_mul, mul_assoc, pow_mul_inv, mul_one] at hvv
  have hW := (hSL p K n _ _ x).2.2.1 _ _ _ _ ((hSL p K n _ _ x).2.2.1 _ _ _ _ hqu hvv) hclear
  obtain ⟨QW, hQW, hWeq⟩ := Submodule.mem_map.1 (mem_of_le hSL hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) κ₀,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * κ₀)]))
  have hWa : ∀ a, ev K _ x QW a = (T.coefficientMap₄ a).coeff 0 ^ q * vp0 ^ (κ₀ * q) * (vp0 ^ (c₂ * κ₀ * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_apply]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, family, proj_teich, t, st]
    · exact hpZ i a
  have htrace := trace_mem hSL hTB hn r t (fun a => (T.ep a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmap : (∏ a, (X - C (T.yy j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.ep a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmap, coeff_map, ← hl]
      exact coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := hforms (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.ep a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.yy j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l)) QW k₂ hQW
  obtain ⟨l₀, hl₀⟩ := hforms (Or.inl rfl)
  have hnv := pow_mem hSL (coeff_zero_mem hn ((hSL p K n _ _ r).2.2.2.1 l₀)) q
  rw [pow_mul_inv, hl₀] at hnv
  refine ⟨T.nv.coeff 0 ^ q * ∑ a, (T.ep a).coeff 0 ^ (q * k₂) * ev K _ x QW a,
    mem_of_le hSL ((hSL p K n _ _ r).2.2.1 _ _ _ _ hnv htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.coefficientMap₄ a).coeff 0 * T.β.coeff 0 * vp0 ^ ((c₂ + 1) * κ₀ + 1) := fun a => by
    rw [← (hOk.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeff_zero_pow]
  have hvpsum : vp0 = T.nv.coeff 0 * ∑ a, (T.ep a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff hOk.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * vp0 ^ q * ev K _ x QW a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have hfrob : (∑ a, (T.ep a).coeff 0 ^ k₂) ^ q = ∑ a, (T.ep a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * vp0 ^ q = c₀ * (T.nv.coeff 0 ^ q * ∑ a, (T.ep a).coeff 0 ^ (q * k₂)) by
    rw [hvpsum, mul_pow, hfrob]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open AbcNumberFields.SharpDiscriminant.Core in
theorem primeCls_of (hWittRoots : WittRoots) {δ n cA : ℕ} (hcA : SplitPointIdentityAt δ n cA) : PrimeClsAt δ n cA := by
  intro γ σ ν η ζ φ _ _ 𝒜 κ₀ k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW hmz hcert hholds hR1 hR2 hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (JetTheory.Kb p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (old (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ old
  have hcomp : (evB c x).comp up = evB c x' := evalAtParams_comp_rename c x old
  have hpoly : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (evB c x) t = evP c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have hCW : (universalClass 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hCmz : ∀ i, (universalClass 𝒜 δ f).mz i = (𝒜.mz (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCth : ∀ i, (universalClass 𝒜 δ f).th i = (𝒜.th (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCzz : ∀ i, (universalClass 𝒜 δ f).zz i = (𝒜.zz (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hCy : ∀ j, (universalClass 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have hCbe : (universalClass 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : evB c x (universalClass 𝒜 δ f).D = evB c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hβx : evB c x (universalClass 𝒜 δ f).β = x (slot f (.inr (.inr 1))) := evalAtParams_X_inr c x _
  have hunit : IsUnit (evB c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hDu, hvpu, hWsep, hmzsep⟩ := (hcert (WittVector p Ω) (evB c x)).1 hunit
  have hDu' : IsUnit (evB c x' 𝒜.D) := hDx ▸ hDu
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := hWittRoots p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hWmon : ((universalClass 𝒜 δ f).W.map (evB c x)).Monic := by
    rw [hCW]
    exact (𝒜.monic.1.map up).map _
  have hmzmon : ∀ i, (((universalClass 𝒜 δ f).mz i).map (evB c x)).Monic := by
    intro i
    rw [hCmz]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hΘi⟩ := roots _ hWmon hWsep
  choose ρ hρ hρi using fun i => roots _ (hmzmon i) (hmzsep i)
  have hdegW : ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree = 𝒜.W.natDegree := by
    rw [hCW, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hdegmz : ∀ i, (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree = (𝒜.mz (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hCmz, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree) := ⟨⟨0, by rw [hdegW]; exact hW⟩⟩
  have hΘroot : ∀ a, evP c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((universalClass 𝒜 δ f).W.map (evB c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, hCW, hpoly] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((universalClass 𝒜 δ f).th i).eval₂ (evB c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((universalClass 𝒜 δ f).mz i).map (evB c x)).eval (((universalClass 𝒜 δ f).th i).eval₂ (evB c x) (Θ a)) = 0 := by
      rw [eval_map, hCmz, hCth, hpoly, hpoly]
      exact (hholds (WittVector p Ω) x' (Θ a) hDu' (hΘroot a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (universalClass 𝒜 δ f).Spl (evB c x) (Fin ((universalClass 𝒜 δ f).W.map (evB c x)).natDegree)
      (fun i => Fin (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hΘi, hρi⟩, spl := ⟨hΘ, hρ⟩, th := hs }
  obtain ⟨T, r', hfits, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (evB c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hTvp, hTβ, hTz, hTa⟩ := hfits
  have hrr : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have hforms : T.forms ⊆ Set.range r := by
    rw [← hrr, hrange]
  have hvp0 : T.vp.coeff 0 ≠ 0 := by
    rw [hTvp]
    exact coeff_zero_ne_zero_of_isUnit hvpu
  have hcard : ∀ i, Fintype.card (Fin (((universalClass 𝒜 δ f).mz i).map (evB c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hdegmz]
    exact hmz i
  have hmain : ∀ a, ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (JetTheory.Kb p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnit_coeff_zero hDu') (fun j _ => by rw [hΘroot a]) ?_ ?_ ?_
    · intro j
      have h := (hTa a).2.2 j
      rw [hDx, hCy, hpoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : evB c x' 𝒜.D * T.z i (T.s i a) =
          evP c x' (evP c x' (Θ a) (𝒜.th (f.getD 𝒜.inf) i)) (𝒜.zz (f.getD 𝒜.inf) i) := by
        have h := (hTz i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((universalClass 𝒜 δ f).zz i).eval₂ (evB c x) (ρ i (s i a)) = _
        rw [← hs i a, hCzz, hCth, hpoly, hpoly]
      exact fun j _ => by rw [e]
    · have h := (hTa a).2.1
      rw [hDx, hCbe, hpoly] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hcA p (JetTheory.Kb p) Ω κ₀ k η ζ _ (Fin M) _ T r
    (ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hvp0 hforms hR1 hR2 hmain
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hTβ, hβx]
  rfl

def algConst (δ n : ℕ) : ℕ := rootBound 1 (3 + δ * rootBound δ 2 n) n + 1

theorem rootBound_le {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    rootBound G c n ≤ rootBound G' c' n' := by
  refine le_trans ?_ (rootBound_mono G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem algConst_le {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : algConst δ n ≤ algConst g g :=
  Nat.succ_le_succ (rootBound_le le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (rootBound_le hδ le_rfl hn)) 3) hn)

theorem primeCls_at (hSL : SpanLaws) (hCI : ClearInverse) (hLag : Lagrange) (hTB : TraceBound) (hW : WittRoots) (δ n : ℕ) :
    PrimeClsAt δ n (algConst δ n) :=
  primeCls_of hW (splitPointIdentity_at hSL hCI hLag hTB (rootJets_at hSL _ _ _) (rootJets_at hSL _ _ _))

end AbcNumberFields.SharpDiscriminant.Loc.Sized
