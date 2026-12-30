module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Rewriting.Pushforward

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def Pre [Val] (Fr : Frame) (i c : ℕ) (p : BoxParameters) [Fintype ι] (f : (Bits T → ι → F) → WeightRing)
    (g : (Bits T → κ → F) → WeightRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (Bits T → ι ⊕ A → F) → WeightRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    IsSingleAdviceNet p.s p.α L ∧ (∀ x, nrm Fr.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VariablesInRange 0 (i + p.ep) (L x)) ∧ (∀ k, Lit (r · k)) ∧
    ∀ h, RewritesAtCenter Fr h i p.ep c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : Bits T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma literal_comp₂ {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : Lit φ) (hr : ∀ k, Lit (r · k)) :
    Lit fun x => φ (r x) := by
  obtain ⟨k, ψ, e⟩ := hφ
  simpa only [e] using (hr k).map ψ

private lemma card_new_le {A : Type} [Fintype A] {a : ℕ} (h : card A ≤ a) :
    card (Bits T → A → F) ≤ 2 ^ (a * 2 ^ T) := by
  have : card (Bits T → A → F) = 2 ^ (card A * 2 ^ T) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
  rw [this]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ h)

private lemma sum_nrm_new_le {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (Bits T → A → F) → WeightRing}
    (hw : ∀ u, nrm D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, nrm D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  rw [add_mul]
  exact sum_nrm_le_card (card_new_le h) hw

private lemma two_pow_mul_le {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ h)

private lemma RewritesAtCenter.under_unit {Fr : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → WeightRing} (H : RewritesAtCenter Fr h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → WeightRing)
    (r : Z' → A → Z) (he : ∀ z y, VariablesInRange 0 i (M z y)) (hn : ∀ z, ∑ y, nrm Fr.D (M z y) ≤ 2 ^ m) :
    RewritesAtCenter Fr h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) :=
  (H.under (T' := Unit) (fun z _ _ => M z) (fun z _ _ => r z) (fun z _ _ => he z) fun z _ _ => hn z).faces
    (Equiv.punitProd Unit).symm

private lemma Box.mono_eq [Val] [Fintype ι] {Fr : Frame} {h i : ℕ} {p q : BoxParameters} {f : (Bits T → ι → F) → WeightRing}
    (H : Box Fr h i p f) (h0 : p.ep = q.ep) (e : p.EntrywiseLe q) : Box Fr h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3, e4⟩ := e
  refine ⟨S, _, B, hS.trans e4, hB.mono e2 e3 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_le e1), h0 ▸ (hn x).2⟩, fun c hc => h0 ▸ hR c ?_⟩
  have := Nat.mul_le_mul_right (2 ^ T) e1
  omega

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {Fr : Frame} {i c c' s α a : ℕ} {p q : BoxParameters}
  {f : (Bits T → ι → F) → WeightRing} {g : (Bits T → κ → F) → WeightRing} {k : (Bits T → κ' → F) → WeightRing}
lemma Pre.mono (H : Pre Fr i c p f g) (hc : c' ≤ c) (h0 : p.ep = q.ep) (h : p.EntrywiseLe q) : Pre Fr i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨-, e1, e2, e3, e4⟩ := h
  exact ⟨A, _, L, r, hA.trans e4, hL.mono e2 e3 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_le e1), h0 ▸ (hn x).2⟩, hr, fun h => h0 ▸ (hR h).mono hc⟩

lemma Pre.of (H : CRed s α a f g) : Pre Fr i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  exact ⟨A, _, L, r, hA, HasAdviceCoverNet.lift' (V := Val.nil) (fun t => Empty.elim t) hL,
    fun x => ⟨by simpa using (hs x).nrm_le, (hs x).ep⟩, hr,
    fun h => (RewritesAtCenter.refl _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma Pre.trans (H : Pre Fr i c p f g) (H' : Pre Fr (i + p.ep) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    Pre Fr i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let fst (x : ι ⊕ A ⊕ A' → F) (j : ι ⊕ A) : F := x (j.map id .inl)
  let snd (x : ι ⊕ A ⊕ A' → F) : κ ⊕ A' → F := Sum.elim (r (fst x)) fun j => x (.inr (.inr j))
  have fst_elim z u v : fst (Sum.elim z (Sum.elim u v)) = Sum.elim z u := by ext (j | j) <;> rfl
  have snd_elim z u v : snd (Sum.elim z (Sum.elim u v)) = Sum.elim (r (Sum.elim z u)) v := by
    simp only [snd, fst_elim, Sum.elim_inr]
  have lit_snd : ∀ j, Lit (snd · j) := by
    rintro (j | j)
    exacts [(hr j).ren _, .var _]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => fst (x g)) * L' fun g => snd (x g), fun x => r' (snd x), ?_,
    (hL.adviceCoverNet_rename _).mul (hL'.comp snd lit_snd), fun x => ⟨?_, ?_⟩, fun j => literal_comp₂ (hr' j) lit_snd, fun h => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · exact (nrm_mul_le_pow (hn _).1 (hn' _).1).trans (le_of_eq (by rw [← add_mul]; rfl))
  · show VariablesInRange 0 (i + (p.ep + q.ep)) _
    rw [← add_assoc]
    exact ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hn' _).2
  · have second := (hR' h).under_unit
      (fun (z : Bits T → ι → F) (u : Bits T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun z u g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_nrm_new_le hA fun u => (hn _).1
    refine ((hR h).trans second).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    simp only [sum_sum_fun, fst_elim, snd_elim, mul_sum, mul_assoc]

lemma Pre.both (H : Pre Fr i c p f g) (hk : ∀ x, IsSignOrZero (k x)) : Pre Fr i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let own (x : (κ' ⊕ ι) ⊕ A → F) (j : ι ⊕ A) : F := x (j.map .inr id)
  have own_elim z u : own (Sum.elim z u) = Sum.elim (fun j => z (.inr j)) u := by ext (j | j) <;> rfl
  refine ⟨A, _, fun x => L fun g => own (x g), fun x => Sum.elim (fun j => x (.inl (.inl j))) (r (own x)), hA,
    hL.adviceCoverNet_rename _, fun x => hn _, ?_, fun h => ?_⟩
  · rintro (j | j)
    exacts [.var _, (hr j).ren _]
  · have beside := RewritesAtCenter.under_unit (c := c) (m := 0) (hR h)
      (fun (z : Bits T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j)) (fun z _ g j => z g (.inr j))
      (fun z _ => (hk _).ep) fun z => by simpa using (hk _).nrm_le
    refine beside.congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp only [Diagonal.both, Fintype.sum_unique]
    · simp only [Diagonal.both, Fintype.sum_unique, own_elim, Sum.elim_inl, Sum.elim_inr, mul_sum, mul_left_comm]
end

lemma cell_red (𝓛 : CellLayout) (Φ : (Bits 𝓛.T → 𝓛.Wc × 𝓛.WindowVariable → F) → WeightRing) :
    CRed (card 𝓛.Wc * card 𝓛.Sl * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.Wc * card 𝓛.Sl * 2 ^ (𝓛.l + 1)) (𝓛.cell Φ)
      (both (PrX (J := 𝓛.CellPairCheckItem) (Kt := 𝓛.LayoutTagIndex) (Kv := Bits (𝓛.l + 1))) Φ) := by
  let A := (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1)
  have hA : card A = card 𝓛.Wc * card 𝓛.Sl * 2 ^ (𝓛.l + 1) := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨A, inferInstance,
    fun x => ∏ g, ind (∀ a : A, x g (.inl (.inl (.inr (.inl a.1, .inl true)))) = 0 → x g (.inr a) = 0),
    fun x => Sum.elim
      (fun p => p.2.elim (fun k => x (.inl (.inl (.inr (p.1, k)))))
        (𝓛.cellItemContent (fun j => x (.inl j)) (fun a => x (.inr a)) p.1))
      fun p => p.2.elim (fun k => x (.inl (.inl (.inl (p.1, k))))) fun s => x (.inr ((p.1, s.1), s.2)),
    hA.le, ?_, fun x => IsSignOrZero.prod fun g => IsSignOrZero.ind _, ?_, fun x => ?_⟩
  · let _ := Val.nil
    have v (j : 𝓛.Cv ⊕ A) : Lit fun x : 𝓛.Cv ⊕ A → F => x j := .var j
    exact HasAdviceCoverNet.loc (isPlainNet_mono (isPlainNet_forall fun a : A => isPlainNet_one_ind (v (.inl (.inl (.inr (.inl a.1, .inl true))))) (v (.inr a))
      (v (.inr a)) fun b w _ => b = 0 → w = 0) (by rw [hA, mul_one]))
  · rintro (⟨s | q | u, k | j⟩ | ⟨w, k | s⟩) <;> exact .var _
  · simp only [CellLayout.cell, both, PrX, prod_ind, A, Prod.forall, Sum.elim_inl, Sum.elim_inr]

def IsValidCell [Val] (Fr : Frame) (𝓛 : CellLayout) (E : (𝓛.WindowVariable → F) → WeightRing) (h i₁ k₁ c m i₂ r : ℕ) (p : BoxParameters) : Prop :=
  ∃ mid : (Bits 𝓛.T → 𝓛.Cv → F) → WeightRing,
    RewritesAtCenter Fr h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.cell (allW E) z) (fun z _ _ => mid z) ∧
    (∀ x, nrm Fr.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ VariablesInRange 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.ep ≤ r → Box Fr h i p mid

theorem isValidCell_of_box [Val] {Fr : Frame} {𝓛 : CellLayout} {E : (𝓛.WindowVariable → F) → WeightRing} [Fintype κ] {g : (Bits 𝓛.T → κ → F) → WeightRing}
    {h i₁ c i₂ r : ℕ} {p q : BoxParameters} (H : Pre Fr i₁ c p (𝓛.cell (allW E)) g) (hg : ∀ x, IsSignOrZero (g x))
    (hi : i₁ + p.ep ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.ep ≤ r → Box Fr h i q g) :
    IsValidCell Fr 𝓛 E h i₁ p.ep c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, ρ, hA, hL, hn, hr, hR⟩ := H
  refine ⟨_, hR h, fun x => ⟨(nrm_sum_le _ _).trans (sum_nrm_new_le hA fun u => ?_), VariablesInRange.sum fun u _ => ?_⟩,
    fun i h1 h2 => ?_⟩
  · exact nrm_mul_le.trans ((mul_le_of_le_one_right (nrm_nonneg _ _) (hg _).nrm_le).trans (hn _).1)
  · exact (hn _).2.mul (hg _).ep
  let own (x : (𝓛.Cv ⊕ Bool × Empty) ⊕ A → F) (j : 𝓛.Cv ⊕ A) : F := x (j.map .inl id)
  have own_join z a b u g : own (Sum.elim (join (T := 𝓛.T) z a b g) u) = Sum.elim (z g) u := by ext (j | j) <;> rfl
  refine (Box.nest (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => own (x g)) (fun x => ρ (own x))
    (fun j => (hr j).ren _) (hL.adviceCoverNet_rename _) (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (hi.trans h1)⟩)
    (fun c _ => (RewritesAtCenter.refl _).congr (fun z a b => ?_) fun _ _ _ => rfl)
    (B i h1 h2)).mono_eq (Nat.zero_add _) ⟨(Nat.zero_add _).le, ?_, ?_, ?_, ?_⟩
  · simp only [own_join, ind_pos (Subsingleton.elim a b), mul_one]
  · show p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm)
    omega
  · show p.s + card A + q.s ≤ q.s + (p.s + p.S)
    omega
  · exact (add_comm _ _).le
  · show card Empty + q.S ≤ q.S + 0
    simp

lemma cover_red {Q Wn : Type} [Fintype Q] {t : ℕ} (E : (Wn → F) → WeightRing) :
    CRed 0 0 0 (allW (T := T) (J := Q × Bits t) E)
      (allW (J := Q) fun x : Bits t × Wn → F => ∏ g, E fun k => x (g, k)) := by
  convert CRed.comp (T := T) (g := allW (J := Q) fun x : Bits t × Wn → F => ∏ g, E fun k => x (g, k))
    (fun (x : (Q × Bits t) × Wn → F) p => x ((p.1, p.2.1), p.2.2)) (fun _ => .var _) using 2 with x
  simp only [allW, Fintype.prod_prod_type]

end
end AbcFoundations.Diagonal
