module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.PairConditions
public import AbcConjecture.Foundations.DiagonalArgument.Expansion
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing
import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs.Faces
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

structure BoxParameters where
  ep : ℕ
  cm : ℕ
  s : ℕ
  α : ℕ
  S : ℕ
instance : Add BoxParameters := ⟨fun p q => ⟨p.ep + q.ep, p.cm + q.cm, p.s + q.s, p.α + q.α, p.S + q.S⟩⟩
def BoxParameters.EntrywiseLe (p q : BoxParameters) : Prop := p.ep ≤ q.ep ∧ p.cm ≤ q.cm ∧ p.s ≤ q.s ∧ p.α ≤ q.α ∧ p.S ≤ q.S

def join {S : Type} (z : Bits T → ι → F) (a b : Bits T → S → F) : Bits T → ι ⊕ Bool × S → F :=
  fun g => Sum.elim (z g) fun p => cond p.1 (b g p.2) (a g p.2)

def Box [Val] (Fr : Frame) (h i : ℕ) (p : BoxParameters) [Fintype ι] (f : (Bits T → ι → F) → WeightRing) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (B : (Bits T → ι ⊕ Bool × S → F) → WeightRing), card S ≤ p.S ∧ IsSingleAdviceNet p.s p.α B ∧
    (∀ x, nrm Fr.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VariablesInRange 0 (i + p.ep) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Fr.s ≤ h →
      RewritesAtCenter Fr h i p.ep c (fun z (a b : Bits T → S → F) => f z * ind (a = b)) fun z a b => B (join z a b)

def CRed (s α a : ℕ) (f : (Bits T → ι → F) → WeightRing) (g : (Bits T → κ → F) → WeightRing) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (Bits T → ι ⊕ A → F) → WeightRing) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    @IsSingleAdviceNet Val.nil _ _ s α L ∧ (∀ x, IsSignOrZero (L x)) ∧ (∀ k, Lit (r · k)) ∧
    ∀ x, f x = ∑ u : Bits T → A → F, L (fun g => Sum.elim (x g) (u g)) * g fun h => r (Sum.elim (x h) (u h))

def PrT {Q J Kt Kv : Type} [Fintype Q] (x : Bits T → Q × J × ((Bool ⊕ Kt) ⊕ Kv) → F) : WeightRing :=
  ∏ g, ∏ q, PairCheckIndicator fun p => x g (q, p)
def ConsistencyBatchIndicator {Q J Kt Kv : Type} [Fintype Q] (x : Bits T → Q × J × (Kt ⊕ Kv) → F) : WeightRing :=
  ∏ g, ∏ q, Cons fun p => x g (q, p)
def PrX {J Kt Kv : Type} (x : Bits T → J × ((Bool ⊕ Kt) ⊕ Kv) → F) : WeightRing :=
  PairCheckIndicator (J := Bits T × J) fun p => x p.1.1 (p.1.2, p.2)
def both (f : (Bits T → ι → F) → WeightRing) (g : (Bits T → κ → F) → WeightRing) (x : Bits T → ι ⊕ κ → F) : WeightRing :=
  f (fun h i => x h (.inl i)) * g fun h i => x h (.inr i)

section
variable [V : Val] (Fr : Frame) (T h i : ℕ) (p : BoxParameters)
def PairCheckBoxes (W N τ v : ℕ) : Prop := ∀ (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card Kt ≤ τ → card Kv ≤ v → Box Fr h i p (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
def ConsistencyCheckBoxes (W N b : ℕ) : Prop := ∀ (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv],
  card Q ≤ W → card J ≤ N → card Kt + card Kv ≤ b → Box Fr h i p (ConsistencyBatchIndicator (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
def CrossCopyPairCheckBoxes (N τ v : ℕ) : Prop := ∀ (J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv],
  card J ≤ N → card Kt ≤ τ → card Kv ≤ v → Box Fr h i p (PrX (T := T) (J := J) (Kt := Kt) (Kv := Kv))
end

def BoxEnv (V : Val) (Fr : Frame) (x C T h i₀ i₁ v₀ K n : ℕ) : Prop :=
  Fr.Flat i₀ i₁ h ∧ Fr.Δ ≤ v₀ * 2 ^ T ∧ 10 ^ 8 ≤ T ∧ 0 < n ∧ n ≤ T ∧ 0 < K ∧ ∃ C₀ C₀' β φ, IsUniversalCrossingTable (x + 1) K C₀ C₀' β n φ ∧
    (∀ j, i₀ ≤ j → j < i₁ → V.Has j φ) ∧ 256 * C * h ≤ C₀ * v₀ * 2 ^ T ∧ 512 * C ^ 2 ≤ C₀ ∧
    256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀' ∧ (C₀ + C₀' + β) * n ≤ Fr.D

section
variable {s s' α α' a a' : ℕ} {f : (Bits T → ι → F) → WeightRing} {g : (Bits T → κ → F) → WeightRing} {k : (Bits T → κ' → F) → WeightRing}
lemma CRed.mono (H : CRed s α a f g) (h1 : s ≤ s') (h2 : α ≤ α') (h3 : a ≤ a') : CRed s' α' a' f g :=
  let ⟨A, _, L, r, hA, hL, H⟩ := H
  ⟨A, _, L, r, hA.trans h3, @HasAdviceCoverNet.mono Val.nil _ _ _ _ _ _ _ _ _ hL h1 h2 fun _ _ => rfl, H⟩
lemma CRed.trans (H : CRed s α a f g) (H' : CRed s' α' a' g k) : CRed (s + s') (α + α') (a + a') f k := by
  let := Val.nil
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  let ρ : ι ⊕ A → ι ⊕ (A ⊕ A') := Sum.map id .inl
  let φ (x : ι ⊕ (A ⊕ A') → F) : κ ⊕ A' → F := Sum.elim (r (x ∘ ρ)) fun j => x (.inr (.inr j))
  have hφ : ∀ j, Lit (φ · j) := by
    rintro (j | j)
    exacts [(hr j).ren ρ, .var _]
  have eρ (x : ι → F) (u : A → F) (u' : A' → F) : Sum.elim x (Sum.elim u u') ∘ ρ = Sum.elim x u := by
    ext (j | j) <;> rfl
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => x g ∘ ρ) * L' fun g => φ (x g), fun x => r' (φ x),
    by rw [Fintype.card_sum]; omega, (hL.adviceCoverNet_rename ρ).mul (hL'.comp φ hφ), fun x => (hs _).mul (hs' _),
    fun j => literal_comp_literal (hr' j) hφ, fun x => ?_⟩
  simp only [e, e', sum_sum_fun, mul_sum, mul_assoc, φ, eρ, Sum.elim_inr]
lemma CRed.comp (r : (ι → F) → κ → F) (hr : ∀ j, Lit (r · j)) : CRed 0 0 0 (fun x => g fun h => r (x h)) g := by
  let := Val.nil
  refine ⟨Empty, inferInstance, fun _ => 1, fun x => r fun j => x (.inl j), by simp,
    (HasAdviceCoverNet.loc plainNet_one).mono le_rfl le_rfl fun _ _ => prod_const_one, fun _ => .one, fun j => (hr j).ren _, fun x => ?_⟩
  simp
variable [V : Val] [Fintype ι] [Fintype κ] {Fr : Frame} {h i i₁ : ℕ} {p q : BoxParameters}
private lemma Box.books (H : Box Fr h i p f) (e : p.EntrywiseLe q) (he : q.ep = p.ep) : Box Fr h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨-, e1, e2, e3, e4⟩ := e
  have := Nat.mul_le_mul_right (2 ^ T) e1
  rw [Box, he]
  exact ⟨S, _, B, hS.trans e4, hB.mono e2 e3 fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (pow_le_pow_right₀ one_le_two this), (hn x).2⟩, fun c hc => hR c (by omega)⟩
lemma Box.mono (H : Box Fr h i p f) (e : p.EntrywiseLe q) (hF : Fr.Flat i (i + q.ep) h) : Box Fr h i q f := by
  refine Box.books (p := { p with ep := q.ep }) ?_ ⟨le_rfl, e.2⟩ rfl
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le e.1
  refine ⟨S, _, B, hS, hB, fun x => ⟨(hn x).1, (hn x).2.mono le_rfl (by simp only; omega)⟩, fun c hc => ?_⟩
  simp only [hk]
  exact (hR c hc).trans (.idle (hF.sub (by omega) (by omega) (by omega)) fun _ _ _ => (hn _).2)
lemma Box.congr {f'} (H : Box Fr h i p f) (e : ∀ x, f' x = f x) : Box Fr h i p f' := by rwa [funext e]
lemma Box.of (H : @IsSingleAdviceNet Val.nil _ _ s α f) (hf : ∀ x, IsSignOrZero (f x)) : Box Fr h i ⟨0, 0, s, α, 0⟩ f :=
  ⟨Empty, inferInstance, fun x => f fun g j => x g (.inl j), by simp, (HasAdviceCoverNet.of_nil H).adviceCoverNet_rename _,
    fun x => ⟨by simpa using (hf _).nrm_le, (hf _).ep⟩, fun c _ =>
      (RewritesAtCenter.refl _).congr (fun _ _ _ => rfl) fun z a b => by simp [join, Subsingleton.elim a b]⟩

section
variable {S S' : Type}
private def fstPart : ι ⊕ Bool × S → ι ⊕ Bool × (S ⊕ S') := Sum.map id (Prod.map id .inl)
omit V in
private lemma join_fstPart (z : Bits T → ι → F) (a b : Bits T → S ⊕ S' → F) (g : Bits T) :
    join z a b g ∘ fstPart = join z (faceParts _ S S' a).1 (faceParts _ S S' b).1 g := by
  ext (j | ⟨_ | _, s⟩) <;> rfl
omit V in
private lemma join_sndPart (w : Bits T → κ → F) (z : Bits T → ι → F) (a b : Bits T → S ⊕ S' → F) :
    (fun g => Sum.elim (w g) fun p : Bool × S' => join z a b g (.inr (p.1, .inr p.2))) =
      join w (faceParts _ S S' a).2 (faceParts _ S S' b).2 := by
  ext g (j | ⟨_ | _, s⟩) <;> rfl
end

lemma Box.nest {S A : Type} [Fintype S] [Fintype A] {e m : ℕ} (L : (Bits T → (ι ⊕ Bool × S) ⊕ A → F) → WeightRing)
    (r : ((ι ⊕ Bool × S) ⊕ A → F) → κ → F) (hr : ∀ j, Lit (r · j)) (hL : IsSingleAdviceNet s α L)
    (hn : ∀ x, nrm Fr.D (L x) ≤ 2 ^ (m * 2 ^ T) ∧ VariablesInRange 0 (i + e) (L x))
    (H : ∀ c, c + m * 2 ^ T + Fr.s ≤ h → RewritesAtCenter Fr h i e c (fun z (a b : Bits T → S → F) => f z * ind (a = b))
      fun z a b => ∑ u : Bits T → A → F, L (fun g => Sum.elim (join z a b g) (u g)) *
        g fun h => r (Sum.elim (join z a b h) (u h))) (H' : Box Fr h (i + e) p g) :
    Box Fr h i (⟨e, m + card A, s + card A, α, card S⟩ + p) f := by
  obtain ⟨S', _, B, hS, hB, hBn, hR⟩ := H'
  let ρ : (ι ⊕ Bool × S) ⊕ A → (ι ⊕ Bool × (S ⊕ S')) ⊕ A := Sum.map fstPart id
  let φ (x : (ι ⊕ Bool × (S ⊕ S')) ⊕ A → F) : κ ⊕ Bool × S' → F :=
    Sum.elim (r (x ∘ ρ)) fun p => x (.inl (.inr (p.1, .inr p.2)))
  have hφ : ∀ j, Lit (φ · j) := by
    rintro (j | j)
    exacts [(hr j).ren ρ, .var _]
  have eρ (x : ι ⊕ Bool × (S ⊕ S') → F) (u : A → F) : Sum.elim x u ∘ ρ = Sum.elim (x ∘ fstPart) u := by
    ext (j | j) <;> rfl
  refine ⟨S ⊕ S', inferInstance, fun x => ∑ u : Bits T → A → F,
    L (fun g => Sum.elim (x g) (u g) ∘ ρ) * B fun g => φ (Sum.elim (x g) (u g)), ?_, ?_, fun x => ⟨?_, ?_⟩,
    fun c hc => ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hS _
  · refine ((hL.adviceCoverNet_rename ρ).mul (hB.comp φ hφ)).sum.mono (le_of_eq ?_) le_rfl fun _ _ => rfl
    change _ = s + card A + p.s
    omega
  · refine (nrm_sum_le _ _).trans ((sum_nrm_copies (m := m + p.cm) fun u => ?_).trans (le_of_eq ?_))
    · rw [add_mul]
      exact nrm_mul_le_pow (hn _).1 (hBn _).1
    · rw [add_right_comm]
      rfl
  · change VariablesInRange 0 (i + (e + p.ep)) _
    rw [← add_assoc]
    exact VariablesInRange.sum fun u _ => ((hn _).2.mono le_rfl (Nat.le_add_right ..)).mul (hBn _).2
  change c + (m + card A + p.cm) * 2 ^ T + Fr.s ≤ h at hc
  rw [add_mul] at hc
  have first := ((H c (by rw [add_mul] at hc; omega)).pad (Bits T → S' → F)).faces (faceParts _ S S')
  have second := ((hR (c + (m + card A) * 2 ^ T) (by omega)).under
    (fun z (a b : Bits T → S → F) (u : Bits T → A → F) => L fun g => Sum.elim (join z a b g) (u g))
    (fun z a b u g => r (Sum.elim (join z a b g) (u g))) (fun _ _ _ _ => (hn _).2)
    fun _ _ _ => sum_nrm_copies fun _ => (hn _).1).faces (faceParts _ S S')
  refine (first.trans (second.congr (fun z a b => ?_) fun _ _ _ => rfl)).congr (fun z a b => ?_) fun z a b => ?_
  · simp only [sum_mul, mul_assoc]
  · rw [ind_faceParts, mul_assoc]
  · simp only [φ, eρ, join_fstPart, Sum.elim_inl, join_sndPart]
lemma Box.use (H : CRed s α a f g) (H' : Box Fr h i p g) : Box Fr h i (p + ⟨0, a, s + a, α, 0⟩) f := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  let ρ : ι ⊕ A → (ι ⊕ Bool × Empty) ⊕ A := Sum.map .inl id
  have eρ (z : Bits T → ι → F) (a b : Bits T → Empty → F) (g : Bits T) (u : A → F) :
      Sum.elim (join z a b g) u ∘ ρ = Sum.elim (z g) u := by
    ext (j | j) <;> rfl
  refine (Box.nest (e := 0) (m := 0) (fun x => L fun g => x g ∘ ρ) (fun x => r (x ∘ ρ))
    (fun j => (hr j).ren ρ) ((HasAdviceCoverNet.of_nil hL).adviceCoverNet_rename ρ)
    (fun x => ⟨by simpa using (hs _).nrm_le, (hs _).ep⟩)
    (fun c _ => (RewritesAtCenter.refl _).congr (fun _ _ _ => rfl) fun z a b => ?_) H').books ?_ (add_comm _ _)
  · simp only [eρ, e z, Subsingleton.elim a b, ind_true, mul_one]
  · change 0 + p.ep ≤ p.ep + 0 ∧ 0 + card A + p.cm ≤ p.cm + a ∧ s + card A + p.s ≤ p.s + (s + a) ∧
      α + p.α ≤ p.α + α ∧ card Empty + p.S ≤ p.S + 0
    rw [Fintype.card_empty]
    omega
lemma Box.both (H : Box Fr h i p f) (H' : Box Fr h (i + p.ep) q g) (hf : ∀ x, IsSignOrZero (f x)) (hg : ∀ x, IsSignOrZero (g x))
    (hF : Fr.Flat i (i + (p.ep + q.ep)) h) : Box Fr h i (p + q) (both f g) := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  let ρ : ι ⊕ Bool × S → ((ι ⊕ κ) ⊕ Bool × S) ⊕ Empty := fun j => .inl (j.map .inl id)
  have eρ (z : Bits T → ι ⊕ κ → F) (a b : Bits T → S → F) (u : Bits T → Empty → F) :
      (fun g j => Sum.elim (join z a b g) (u g) (ρ j)) = join (fun g j => z g (.inl j)) a b := by
    ext g (j | j) <;> rfl
  refine (Box.nest (A := Empty) (fun x => B fun g j => x g (ρ j)) (fun x j => x (.inl (.inl (.inr j))))
    (fun j => .var _) (hB.adviceCoverNet_rename ρ) (fun x => hn _) (fun c hc => ((hR c hc).sign (fun z g j => z g (.inl j))
      fun z => hg fun g j => z g (.inr j)).congr (fun z a b => ?_) fun z a b => ?_) H').books ?_ rfl
  · exact mul_right_comm _ _ _
  · simp only [eρ, Fintype.sum_unique]
    rfl
  · change p.ep + q.ep ≤ p.ep + q.ep ∧ p.cm + card Empty + q.cm ≤ p.cm + q.cm ∧
      p.s + card Empty + q.s ≤ p.s + q.s ∧ p.α + q.α ≤ p.α + q.α ∧ card S + q.S ≤ p.S + q.S
    rw [Fintype.card_empty]
    omega
lemma Box.pad (H : Box Fr h i p f) (S : Type) [Fintype S] (hS : p.S ≤ card S) :
    ∃ B : (Bits T → ι ⊕ Bool × S → F) → WeightRing, IsSingleAdviceNet (p.s + card S) p.α B ∧
    (∀ x, nrm Fr.D (B x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VariablesInRange 0 (i + p.ep) (B x)) ∧
    ∀ c, c + p.cm * 2 ^ T + Fr.s ≤ h →
      RewritesAtCenter Fr h i p.ep c (fun z (a b : Bits T → S → F) => f z * ind (a = b)) fun z a b => B (join z a b) := by
  obtain ⟨S₀, _, B, hS₀, hB, hn, hR⟩ := H
  obtain ⟨emb⟩ : Nonempty (S₀ ↪ S) := Function.Embedding.nonempty_of_card_le (hS₀.trans hS)
  let R := {s // s ∉ Set.range emb}
  let e : S₀ ⊕ R ≃ S := (Equiv.sumCongr emb.toEquivRange (.refl R)).trans (.sumCompl _)
  let ρ : ι ⊕ Bool × S₀ → ι ⊕ Bool × S := Sum.map id (Prod.map id fun s => e (.inl s))
  let E : (Bits T → S → F) ≃ (Bits T → S₀ → F) × (Bits T → R → F) :=
    (Equiv.piCongrRight fun _ => e.symm.arrowCongr (.refl F)).trans (faceParts _ S₀ R)
  have eρ (z : Bits T → ι → F) (a b : Bits T → S → F) :
      (fun g j => join z a b g (ρ j)) = join z (E a).1 (E b).1 := by
    ext g (j | ⟨_ | _, s⟩) <;> rfl
  refine ⟨fun x => B (fun g j => x g (ρ j)) * ind ((fun g (s : R) => x g (.inr (false, e (.inr s)))) =
    fun g s => x g (.inr (true, e (.inr s)))), ?_, fun x => ⟨?_, (hn _).2.mul (IsSignOrZero.ind _).ep⟩, fun c hc => ?_⟩
  · exact ((hB.adviceCoverNet_rename ρ).mul (equalityTestNet_equal _ _)).mono (Nat.add_le_add_left (Fintype.card_subtype_le _) _) le_rfl
      fun _ _ => rfl
  · exact nrm_mul_le_pow (m := 0) (hn _).1 (by simpa using nrm_ind_le _)
  · refine (((hR c hc).pad (Bits T → R → F)).faces E).congr (fun z a b => ?_) fun z a b => ?_
    · rw [mul_assoc, ind_mul, ← Prod.ext_iff, E.apply_eq_iff_eq]
    · simp only [eρ]
      rfl
end

end
end AbcFoundations.Diagonal
