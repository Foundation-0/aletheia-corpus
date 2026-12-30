module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget
public import AbcConjecture.Foundations.DiagonalArgument.WeightNormAntitone
import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero.LargeArity
import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero.TaggedWires
import AbcConjecture.Foundations.DiagonalArgument.Splitting.LevelZero.Sizes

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

def Pcs {l} (𝓜 : WordOperationMenu l) (P : SplittingParameters) (k σ₁ a I n : ℕ) {Lg : Type} [Fintype Lg] (f : (Lg → BitWord l) → WeightRing) : Prop :=
  ∃ (R X Λ C Tg : Type) (_ : Fintype R) (_ : Fintype X) (_ : Fintype Λ) (_ : Fintype C) (_ : Fintype Tg)
    (st : X → Λ → (R → F) → Option (Option (Lg ⊕ Tg × Bool))) (op : X → C → (R → F) → (Λ → BitWord l) → WeightRing)
    (lab : R → Option (ℕ × Bool)) (V : (R → F) → (Lg → BitWord l) → WeightRing), Ref P k f lab V ∧
    card R ≤ 2 ^ (a * I) * n ∧ card Tg ≤ 2 ^ (a * I) * n ∧ 2 ^ I * card X ≤ a * n ∧
    card Λ ≤ 2 ^ (a * I) ∧ card C ≤ 2 ^ (a * I) ∧
    (∀ v i, IsDecodedObservable (a * I) (2 ^ (a * I)) (st v i)) ∧ (∀ v c, IsDecodedObservable (a * I) (2 ^ (a * I)) (op v c)) ∧
    (∀ v c κ, op v c κ = 1 ∨ 𝓜.At Λ (op v c κ)) ∧
    (∀ κ, Good σ₁ lab κ →
      #{p : X × Λ | st p.1 p.2 κ ≠ none} + #{p : X × C | op p.1 p.2 κ ≠ 1} ≤ a * I * n ∧
      2 ^ I * #{p : X × Λ | ∃ t, st p.1 p.2 κ = some (some (.inr t))} ≤ a * n) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inl o))) ∧
    (∀ κ t, (∀ b, ∃! p : X × Λ, st p.1 p.2 κ = some (some (.inr (t, b)))) ∨
      ∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) ∧
    ∀ κ x, V κ x = ∑ y : Tg → BitWord l, ind (∀ t, (∀ b v i, st v i κ ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w : Λ → BitWord l, ind (∀ i, Sat (Sum.elim x fun t => y t.1) (st v i κ) (w i)) * ∏ c, op v c κ w

def Core (a e : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop :=
  ∀ (Vi V : Val) (D i₀ l s I : ℕ) (p : UseSizes), 0 < D → Vi.ValuesSubset V → Vi.IsBoundedValues D 0 i₀ → 2 ^ l ≤ s → 1 ≤ I → Vi.a + 3 ≤ 2 ^ I →
    (∀ j, i₀ ≤ j → j < i₀ + e * I → @WordCrossingByNets V D j p l s ∧ @WordRouterByNets V D j p l s _ _ _ _ _ fl β ld) →
    ∃ 𝓜 : WordOperationMenu l, card 𝓜.Kd ≤ card (@Fac Vi) + a * I ∧ (∀ k, card (𝓜.Ar k) ≤ Vi.a + a) ∧
      (∀ k, @HasWordNet V _ _ s (𝓜.base k)) ∧
      ∀ (T' T y n σ₁ : ℕ) (ε : Bits T' × Bits l ≃+ Bits T) (Pl : Type) [Fintype Pl] (P : SplittingParameters), 1 ≤ y →
        card Pl ≤ y → n = (Vi.a + 3) ^ 2 * y * 2 ^ T' → (Vi.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
        2 ^ (a * I) * σ₁ ≤ n → D ≤ P.Fr.D → P.i₀ = i₀ → P.Fr.Flat i₀ (i₀ + e * I) P.h →
        P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Fr.s ≤ P.h →
        p.Fits P.h (P.Q * (2 ^ (a * I) * n)) P.σ →
        ∀ f : (Bits T → Pl → F) → WeightRing, @HasCoverNet Vi _ _ y f → Pcs 𝓜 P (e * I) σ₁ a I n
          fun x : Pl × Bits T' → BitWord l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma ref_add_of_flat {p : SplittingParameters} {k : ℕ} {X R : Type} [Fintype X] [Fintype R] {f : X → WeightRing}
    {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → WeightRing} (H : Ref p k f lab V) (he : ∀ κ x, VariablesInRange 0 (p.i₀ + k) (V κ x))
    (k' : ℕ) (hF : p.Fr.Flat p.i₀ (p.i₀ + (k + k')) p.h) : Ref p (k + k') f lab V := by
  induction k' with
  | zero => exact H
  | succ n ih =>
    exact (ih ⟨hF.1, hF.2.1, fun j h1 h2 => hF.2.2 j h1 (by omega)⟩).idle hF fun κ x => (he κ x).mono le_rfl (by omega)

private lemma final {l D₀ mo z k k' km σ₁ nb₀ nR N K nY s B B' a I n : ℕ} [Fact (2 ≤ z)] {𝓜 : WordOperationMenu l} {Vi : Val}
    {h : HasFac 𝓜 Vi} {Lg D : Type} [Fintype Lg] [Fintype D] {Γ : Ctx (Fin z) z} {P : SplittingParameters} {p : UseSizes}
    {f : (Lg → BitWord l) → WeightRing}
    (H : PS ⟨menuAlphabet h D₀ mo, Lg, z, Γ, P, p, k, km, σ₁, nb₀, f⟩ 0 D nR N K nY s (B / 2 ^ I) ((B' / 2 ^ I) ^ 2))
    (hF : P.Fr.Flat P.i₀ (P.i₀ + (k + k')) P.h) (h1 : nR ≤ 2 ^ (a * I) * n) (h2 : card D * (B * z) ≤ 2 ^ (a * I) * n)
    (h3 : B ≤ a * n) (h4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)) (h5 : N + 4 * B' ≤ a * I * n)
    (h6 : 2 * B' ≤ a * n) : Pcs 𝓜 P (k + k') σ₁ a I n f := by
  obtain ⟨X, _, _, π, Ψ, a1, -, ⟨R, Λ, _, _, cl, m, lab, V, a2, hR, ⟨C, _, st, op, b1, b2, b3, b4, b5, b6, b7, b8⟩,
    a3, -, a4⟩, a5⟩ := H
  dsimp only at *
  have c0 : Γ.sz 0 = Γ.S + 1 := by simp [Ctx.sz]
  have c3 : Γ.sz 0 ≤ 2 ^ (a * I) := by omega
  have c4 : z ^ (0 + 2) ≤ 2 ^ (a * I) := le_of_add_le_right h4
  have c1 : 2 ^ I * card X ≤ B := by
    rw [le_div_iff₀' (by positivity)] at a1
    exact_mod_cast a1
  have c2 : ∀ κ, Good σ₁ lab κ → 2 ^ I * ∑ k, ∑ o, m k o κ ≤ B' := fun κ hκ =>
    links_le (a4 κ hκ) (by exact_mod_cast a5)
  have he : ∀ κ x, VariablesInRange 0 (P.i₀ + k) (V κ x) := fun κ x => b8 κ x ▸ VariablesInRange.sum fun a _ =>
    (VariablesInRange.prod fun v _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun j _ => (b5 v j κ).2.1 _)).mul (IsSignOrZero.ind _).ep
  refine ⟨R, X, Λ ⊕ D × Bool × Fin z, C ⊕ D × Bool × Fin z, D × X × Fin z, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, fun v i κ => TaggedWires.newSt π (m · · κ) (st · · κ) v i,
    fun v j κ => TaggedWires.newOp π cl (m · · κ) (op · · κ) v j, lab, V, ref_add_of_flat hR he k' hF, a2.trans h1, le_trans ?_ h2,
    c1.trans h3, by simp; omega, by simp; omega, ?_, ?_, ?_, fun κ hκ => ⟨?_, ?_⟩,
    fun κ o => TaggedWires.input_unique _ _ _ (b7 κ o), fun κ t => TaggedWires.tag_ends .., fun κ x => (b8 κ x).trans ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    gcongr
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans c1
  · rintro v (i | i)
    exacts [(O.map (b3 v i) (Option.map (·.map Sum.inl))).obs c3 c3,
      (O.map (a3 ..) (TaggedWires.tagSt π Lg v i)).obs c4 c3]
  · rintro v (i | i)
    exacts [(O.map (b4 v i) fun f (w : _ ⊕ _ → _) => f fun i => w (.inl i)).obs c3 c3,
      (O.map (a3 ..) (TaggedWires.tagOp cl (BitWord l) i)).obs c4 c3]
  · rintro v (i | i) κ
    · exact ((b5 v i κ).menuAt_reindex fun j => some (Sum.inl j)).1
    · simp only [TaggedWires.newOp, TaggedWires.tagOp, Sum.elim_inr]
      split_ifs
      exacts [(MenuAt.eq (D := D₀) (mo := mo) (i := 0) h ..).1, .inl rfl]
  · have k1 := (Nat.le_mul_of_pos_left _ (by positivity)).trans (c2 κ hκ)
    have k2 := TaggedWires.count_le π cl (m · · κ) (st · · κ) (op · · κ)
    have k3 := b6 κ hκ
    rw [← predicateCount_eq_card_filter, ← predicateCount_eq_card_filter]
    exact k2.trans (by omega)
  · rw [← predicateCount_eq_card_filter]
    refine (Nat.mul_le_mul_left _ (TaggedWires.count_tag_le π (m · · κ) (st · · κ))).trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 2 (c2 κ hκ)).trans h6
  · exact TaggedWires.value π cl (m · · κ) (st · · κ) (op · · κ) x

private lemma pieces {hyp : FilteredAlphabet → UseSizes → ℕ → Prop} {D : Type} [Fintype D] {c f e a : ℕ} (hD : 4 ≤ card D)
    (h : Spl hyp D c f e) (a1 : (c + 3) * (2 * c + 2 * card D + 20) ≤ a) (a2 : (5 * c + 1) * (card D * 2) ≤ a)
    (a3 : c + f ≤ a) {l s I : ℕ} {𝓜 : WordOperationMenu l} {Vi : Val} (hM : HasFac 𝓜 Vi) {p : UseSizes} {P : SplittingParameters}
    (hV : Vi.IsBoundedValues P.Fr.D 0 P.i₀) (hs : 2 ^ l ≤ s) (hI : 1 ≤ I) (hα : Vi.a + 3 ≤ 2 ^ I)
    (hg : ∀ j, P.i₀ ≤ j → j < P.i₀ + (e + 1) * I → hyp (menuAlphabet hM P.Fr.D (2 * s)) p j) {T' T y n σ₁ : ℕ}
    (ε : Bits T' × Bits l ≃+ Bits T) {Pl : Type} [Fintype Pl] (hy : 1 ≤ y) (hP : card Pl ≤ y)
    (hn : n = (Vi.a + 3) ^ 2 * y * 2 ^ T') (hT : (Vi.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') (hσ : 2 ^ (a * I) * σ₁ ≤ n)
    (hF : P.Fr.Flat P.i₀ (P.i₀ + (e + 1) * I) P.h)
    (hc : P.c + P.Q * (2 ^ (a * I) * n) * (2 ^ l + 2 * s + p.m + 3) + P.Fr.s ≤ P.h)
    (hp : p.Fits P.h (P.Q * (2 ^ (a * I) * n)) P.σ) {φ : (Bits T → Pl → F) → WeightRing} (hφ : @HasCoverNet Vi _ _ y φ) :
    Pcs 𝓜 P ((e + 1) * I) σ₁ a I n fun x : Pl × Bits T' → BitWord l => φ fun g q => x (q, (ε.symm g).1) (ε.symm g).2 := by
  obtain ⟨z, S⟩ : ∃ z, Sizes c (card D) a I z := ⟨_, sizes hI a1⟩
  have : Fact (2 ≤ z) := ⟨S.two⟩
  obtain ⟨s', rfl, hs'⟩ := room a3 (Nat.le_add_left ..) hy hT
  obtain ⟨B, hB⟩ : ∃ B, B = card D * (2 * n) := ⟨_, rfl⟩
  have scale : ∀ {t u}, t ≤ 2 ^ (a * I) → u = t * n → u ≤ 2 ^ (a * I) * n := fun h e =>
    e.trans_le (Nat.mul_le_mul_right _ h)
  have b0 : 0 + c * I * B * z ≤ 2 ^ (a * I) * n := scale S.index (by rw [hB]; ring)
  have b1 : c ^ (I + 1) * B * (z + z ^ c) ≤ 2 ^ (a * I) * n := scale S.cells (by rw [hB]; ring)
  have b2 : c * 2 ^ I * (z * σ₁) ≤ B :=
    calc c * 2 ^ I * (z * σ₁) = c * 2 ^ I * z * σ₁ := by ring
      _ ≤ n := (Nat.mul_le_mul_right _ S.heavy).trans hσ
      _ ≤ B := by rw [hB]; nlinarith
  have b3 : card D * (B * z) ≤ 2 ^ (a * I) * n := scale S.tags (by rw [hB]; ring)
  have ek : (e + 1) * I = 0 + e * I + I := by ring
  obtain ⟨Γ, hΓ, H⟩ := h I (initialAmbient hM P.Fr.D (2 * s) z P p ((e + 1) * I) σ₁ (2 ^ (a * I) * n) _) _ _ _ _ s' B
    ⟨rfl, hF, hc, hp⟩ hg (ek.ge.trans' (Nat.le_add_right ..)) (S.load _ hα) hs' b0 b1 b2
    (level0 hM (Nat.mul_le_mul_left 2 hs) (hα.trans S.arity) hV hD ε hy hP hφ (hn ▸ hB))
  have b4 : Γ.S + 1 + card D * (2 * z) + z ^ 2 ≤ 2 ^ (a * I) := le_trans (by gcongr) S.last
  rw [← Nat.cast_mul] at H
  rw [ek] at hF ⊢
  have hB' : B = card D * 2 * n := by rw [hB]; ring
  refine final (h := hM) H hF b0 b3 ?_ b4 ?_ ?_
  all_goals
    rw [hB']
    generalize card D * 2 = d at a2
  · exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans a2)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ a2))
    linarith [Nat.mul_le_mul_left (d * n) hI, Nat.mul_le_mul_left (c * (d * n)) hI]
  · refine le_trans ?_ (Nat.mul_le_mul_right _ a2)
    rw [mul_assoc, add_mul, mul_assoc]
    omega

theorem core (hR : Rounds) (C : ℕ) : ∃ n k₀, ∀ k ≥ k₀, ∀ (G : Type) [Fintype G] (fl : G → Equiv.Perm (Bits k))
    (β ld : ℕ), 0 < card G → card G ^ n ≤ 2 ^ k → 0 < β → (ld + 1) * card G ≤ C * β →
    ∃ a e, 1 ≤ a ∧ 1 ≤ e ∧ Core a e fl β ld := by
  obtain ⟨n, k₀, h⟩ := hR C
  refine ⟨n, k₀, fun k hk G _ fl β ld g1 g2 g3 g4 => ?_⟩
  obtain ⟨D, _, c, f, e, hD, h⟩ := h k hk G fl β ld g1 g2 g3 g4
  obtain ⟨a, a1, a2, a3, a4, a5⟩ : ∃ a, (c + 3) * (2 * c + 2 * card D + 20) ≤ a ∧ (5 * c + 1) * (card D * 2) ≤ a ∧
      c + f + 1 ≤ a ∧ (e + 1) * (16 + 3 * card (Bits k) ^ 2) ≤ a ∧
      16 + (2 * β + 2 * card G * (ld + 1 + 2 * β * card (Bits k))) ≤ a := by
    have key : ∀ t₁ t₂ t₃ t₄ t₅ : ℕ, ∃ a, t₁ ≤ a ∧ t₂ ≤ a ∧ t₃ ≤ a ∧ t₄ ≤ a ∧ t₅ ≤ a := fun t₁ t₂ t₃ t₄ t₅ =>
      ⟨t₁ + t₂ + t₃ + t₄ + t₅, by omega⟩
    exact key ..
  refine ⟨a, e + 1, by omega, by omega, fun Vi V D₀ i₀ l s I p hD₀ hle hV hs hI hα hg => ?_⟩
  obtain ⟨𝓜, hM, m1, m2, m3, m4⟩ := exists_menu fl β ld hD₀ hle hs hg
  refine ⟨𝓜, m1.trans (Nat.add_le_add_left ?_ _), fun k => (m2 k).trans (Nat.add_le_add_left a5 _), m3, ?_⟩
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ a4
  rintro T' T y n σ₁ ε Pl _ P hy hP hn hT hσ hDP rfl hF hc hp φ hφ
  exact pieces hD h a1 a2 (by omega) hM
    (fun t => ⟨(hV t).1, (hV t).2.1, fun v => ((hV t).2.2 v).trans (Nat.cast_le.2 hDP)⟩) hs hI hα (m4 _ hDP) ε hy hP
    hn hT hσ hF hc hp hφ

end
end AbcFoundations.Diagonal.Splitting
