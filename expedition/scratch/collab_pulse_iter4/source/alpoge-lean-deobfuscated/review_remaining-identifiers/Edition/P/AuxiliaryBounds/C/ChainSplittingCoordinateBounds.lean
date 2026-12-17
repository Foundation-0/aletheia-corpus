/- Reading edition
Uses surjective projections to establish nondegeneracy of chain coordinates, identifies
which blocks determine split and cut values, recovers their integer lifts, and bounds
block cardinalities.
-/

module
public import P.AuxiliaryBounds.R.RingCoordinateSplittingModuli
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

namespace BlockProjections

abbrev FullSpace3 : Type :=
  ((k : Fin G.n) → ResidueVector D (G.stepModulus k)) × ResidueVector D G.B₀ × ResidueVector D G.topModulus × (Fin G.N → ResidueVector D G.topModulus × ResidueVector D G.B₀)

def proj (k : ℕ) (hk : k < G.n) : FullSpace3 G →+ ResidueVector D (G.stepModulus k) × PrefixSpace G k × TailSpace G k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem surjective_proj3 (k : ℕ) (hk : k < G.n) : Function.Surjective (proj G k hk) := by
  rintro ⟨x, coords, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin G.n => if h : (i : ℕ) < k then coords ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have hNonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne hNonzero, a.2]
  · funext a
    have hNonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne hNonzero, h2, a.2]

theorem nondegenerate_coord6 {a : ℕ} (ha : a < G.n) : Uniform2 (G.X a) := by
  let f : FullSpace3 G →+ ResidueVector D (G.stepModulus a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom f fun x =>
    ⟨(Function.update (0 : (k : Fin G.n) → ResidueVector D (G.stepModulus k)) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem nondegenerate_R2 : Uniform2 G.R := by
  let f : FullSpace3 G →+ ResidueVector D G.topModulus :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem largeCoords_eq_lift_of_lt {k j : ℕ} (h : j < k) : G.digitPrefix k j = fun ω => lift2 b (G.X j ω) := by
  rw [ChainGluingData.digitPrefix, if_pos h]

theorem largeCoords_eq_large_of_not_lt {k j : ℕ} (h : ¬ j < k) : G.digitPrefix k j = G.largeRecursionAtLevel j := by
  rw [ChainGluingData.digitPrefix, if_neg h]

theorem smallCoords_eq_lift_of_lt (c₀ : ℤ) {k j : ℕ} (h : j < k) : G.smallWithTop c₀ k j = fun ω => lift2 b (G.X j ω) := by
  rw [ChainGluingData.smallWithTop, if_pos h]

theorem smallWithTop_eq_small (c₀ : ℤ) {k j : ℕ} (h : ¬ j < k) (h' : j ≠ G.n) :
    G.smallWithTop c₀ k j = G.small (G.scaledTop c₀) j := by
  rw [ChainGluingData.smallWithTop, if_neg h, if_neg h']

theorem smallWithTop_top_eq_R (c₀ : ℤ) {k : ℕ} (h : ¬ G.n < k) : G.smallWithTop c₀ k G.n = fun ω => lift2 b (G.R ω) := by
  rw [ChainGluingData.smallWithTop, if_neg h, if_pos rfl]

theorem splitValues_inl_eq_coord {k : ℕ} (a : Fin k) : encodedDigit G k (.inl a) = G.X a := by
  funext ω
  show coordReduce b (G.stepModulus a) (G.digitPrefix k a ω) = G.X a ω
  rw [largeCoords_eq_lift_of_lt G a.2]
  exact coordReduce_integerLift b _

theorem cutValues_inl_eq_coord (c₀ : ℤ) {k : ℕ} (a : Fin k) : encodedSmall G c₀ k (.inl a) = G.X a := by
  funext ω
  show coordReduce b (G.stepModulus a) (G.smallWithTop c₀ k a ω) = G.X a ω
  rw [smallCoords_eq_lift_of_lt G c₀ a.2]
  exact coordReduce_integerLift b _

theorem determinedBy_coordReduce {Γ : Type} {q : ℕ} {V : SampleDomain → 𝓞 L} {Z : SampleDomain → Γ} (h : determinedBy V Z) :
    determinedBy (fun ω => coordReduce b q (V ω)) Z :=
  fun ω ω' e => by simp only [h ω ω' e]

theorem nondegenerate_coordReduce_congr {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q') {V : SampleDomain → 𝓞 L}
    (hV : Uniform2 (fun ω => coordReduce b q (V ω))) : Uniform2 (fun ω => coordReduce b q' (V ω)) := by
  subst h
  exact hV

theorem integerLift_coordReduce_congr {q q' : ℕ} (h : q = q') (t : 𝓞 L) : lift2 b (coordReduce b q t) = lift2 b (coordReduce b q' t) := by
  subst h
  rfl

theorem largeCoords_determinedBy_high {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    determinedBy (G.digitPrefix k (k + 1 + j)) (high G k) := by
  have hj := j.2
  rw [largeCoords_eq_large_of_not_lt G (by omega)]
  intro ω ω' e
  refine G.digit_determinedBy_tail (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
  · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
  · exact congrArg Prod.fst (congrArg Prod.snd e)

theorem smallCoords_determinedBy_high (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    determinedBy (G.smallWithTop c₀ k (k + 1 + j)) (high G k) := by
  have hj := j.2
  by_cases ht : k + 1 + (j : ℕ) = G.n
  · rw [ht, smallWithTop_top_eq_R G c₀ (by omega)]
    intro ω ω' e
    show lift2 b (G.R ω) = lift2 b (G.R ω')
    rw [show G.R ω = G.R ω' from congrArg Prod.snd (congrArg Prod.snd e)]
  · rw [smallWithTop_eq_small G c₀ (by omega) ht]
    intro ω ω' e
    refine G.small_determinedBy_tail c₀ (by omega : k + 1 + (j : ℕ) ≤ G.n) ω ω' (Prod.ext (funext fun i => ?_) ?_)
    · exact congrFun (congrArg Prod.fst e) ⟨i.1, by have := i.2; omega⟩
    · exact (congrArg Prod.snd (congrArg Prod.snd e) : G.R ω = G.R ω')

theorem common_modulus_bound_pos : 0 < G.S * G.u * G.B₀ * G.topModulus :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.b0_pos)
    (Nat.pos_of_ne_zero (NeZero.ne _))

theorem iteratedBound_le_common_bound (i : ℕ) : G.stepModulus i ≤ G.S * G.u * G.B₀ * G.topModulus := by
  have h1 : (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) ≤ (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right G.q₀.2.pos
    have : 2 * G.e * (G.n - i - 1) ≤ 2 * G.e * G.n := Nat.mul_le_mul_left _ (by omega)
    omega
  show (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀ ≤
    (G.q₀ : ℕ) ^ (2 * G.e * G.n) * (G.q₀ : ℕ) ^ G.e * G.B₀ * G.topModulus
  exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _)))

theorem base_mul_remainder_le_common_bound : G.B₀ * G.topModulus ≤ G.S * G.u * G.B₀ * G.topModulus := by
  have h1 : 1 ≤ G.S := pow_pos G.q₀.2.pos _
  have h2 : 1 ≤ G.u := pow_pos G.q₀.2.pos _
  calc G.B₀ * G.topModulus = 1 * 1 * G.B₀ * G.topModulus := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl) le_rfl

theorem card_coord_subfamily_le (p : Fin G.n → Prop) [DecidablePred p] :
    Fintype.card ((a : {i : Fin G.n // p i}) → ResidueVector D (G.stepModulus a.1)) ≤
      (G.S * G.u * G.B₀ * G.topModulus) ^ (Fintype.card D * Fintype.card {i : Fin G.n // p i}) := by
  rw [Fintype.card_pi]
  calc ∏ a : {i : Fin G.n // p i}, Fintype.card (ResidueVector D (G.stepModulus a.1))
      ≤ ∏ _a : {i : Fin G.n // p i}, (G.S * G.u * G.B₀ * G.topModulus) ^ Fintype.card D :=
        Finset.prod_le_prod' fun a _ => by
          rw [Fintype.card_fun, ZMod.card]
          exact Nat.pow_le_pow_left (iteratedBound_le_common_bound G _) _
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]

theorem card_base_mul_remainder_le :
    Fintype.card (ResidueVector D G.B₀) * Fintype.card (ResidueVector D G.topModulus) ≤ (G.S * G.u * G.B₀ * G.topModulus) ^ Fintype.card D := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card, ← mul_pow]
  exact Nat.pow_le_pow_left (base_mul_remainder_le_common_bound G) _

end BlockProjections

theorem nondegenerate_triple_low_high {k : ℕ} (hk : k < G.n) : Uniform2 (fun ω => (G.X k ω, low G k ω, high G k ω)) :=
  G.exists_uniform_multiplier_of_lifts.comp (uniform_fibers_surjective_add_hom (BlockProjections.proj G k hk) (BlockProjections.surjective_proj3 G k hk))

theorem splitValues_inl_determinedBy_low {k : ℕ} (hk : k < G.n) (a : Fin k) : determinedBy (encodedDigit G k (.inl a)) (low G k) := by
  have ha := a.2
  rw [BlockProjections.splitValues_inl_eq_coord]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem cutValues_inl_determinedBy_low (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (a : Fin k) :
    determinedBy (encodedSmall G c₀ k (.inl a)) (low G k) := by
  have ha := a.2
  rw [BlockProjections.cutValues_inl_eq_coord]
  intro ω ω' e
  exact congrFun e ⟨⟨a, by omega⟩, ha⟩

theorem splitValues_inr_determinedBy_high {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) : determinedBy (encodedDigit G k (.inr j)) (high G k) := by
  unfold encodedDigit
  exact BlockProjections.determinedBy_coordReduce (BlockProjections.largeCoords_determinedBy_high G hk j)

theorem cutValues_inr_determinedBy_high (c₀ : ℤ) {k : ℕ} (hk : k < G.n) (j : Fin (G.n - k)) :
    determinedBy (encodedSmall G c₀ k (.inr j)) (high G k) := by
  unfold encodedSmall
  exact BlockProjections.determinedBy_coordReduce (BlockProjections.smallCoords_determinedBy_high G c₀ hk j)

theorem nondegenerate_splitValues {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Uniform2 (encodedDigit G k γ) := by
  rcases γ with a | j
  · rw [BlockProjections.splitValues_inl_eq_coord]
    exact BlockProjections.nondegenerate_coord6 G (by have := a.2; omega)
  · have hj := j.2
    show Uniform2 (fun ω => coordReduce b (G.M (k + 1 + j)) (G.digitPrefix k (k + 1 + j) ω))
    rw [BlockProjections.largeCoords_eq_large_of_not_lt G (by omega)]
    exact G.reduce_level_nondegenerate (by omega)

theorem nondegenerate_cutValues {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    Uniform2 (encodedSmall G c₀ k γ) := by
  rcases γ with a | j
  · rw [BlockProjections.cutValues_inl_eq_coord]
    exact BlockProjections.nondegenerate_coord6 G (by have := a.2; omega)
  · have hj := j.2
    unfold encodedSmall
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · refine BlockProjections.nondegenerate_coordReduce_congr (q := G.stepModulus (k + 1 + j)) (by simp [familyModulusWithTop, stepIndex, ht]) ?_
      show Uniform2 (fun ω => coordReduce b (G.stepModulus (k + 1 + j)) (G.smallWithTop c₀ k (k + 1 + j) ω))
      rw [BlockProjections.smallWithTop_eq_small G c₀ (by omega) (by omega)]
      exact G.nondegenerate_coordReduce_small hc ht
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      refine BlockProjections.nondegenerate_coordReduce_congr (q :=           G.topModulus) (by simp [familyModulusWithTop, stepIndex, ht]) ?_
      show Uniform2 (fun ω => coordReduce b G.topModulus (G.smallWithTop c₀ k (k + 1 + j) ω))
      rw [hn, BlockProjections.smallWithTop_top_eq_R G c₀ (by       omega)]
      simp only [coordReduce_integerLift]
      exact BlockProjections.nondegenerate_R2 G

theorem integerLift_encodedDigit_eq {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => lift2 b (encodedDigit G k γ ω)) = G.digitPrefix k (stepIndex G k γ) := by
  rcases γ with a | j
  · funext ω
    show lift2 b (coordReduce b (G.stepModulus a) (G.digitPrefix k a ω)) = G.digitPrefix k a ω
    rw [BlockProjections.largeCoords_eq_lift_of_lt G a.2]
    exact congrArg (lift2 b) (coordReduce_integerLift b _)
  · have hj := j.2
    show (fun ω => lift2 b (coordReduce b (G.M (k + 1 + j)) (G.digitPrefix k (k + 1 + j) ω))) = G.digitPrefix k (k + 1 + j)
    rw [BlockProjections.largeCoords_eq_large_of_not_lt G (by omega)]
    exact G.integerLift_reduce_level (by omega)

theorem integerLift_encodedSmall_eq {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) :
    (fun ω => lift2 b (encodedSmall G c₀ k γ ω)) = G.smallWithTop c₀ k (stepIndex G k γ) := by
  rcases γ with a | j
  · funext ω
    show lift2 b (coordReduce b (G.stepModulus a) (G.smallWithTop c₀ k a ω)) = G.smallWithTop c₀ k a ω
    rw [BlockProjections.smallCoords_eq_lift_of_lt G c₀ a.2]
    exact congrArg (lift2 b) (coordReduce_integerLift b _)
  · have hj := j.2
    funext ω
    show lift2 b (coordReduce b (familyModulusWithTop G k (.inr j)) (G.smallWithTop c₀ k (k + 1 + j) ω)) = G.smallWithTop c₀ k (k + 1 + j) ω
    by_cases ht : k + 1 + (j : ℕ) < G.n
    · rw [BlockProjections.integerLift_coordReduce_congr (q' := G.stepModulus (k + 1 + j)) (by simp [familyModulusWithTop, ht]),
        BlockProjections.smallWithTop_eq_small G c₀ (by omega) (by omega)]
      exact congrFun (G.integerLift_coordReduce_small hc ht) ω
    · have hn : k + 1 + (j : ℕ) = G.n := by omega
      rw [BlockProjections.integerLift_coordReduce_congr (q' := G.topModulus)  (by simp [familyModulusWithTop, ht]), hn,
        BlockProjections.smallWithTop_top_eq_R G c₀ (by omega)]
      exact congrArg (lift2 b) (coordReduce_integerLift b (G.R ω))

theorem card_prefixSpace_le (k : ℕ) :
    Fintype.card (PrefixSpace G k) ≤ (G.S * G.u * G.B₀ * G.topModulus) ^ (Fintype.card D * (G.n + 1)) := by
  have hc : Fintype.card {i : Fin G.n // (i : ℕ) < k} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  exact (BlockProjections.card_coord_subfamily_le G (fun i => (i : ℕ) < k)).trans
    (Nat.pow_le_pow_right (BlockProjections.common_modulus_bound_pos G) (Nat.mul_le_mul_left _ (hc.trans (Nat.le_succ _))))

theorem card_tailSpace_le (k : ℕ) :
    Fintype.card (TailSpace G k) ≤ (G.S * G.u * G.B₀ * G.topModulus) ^ (Fintype.card D * (G.n + 1)) := by
  have hA := BlockProjections.card_coord_subfamily_le G (fun i => k < (i : ℕ))
  have hc : Fintype.card {i : Fin G.n // k < (i : ℕ)} ≤ G.n := (Fintype.card_subtype_le _).trans (by simp)
  rw [Fintype.card_prod, Fintype.card_prod]
  calc _ ≤ (G.S * G.u * G.B₀ * G.topModulus) ^ (Fintype.card D * Fintype.card {i : Fin G.n // k < (i : ℕ)}) *
        (G.S * G.u * G.B₀ * G.topModulus) ^ Fintype.card D := Nat.mul_le_mul hA (BlockProjections.card_base_mul_remainder_le G)
    _ = (G.S * G.u * G.B₀ * G.topModulus) ^ (Fintype.card D * (Fintype.card {i : Fin G.n // k < (i : ℕ)} + 1)) := by
        rw [← pow_add, mul_add, mul_one]
    _ ≤ _ := Nat.pow_le_pow_right (BlockProjections.common_modulus_bound_pos G) (Nat.mul_le_mul_left _ (by omega))

end ZeroEstimates.Field.ChainGluingData.EmbeddingCoords
