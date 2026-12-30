import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Quotient.Card

noncomputable section
namespace PCurvatureTheory.Frob.Lengths
open Matrix Real
variable {M A B C R O : Type} [CommRing R] [CommRing O]

def size (a : M → A) : ℝ := log (Nat.card (Set.range a))

theorem size_le_add [Nonempty M] [Finite A] [Finite C] {a : M → A} {b : M → B} (c : M → C) (h : ∀ x y, a x = a y → c x = c y → b x = b y) :
    size b ≤ size a + log (Nat.card C) := by
  have := Nonempty.map c ‹_›
  have inj : Function.Injective fun y : Set.range b => (Set.rangeFactorization a y.2.choose, c y.2.choose) := fun x y e =>
    Subtype.ext (x.2.choose_spec.symm.trans ((h _ _ congr(($e).1.1) congr(($e).2)).trans y.2.choose_spec))
  have := Finite.of_injective _ inj
  rw [size, size, ← log_mul (mod_cast Nat.card_pos.ne') (mod_cast Nat.card_pos.ne'), ← Nat.cast_mul, ← Nat.card_prod]
  exact log_le_log (mod_cast Nat.card_pos) (mod_cast Nat.card_le_card_of_injective _ inj)

theorem size_le [Nonempty M] [Finite A] {a : M → A} {b : M → B} (h : ∀ x y, a x = a y → b x = b y) : size b ≤ size a := by
  simpa using size_le_add (fun _ => ()) fun x y e _ => h x y e

theorem size_pi (a : M → A) {N : ℕ} {c : C → Fin N → M} (h : c.Surjective) : size (fun x k => a (c x k)) = N * size a := by
  have : Set.range (fun x k => a (c x k)) = _ := (h.range_comp (Pi.map fun _ => a)).trans (Set.range_piMap _)
  rw [size, this, Nat.card_congr (Equiv.Set.univPi _), Nat.card_fun]
  simp [size]

variable [Fintype A] [Fintype B] [Fintype C] [Fintype M]

theorem size_le_of_factor [Finite R] {d : R} {L : Matrix A B R} {L' : Matrix C M R} {P : Matrix A C R} {Q : Matrix M B R} (e : d • L = P * L' * Q) :
    size L.mulVec ≤ size L'.mulVec + Nat.card A * log (Nat.card (R ⧸ Ideal.span {d})) := by
  let g := LinearMap.toSpanSingleton R R d
  have card : Nat.card (R ⧸ Ideal.span {d}) = Nat.card g.ker := by
    have := g.ker.card_eq_card_quotient_mul_card
    rw [Nat.card_congr g.quotKerEquivRange.toEquiv, g.range.card_eq_card_quotient_mul_card, mul_comm, Nat.mul_left_inj Nat.card_pos.ne'] at this
    rwa [LinearMap.range_toSpanSingleton] at this
  let c (x : R) : g.ker := ⟨x - Function.invFun g (g x), by rw [LinearMap.mem_ker, map_sub, Function.apply_invFun_apply (f := g), sub_self]⟩
  refine (size_le_add (a := L'.mulVec ∘ Q.mulVec) (fun x a => c ((L *ᵥ x) a)) fun x y h k => funext fun a => ?_).trans (add_le_add ?_ ?_)
  · have : d • L *ᵥ x = d • L *ᵥ y := by simpa only [← smul_mulVec, e, ← mulVec_mulVec, Function.comp] using congr(P *ᵥ $h)
    have : g ((L *ᵥ x) a) = g ((L *ᵥ y) a) := by simpa [g, mul_comm] using congr($this a)
    simpa only [c, this, sub_left_inj] using congr(($k a).1)
  · exact log_le_log (mod_cast Nat.card_pos) (mod_cast Nat.card_mono (Set.toFinite _) (Set.range_comp_subset_range _ _))
  · rw [Nat.card_fun, card, Nat.cast_pow, log_pow]

def Through (L : Matrix A B O) (L' : Matrix C M O) : Prop := ∃ d ≠ (0 : O), ∃ (P : Matrix A C O) (Q : Matrix M B O),
  ∀ (R : Type) [CommRing R] (ρ : O →+* R), ρ d • L.map ρ = P.map ρ * L'.map ρ * Q.map ρ

theorem exists_through [IsDomain O] (L : Matrix A B O) : ∃ r, Through L (1 : Matrix (Fin r) (Fin r) O) ∧ Through (1 : Matrix (Fin r) (Fin r) O) L := by
  classical
  let k := FractionRing O
  let f := algebraMap O k
  have clear {A B : Type} [Fintype A] [Fintype B] (P : Matrix A B k) : ∃ d ≠ 0, ∃ P' : Matrix A B O, P'.map f = f d • P := by
    obtain ⟨d, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) fun x : A × B => P x.1 x.2
    choose P' h using h
    exact ⟨d, nonZeroDivisors.coe_ne_zero d, of fun a b => P' (a, b), Matrix.ext fun a b => (h _).trans (Algebra.smul_def _ _)⟩
  have thr {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] {L : Matrix A B O} {L' : Matrix C M O} (P : Matrix A C k) (Q : Matrix M B k)
      (e : L.map f = P * L'.map f * Q) : Through L L' := by
    obtain ⟨a, a0, P', hP⟩ := clear P
    obtain ⟨b, b0, Q', hQ⟩ := clear Q
    have sm {R : Type} [CommRing R] (ρ : O →+* R) (d : O) : (d • L).map ρ = ρ d • L.map ρ := by ext; simp
    have : (b * a) • L = P' * L' * Q' := Matrix.map_injective (f := f) (IsFractionRing.injective O k) (by
      simp only [sm, Matrix.map_mul, hP, hQ, e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul])
    exact ⟨b * a, mul_ne_zero b0 a0, P', Q', fun R _ ρ => by simp only [← sm, this, Matrix.map_mul]⟩
  let l := toLin' (L.map f)
  let e := (Module.finBasis k l.range).equivFun
  let a := l.range.subtype ∘ₗ e.symm.toLinearMap
  let b := e.toLinearMap ∘ₗ l.rangeRestrict
  have : L.map f = a.toMatrix' * b.toMatrix' := by
    rw [← LinearMap.toMatrix'_comp, show a ∘ₗ b = l from LinearMap.ext fun x => congrArg Subtype.val (e.symm_apply_apply (l.rangeRestrict x)), LinearMap.toMatrix'_toLin']
  obtain ⟨a', ha⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e.symm.injective))
  obtain ⟨b', hb⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (e.surjective.comp l.surjective_rangeRestrict))
  refine ⟨_, thr a.toMatrix' b.toMatrix' (by simpa using this), thr a'.toMatrix' b'.toMatrix' ?_⟩
  rw [this, ← Matrix.mul_assoc, Matrix.mul_assoc, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp b, ha, hb]
  simp

theorem size_rank {k : Type} [Field k] (f : O →+* k) (inj : Function.Injective f) (L : Matrix A B O) {R : ℕ → Type} [∀ m, CommRing (R m)]
    [∀ m, Finite (R m)] (ρ : ∀ m, O →+* R m) (h : ∀ d ≠ 0, ∃ C, ∀ m, Nat.card (R m ⧸ Ideal.span {ρ m d}) ≤ C) :
    ∃ C, ∀ m, |size (L.map (ρ m)).mulVec - (L.map f).rank * log (Nat.card (R m))| ≤ C := by
  have := inj.isDomain f
  have key {A B C M : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] {L : Matrix A B O} {L' : Matrix C M O} (t : Through L L') :
      (L.map f).rank ≤ (L'.map f).rank ∧ ∃ C, ∀ m, size (L.map (ρ m)).mulVec - size (L'.map (ρ m)).mulVec ≤ C := by
    obtain ⟨d, d0, P, Q, e⟩ := t
    obtain ⟨c, hc⟩ := h d d0
    refine ⟨?_, Nat.card A * log c, fun m => sub_le_iff_le_add'.2 ((size_le_of_factor (e _ (ρ m))).trans ?_)⟩
    · rw [(eq_inv_smul_iff₀ ((map_ne_zero_iff f inj).2 d0)).2 (e _ f), ← Matrix.mul_smul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · have := Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := .span {ρ m d}))
      gcongr
      exacts [mod_cast Nat.card_pos, hc m]
  obtain ⟨r, a, b⟩ := exists_through L
  obtain ⟨a, c, hc⟩ := key a
  obtain ⟨b, c', hc'⟩ := key b
  refine ⟨max c c', fun m => ?_⟩
  convert abs_sub_le_iff.2 ⟨le_max_of_le_left (hc m), le_max_of_le_right (hc' m)⟩ using 3
  rw [size, Function.Surjective.range_eq fun x => ⟨x, by simp⟩]
  simp [a.antisymm b, Nat.card_fun]

end PCurvatureTheory.Frob.Lengths
