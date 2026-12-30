module

public import AbcConjecture.Foundations.DiagonalArgument.Rewriting
import AbcConjecture.Foundations.DiagonalArgument.Expansion.HeavyUseCount

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section

def Exp (D i : ℕ) (p : UseSizes) (u m : ℕ) {X A : Type} [Fintype A] (f : X → WeightRing) (f' : X → A → WeightRing)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → WeightRing) (I : Y → U → Prop) (g : Y → U → UseState → WeightRing),
    card U ≤ u ∧ (∀ y, VariablesInRange 0 i (L y)) ∧ ∑ y, nrm D (L y) ≤ 2 ^ m ∧ (∀ y v, Tri D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, ind (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → UseState, ind (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, ind (n x a = k) * f' x a

namespace Exp
variable {D i u u' m m' : ℕ} {p : UseSizes} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → WeightRing} {f' : X → A → WeightRing} {n : X → A → Bool → ℕ}

private lemma normal (h : Exp D i p u m f f' n) (x : X) : ExpOn D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine ExpOn.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have tally : SumsAgreeByCount (fun t : Y × (U → UseState) => heavyUseCount t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← sum_terms L g fun c => ind (c = k)]
    simp only [funext_iff, heavyUseCount]
  rw [sum_terms, tally.weight G]
private lemma of_on {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, ExpOn D i p U m (f x) (f' x) (n x)) :
    Exp D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => ind (c = k)]
  simp only [funext_iff, heavyUseCount]

lemma mono (h : Exp D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : Exp D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, rest⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), rest⟩
lemma congr (h : Exp D i p u m f f' n) {g : X → WeightRing} {g' : X → A' → WeightRing} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, ind (n' x a = k) * g' x a = ∑ a, ind (n x a = k) * f' x a) : Exp D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma one {I : X → Prop} {g : X → UseState → WeightRing} (h : ∀ x, Tri D i p (I x) (g x)) :
    Exp D i p 1 0 (fun x => ind (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine of_on (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => IsSignOrZero.one.ep, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit UseState) _ _ fun st => ?_
  have count : heavyUseCount st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [heavyUseCount, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, VariablesInRange 0 i (f x)) (hn : ∀ x, nrm D (f x) ≤ 2 ^ m) :
    Exp D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine of_on (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → UseState) : heavyUseCount st = fun _ => 0 := funext fun c => by simp [heavyUseCount]
  simp [none, mul_comm]
lemma prod {f : J → X → WeightRing} {f' : J → X → A → WeightRing} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, Exp D i p u m (f j) (f' j) (n j)) :
    Exp D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine of_on (U := J × Fin u) (by simp) fun x => ?_
  convert ExpOn.prod fun j => (h j).normal x using 2
  funext c
  rw [Finset.sum_apply]
lemma under (h : Exp D i p u m f f' n) (M : X' → B → WeightRing) (r : X' → B → X) (he : ∀ x b, VariablesInRange 0 i (M x b))
    (hn : ∀ x, ∑ b, nrm D (M x b) ≤ 2 ^ m') : Exp D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  of_on (U := Fin u) (by simp) fun x => ExpOn.under (fun b => h.normal (r x b)) (M x) (he x) (hn x)
theorem rw {Fr : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → WeightRing}
    {f' : Z × T × T → A → WeightRing} {n} (H : Exp Fr.D i p u m f f' n) (hF : Fr.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + Fr.s ≤ h') (hp : p.Fits h' u σ) :
    RewritesAtCenter Fr h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, ind (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.normal
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (RewritesAtCenter.expand (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => ind (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (IsSignOrZero.ind _).ep.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [ind_neg e, zero_mul, nrm_zero]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [ind_neg e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [ind_neg e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => ind (∀ c, k c ≤ σ)]
    simp only [ind_true, one_mul, Bud, heavyUseCount]
end Exp

end
end AbcFoundations.Diagonal
