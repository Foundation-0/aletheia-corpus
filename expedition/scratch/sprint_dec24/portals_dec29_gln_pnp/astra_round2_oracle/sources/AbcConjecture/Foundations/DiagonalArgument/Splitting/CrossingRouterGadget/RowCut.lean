module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.WordNets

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

section
variable {V K : Type} [CommRing K]

def unc (row : Bool) (a b : Bool → V) : Fin 4 → V := ![a true, cond row b a false, b true, cond row a b false]

lemma prod_corners_of_row (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (crossingCorner row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, crossingCorner] <;> ring

def squareWires (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma wires_sdOf_eq_ite (row sd b c : Bool) (cut int : Bool → V) :
    squareWires row cut int (sdOf (crossingCorner row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_eq_sum_sum_wires [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (squareWires row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun q : (Bool → V) × (Bool → V) => squareWires row q.1 q.2) ?_ _ _ fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2 ⟨fun u => (fun t => u (sdOf (crossingCorner row false !t) !row),
    fun sd => u (sdOf (crossingCorner row sd true) row)), fun q => ?_, fun u => ?_⟩
  · ext t <;> simp [wires_sdOf_eq_ite]
  · ext e; cases row <;> fin_cases e <;> rfl

lemma sum_option_curry {A B : Type} [Fintype V] [Fintype A] [Fintype B] (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun q o => o.elim q.1 fun p => q.2 p.1 p.2, fun z => (z none, fun a b => z (some (a, b))),
    fun _ => rfl, fun z => by ext (_ | _) <;> rfl⟩ _ _ fun _ => rfl

lemma exists_slots {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (Car : O → Prop)
    (h : card {o // Car o} = card M) : ∃ rd : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ Car o → z o = 0) → ∑ z, f z = ∑ θ : M → V, f fun o => (rd o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  refine ⟨fun o => if c : Car o then some (e ⟨o, c⟩) else none, fun f hf => ?_⟩
  refine (Fintype.sum_of_injective (fun (θ : M → V) o => (if c : Car o then some (e ⟨o, c⟩) else none).elim 0 θ)
    (fun θ θ' k => funext fun m => ?_) _ _ (fun z hz => ?_) fun _ => rfl).symm
  · simpa [(e.symm m).2] using congrFun k (e.symm m).1
  · by_contra hne
    refine hz ⟨fun m => z (e.symm m).1, funext fun o => ?_⟩
    by_cases c : Car o
    · simp [c]
    · simp [c, hf z hne o c]

lemma prod_sum_diag {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') : ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases e : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c, v, hc⟩ := e
    have dead : ∀ c' v', c' ≠ c → Φ c' v' = 0 := fun c' v' n => by_contra fun k => n (h _ _ _ _ k hc)
    rw [Fintype.sum_eq_single c fun c' n => prod_eq_zero (mem_univ v₀) (dead c' v₀ n)]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c fun c' n => dead c' v n
  · push Not at e
    rw [prod_eq_zero (mem_univ v₀) (by simp [e]), sum_eq_zero fun c _ => prod_eq_zero (mem_univ v₀) (e c v₀)]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool} {ψ : (Fin 4 → Fin 4 → BitWord l) → WeightRing}

def Row (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → BitWord l) → WeightRing) : Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → BitWord l) → WeightRing, (∀ sd, IsWordNet D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (crossingCorner row sd p.1) p.2) θ)

lemma Row.mono {s' : ℕ} (h : Row D j s row M ψ) (hs : s ≤ s') : Row D j s' row M ψ :=
  let ⟨B, h1, h2⟩ := h; ⟨B, fun sd => (h1 sd).mono hs, h2⟩

lemma Row.net (h : Row D j s row M ψ) :
    IsWordNet D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → BitWord l => ψ fun v t => a (v, t) := by
  obtain ⟨B, h1, h2⟩ := h
  have side := fun sd => (h1 sd).comp (κ := Fin 4 × Fin 4 ⊕ M)
    (t := fun y => Sum.elim (fun p => y (.inl (crossingCorner row sd p.1, p.2))) fun m => y (.inr m))
    (by rintro (p | m) <;> exact IsWordLiteral.var _)
  exact ((IsWordNet.prod side).sum.mono (by simp)).congr fun a => h2 _

lemma Row.send (h : IsWordNet D j s fun a : Fin 4 × Fin 4 → BitWord l => ψ fun v t => a (v, t)) (hM : card M = 8) :
    Row D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  let z : Fin 4 → Fin 4 → Bool × Fin 4 ⊕ M := fun v t =>
    unc row (fun b => Sum.inl (b, t)) (fun b => Sum.inr (q (b, t))) v
  refine ⟨fun sd w => cond sd (ind (∀ m, w (.inr m) = w (.inl (q.symm m)))) (ψ fun v t => w (z v t)), ?_, fun x => ?_⟩
  · rintro (_ | _)
    · exact (h.comp (t := fun w p => w (z p.1 p.2)) fun _ => IsWordLiteral.var _).mono (by omega)
    · exact (IsWordNet.eq Sum.inr fun m => Sum.inl (q.symm m)).mono (by rw [hM]; omega)
  · simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, Sum.elim_inl, Sum.elim_inr, ← funext_iff, sum_ind']
    congr 1; funext v t
    cases row <;> fin_cases v <;> simp [z, unc, crossingCorner]

abbrev PartyVariable := Option (Fin 4 ⊕ Bool × Fin 5)
def pv {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : PartyVariable → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def square (B : Fin 4 → (PartyVariable → BitWord l) → WeightRing) (x : Fin 4 → Fin 4 → BitWord l) : WeightRing :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → BitWord l, ∏ v, B v (pv θ (x v) fun c => u (sdOf v c))

def sideOf (B : Fin 4 → (PartyVariable → BitWord l) → WeightRing) (row sd : Bool) (x : Bool × Fin 4 → BitWord l)
    (z : Option (Bool × Fin 5) → BitWord l) : WeightRing :=
  ∑ i : Fin 5 → BitWord l, ∏ b, B (crossingCorner row sd b)
    (pv (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (PartyVariable → BitWord l) → WeightRing}

omit [Val] in
lemma square_eq (row : Bool) (x : Fin 4 → Fin 4 → BitWord l) :
    square B x = ∑ z, ∏ sd, sideOf B row sd (fun p => x (crossingCorner row sd p.1) p.2) z := by
  simp only [square, sum_eq_sum_sum_wires row, prod_corners_of_row row, wires_sdOf_eq_ite]
  exact (sum_option_curry _).trans (sum_congr rfl fun z _ => sum_pi_prod fun sd (i : Fin 5 → BitWord l) =>
    ∏ b, B (crossingCorner row sd b) (pv (z none) (x (crossingCorner row sd b)) fun c =>
      if c = row then i else fun q => z (some (b == sd, q))))

lemma sideOf_net (hB : ∀ v, IsWordNet D j s (B v)) (rd : Option (Bool × Fin 5) → Option M) (row sd : Bool) :
    IsWordNet D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → BitWord l =>
      sideOf B row sd (fun p => a (.inl p)) fun o => (rd o).elim 0 fun m => a (.inr m) := by
  have party := fun b => (hB (crossingCorner row sd b)).comp (κ := (Bool × Fin 4 ⊕ M) ⊕ Fin 5)
    (t := fun y => pv ((rd none).elim 0 fun m => y (.inl (.inr m))) (fun t => y (.inl (.inl (b, t))))
      fun c => if c = row then fun q => y (.inr q)
        else fun q => (rd (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m))) (by
      rintro (_ | t | ⟨c, q⟩)
      · exact IsWordLiteral.opt _ _
      · exact IsWordLiteral.var _
      · by_cases e : c = row <;> simp only [pv, e, Option.elim_some, Sum.elim_inr, ite_true, ite_false]
        exacts [IsWordLiteral.var _, IsWordLiteral.opt _ _])
  exact ((IsWordNet.prod party).sum.mono (by simp)).congr fun a => rfl

omit [Val] in
lemma sideOf_support {car : Fin 5 → Prop} (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ car q → y (some (.inr (!row, q))) = 0)
    {x z} (h : sideOf B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ car q) : z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (prod_ne_zero_iff.1 hi (!t) (mem_univ _)) q hq
  simpa [pv] using this

lemma Row.cut (hB : ∀ v, IsWordNet D j s (B v)) (car : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ car q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, car p.2} = card M) :
    Row D j (5 * 2 ^ l + 2 * s) row M (square B) := by
  obtain ⟨rd, hrd⟩ := exists_slots (V := BitWord l) (K := WeightRing) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, car p.2) (by convert hM)
  refine ⟨_, sideOf_net hB rd row, fun x => ?_⟩
  rw [square_eq row x, hrd]
  · rfl
  rintro z hz (_ | ⟨t, q⟩) ho
  · simp at ho
  · exact sideOf_support h0 (prod_ne_zero_iff.1 hz false (mem_univ _)) t (by simpa using ho)

end
end AbcFoundations.Diagonal.Splitting
