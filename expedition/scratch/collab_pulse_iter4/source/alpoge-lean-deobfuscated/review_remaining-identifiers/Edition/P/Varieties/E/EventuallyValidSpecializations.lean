/- Reading edition
Introduces properties holding for all large exponents once finitely many parameters lie in
a set, closes them under conjunction, and derives eventual local chart data.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.R.RelationMapAndSpreadingOut

set_option autoImplicit false

open MvPolynomial
open Filter hiding map

namespace ProjectiveVarieties2.E

namespace EventualSpecialization
variable {K P J : Type} [Field K] {N : ℕ} {p q : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop}

def EventuallySpecializes (p : ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop) : Prop := ∃ T : Set K, T.Finite ∧
  ∀ᶠ e in atTop, ∀ (L : Type) [Field L] (φ : K →+* L) (Z : Set L), φ '' T ⊆ Z → p L φ Z e

theorem EventuallySpecializes.mono (h : EventuallySpecializes p) (i : ∀ (L : Type) [Field L] φ Z e, p L φ Z e → q L φ Z e) : EventuallySpecializes q :=
  h.imp fun _ a => ⟨a.1, a.2.mono fun e b L _ φ Z s => i L φ Z e (b L φ Z s)⟩

theorem EventuallySpecializes.conj2 (h : EventuallySpecializes p) (h' : EventuallySpecializes q) : EventuallySpecializes fun L _ φ Z e => p L φ Z e ∧ q L φ Z e := by
  obtain ⟨T, f, a⟩ := h
  obtain ⟨T', f', a'⟩ := h'
  exact ⟨_, f.union f', (a.and a').mono fun e b L _ φ Z s => ⟨b.1 L φ Z ((Set.image_mono Set.subset_union_left).trans s),
    b.2 L φ Z ((Set.image_mono Set.subset_union_right).trans s)⟩⟩

theorem EventuallySpecializes.all [Finite P] {r : P → ∀ (L : Type) [Field L], (K →+* L) → Set L → ℕ → Prop} (h : ∀ i, EventuallySpecializes (r i)) :
    EventuallySpecializes fun L _ φ Z e => ∀ i, r i L φ Z e := by
  choose T f a using h
  exact ⟨_, Set.finite_iUnion f, (eventually_all.2 a).mono fun e b L _ φ Z s i =>
    b i L φ Z ((Set.image_mono (Set.subset_iUnion T i)).trans s)⟩

theorem eventuallySpecializes_bounded_map (f : Poly2 N K) : EventuallySpecializes fun _ _ φ Z e => HasBoundedDegreeCoeffsIn Z e (map φ f) :=
  ⟨Set.range f.coeff, ((f.support.finite_toSet.image f.coeff).insert 0).subset (by
    rintro _ ⟨α, rfl⟩
    by_cases h : f.coeff α = 0
    exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩]), (eventually_ge_atTop f.totalDegree).mono fun e h L _ φ Z s =>
      ⟨(Finset.sup_mono (support_map_subset φ f)).trans h, fun α => s ⟨_, ⟨α, rfl⟩, (coeff_map φ f α).symm⟩⟩⟩

theorem mem_hom_iff_intertwines [Fintype J] {H : J → Poly2 N K} {f : Poly2 N K} (h : f ∈ gen H) (k : ℕ) :
    EventuallySpecializes fun _ _ φ Z e => k ≤ e ∧ HasBoundedIdealRepresentation Z e (quarterMin φ H) (map φ f) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  refine EventuallySpecializes.conj2 ⟨∅, Set.finite_empty, (eventually_ge_atTop k).mono fun e h _ _ _ _ _ => h⟩
    ((EventuallySpecializes.all fun j => eventuallySpecializes_bounded_map (c j)).mono fun L _ φ Z e h => ⟨_, h, ?_⟩)
  simp [quarterMin]

theorem exists_pow_sub_minor_combination_mem (saturation7 : SaturationLaws) [Fintype J] {c : ℕ} {G : J → Poly2 N K} (h : IsLocalCompleteIntersection c G) (l : Fin N) :
    ∃ (h : (Fin c → J) × (Fin c → Fin N) → Poly2 N K) (k : ℕ), (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
      X l ^ k - ∑ u, h u * jacobianMinor G u.1 u.2 ∈ gen G := by
  classical
  let I : Ideal (Poly2 N K) :=
    { carrier := {f | ∃ h : (Fin c → J) × (Fin c → Fin N) → Poly2 N K, (∀ u j, h u * G j ∈ gen (G ∘ u.1)) ∧
        f - ∑ u, h u * jacobianMinor G u.1 u.2 ∈ gen G}
      add_mem' := fun ⟨h, a, b⟩ ⟨h', a', b'⟩ => ⟨h + h', fun u j => by simpa [add_mul] using add_mem (a u j) (a' u j), by
        simpa [add_mul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem b b'⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := fun r f ⟨h, a, b⟩ => ⟨fun u => r * h u, fun u j => by
        rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (a u j), by
        simpa [mul_assoc, mul_sub, Finset.mul_sum] using Ideal.mul_mem_left _ r b⟩ }
  obtain ⟨k, h', a, b⟩ := (saturation7 N K I).2.2.2.2.1 1 (fun k _ φ x o => by
    obtain ⟨ι, κ, g, a, b⟩ := h k φ x ⟨o.1, fun f m => o.2 f ⟨0, by simp, by simpa using m⟩⟩
    refine (b (o.2 _ ⟨Pi.single (ι, κ) g, fun u j => ?_, ?_⟩)).elim
    · by_cases e : u = (ι, κ)
      · subst e
        simpa using a j
      · simp [Pi.single_eq_of_ne e]
    · rw [Finset.sum_eq_single (ι, κ) (fun u _ e => by simp [Pi.single_eq_of_ne e]) (by simp)]
      simp) l
  exact ⟨h', k, a, by rwa [mul_one] at b⟩

end EventualSpecialization
open EventualSpecialization

theorem local_chart_eventual_of_criteria : DirectionsIncluded → ArithmeticToolkit → EventualCertificatesExist := fun o _ N n d a b K J _ _ G le ⟨_, equivE, e', γ, can⟩ => by
  have c := (o.hEvaluationTransfer N n a b e' K J G γ equivE le can.1).1 can
  choose h k₁ h1 h2 using exists_pow_sub_minor_combination_mem o.sat equivE
  choose k₂ h3 using (o.sat N K (gen (Sum.elim G fun u : Fin N × _ => γ u.1 u.2))).2.2.2.2.1 1 fun k _ φ x m => by
    obtain ⟨l, S, q⟩ := (c k φ x (((o.gen N K J G).1 k φ x).1.2
      ⟨m.1, fun j => m.2 _ (Ideal.subset_span ⟨.inl j, rfl⟩)⟩)).1
    exact (q (m.2 _ (Ideal.subset_span ⟨.inr (l, S), rfl⟩))).elim
  choose k₃ h4 using fun (ι : Fin (N - (n + 1)) → J) κ μ l₁ l₂ S S' => o.radical N _ K J G equivE
    (rel e' γ (G ∘ ι) κ μ l₁ l₂ S S') (AlgebraicClosure K) (algebraMap _ _) fun x m => (c _ _ x m).2 ι κ μ l₁ l₂ S S'
  obtain ⟨T, f, q⟩ := (EventuallySpecializes.all fun l => EventuallySpecializes.all fun S => eventuallySpecializes_bounded_map (γ l S)).conj2 (EventuallySpecializes.all fun l =>
    ((EventuallySpecializes.all fun u => (eventuallySpecializes_bounded_map (h l u)).conj2 (EventuallySpecializes.all fun j => mem_hom_iff_intertwines (h1 l u j) 0)).conj2 (mem_hom_iff_intertwines (h2 l) (k₁ l))).conj2
      ((mem_hom_iff_intertwines (h3 l) (k₂ l)).conj2 (EventuallySpecializes.all fun ι => EventuallySpecializes.all fun κ => EventuallySpecializes.all fun μ => EventuallySpecializes.all fun l₁ => EventuallySpecializes.all fun l₂ =>
        EventuallySpecializes.all fun S => EventuallySpecializes.all fun S' => mem_hom_iff_intertwines (h4 ι κ μ l₁ l₂ S S' l) (k₃ ι κ μ l₁ l₂ S S' l))))
  refine ⟨T, e', γ, f, q.mono fun e q L _ φ Z s => ?_⟩
  obtain ⟨hMapForm, hScalarsFormula⟩ := q L φ Z s
  refine ⟨fun l S => ⟨(can.1 l S).map φ, hMapForm l S⟩, fun l => ?_⟩
  obtain ⟨⟨r1, r2⟩, hFormula, hRest⟩ := hScalarsFormula l
  refine ⟨⟨fun u => map φ (h l u), fun u => ⟨(r1 u).1, fun j => ?_⟩, _, r2.1, ?_⟩, ⟨_, hFormula.1, ?_⟩,
    fun ι κ μ l₁ l₂ S S' => ⟨_, (hRest ι κ μ l₁ l₂ S S').1, ?_⟩⟩
  · have := ((r1 u).2 j).2
    rwa [map_mul] at this
  · simpa only [map_sub, map_pow, map_X, map_sum, map_mul, ((o.gen N K J G).2.2.2 L φ).2.1] using r2.2
  · have := hFormula.2
    rw [mul_one, map_pow, map_X] at this
    convert this using 1
    funext u
    rcases u with u | u <;> rfl
  · have := (hRest ι κ μ l₁ l₂ S S').2
    rwa [map_mul, map_pow, map_X, SpreadingOutProperties.map_rel o.cramer] at this

end ProjectiveVarieties2.E
