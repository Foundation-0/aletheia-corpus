import UniversalDet.ComparisonHull
import UniversalDet.ComparisonStages

/-!
# A stationary trace and a countably closed master condition

Take a countable elementary substructure with a prescribed stationary
trace and prescribed finite-input closure operations. A descending
sequence in the substructure meets a given countable family of locally
dense requirements. Only its common lower bound may have to lie outside
the substructure.
-/

namespace UniversalDet.Comparison.Preserve

open Set

universe u v

variable {X : Type u} {s r : Set X}

/-- A club on a larger support meets a stationary lift. -/
theorem meet_trace {p q : Set X → Prop} (sub : r ⊆ s)
    (stat : StationaryUsing Set.univ r p) (club : OnClub s q) :
    ∃ a : Set X, a ⊆ s ∧ a.Countable ∧ q a ∧ p (a ∩ r) := by
  by_contra hn
  have h : OnClub s (fun a => ¬ p (a ∩ r)) :=
    club.mono fun a ha hc hq hp => hn ⟨a, ha, hc, hq, hp⟩
  obtain ⟨o, ho⟩ := OnClub.project (p := fun a => ¬ p a) sub h
  obtain ⟨a, ha, hc, hcl, hp⟩ := stat o (Set.mem_univ _)
  exact ho a ha hc hcl hp

theorem contains_club {a : Set X} (ha : a ⊆ s) (hc : a.Countable) :
    OnClub s (fun b => a ⊆ b) := by
  refine ⟨⟨fun _ => a, fun _ _ => hc⟩, ?_⟩
  intro b _ _ h x hx
  exact h ∅ Set.finite_empty (Set.empty_subset _) ⟨hx, ha hx⟩

theorem closed_club (s : Set X) (o : Ops X) : OnClub s (o.Closed s) :=
  ⟨o, fun _ _ _ h => h⟩

/-- Everything here is constructed in one universe. The predicate may
also name the desired forcing data by tags. -/
theorem stationary_hull (W : Z) (S : Z → Prop) {a s : Set Z}
    (ha : a ⊆ (W : Set Z)) (hc : a.Countable) (hs : s ⊆ (W : Set Z))
    {p : Set Z → Prop} (stat : StationaryUsing Set.univ s p) (o : Ops Z) :
    ∃ H : Z, H ⊆ W ∧ a ⊆ (H : Set Z) ∧ (H : Set Z).Countable ∧
      Elementary S H W id ∧ o.Closed (W : Set Z) (H : Set Z) ∧ p ((H : Set Z) ∩ s) := by
  let sk := Hull.system W (fun _ => S)
  have h := (contains_club ha hc).inter
    ((closed_club (W : Set Z) sk).inter (closed_club (W : Set Z) o))
  obtain ⟨b, hb, hbc, ⟨hab, hsk, ho⟩, hp⟩ := meet_trace hs stat h
  let H := ZFSet.sep (· ∈ b) W
  have e : (H : Set Z) = b := by
    ext x
    exact ZFSet.mem_sep.trans ⟨And.right, fun hx => ⟨hb hx, hx⟩⟩
  have sub : H ⊆ W := fun _ hx => (ZFSet.mem_sep.mp hx).1
  have hcl : sk.Closed (W : Set Z) (H : Set Z) := by rw [e]; exact hsk
  refine ⟨H, sub, ?_, ?_, Hull.tv_elementary sub (Hull.closed_witness hcl 0), ?_, ?_⟩
  · rwa [e]
  · rwa [e]
  · rwa [e]
  · rwa [e]

variable {P : Type u} {I : Type v} [Preorder P]

/-- Smaller conditions are stronger. -/
def CountablyClosed (P : Type u) [Preorder P] : Prop :=
  ∀ f : ℕ → P, Antitone f → ∃ q : P, ∀ n : ℕ, q ≤ f n

/-- The local points need only be closed under finding one extension per
requirement. The common lower bound is taken in the full order. -/
theorem master (closed : CountablyClosed P) (D : I → Set P)
    {R : Set I} (hc : R.Countable) {K : Set P} {p : P} (hp : p ∈ K)
    (localDense : ∀ i ∈ R, ∀ q ∈ K, q ≤ p → ∃ r ∈ K, r ≤ q ∧ r ∈ D i) :
    ∃ q ≤ p, ∀ i ∈ R, ∃ r ∈ K, q ≤ r ∧ r ∈ D i := by
  classical
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨p, le_rfl, fun _ hi => False.elim hi⟩
  obtain ⟨e, he⟩ := hc.exists_eq_range hR
  let L := {q : P // q ∈ K ∧ q ≤ p}
  have step (n : ℕ) (q : L) : ∃ r : L, r.val ≤ q.val ∧ r.val ∈ D (e n) := by
    have hi : e n ∈ R := he.symm ▸ Set.mem_range_self n
    obtain ⟨r, hr, hrq, hrD⟩ := localDense (e n) hi q.val q.property.1 q.property.2
    exact ⟨⟨r, hr, hrq.trans q.property.2⟩, hrq, hrD⟩
  choose next hle hmem using step
  let f : ℕ → L := Nat.rec ⟨p, hp, le_rfl⟩ next
  have anti : Antitone (fun n => (f n).val) :=
    antitone_nat_of_succ_le (fun n => hle n (f n))
  obtain ⟨q, hq⟩ := closed _ anti
  refine ⟨q, hq 0, ?_⟩
  intro i hi
  obtain ⟨n, rfl⟩ := Set.mem_range.mp (he ▸ hi)
  exact ⟨_, (f (n+1)).property.1, hq (n+1), hmem n (f n)⟩

end UniversalDet.Comparison.Preserve
