import Conjectures.ErdosHajnalLifts.Fixed
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Stabilization for relaxed lifts: a maximizing tuple
-/

namespace EHLifts

open Finset Classical

variable {V0 : Type} {ι : Type}

/-- Adjacency between two tracked vertices. -/
def bit (G : ∀ n, SimpleGraph (Vt V0 n)) (T : Tup V0 ι) (p q : ι) : Prop :=
  (G T.1).Adj (T.2 p) (T.2 q)

/-- Number of fixed pairs of a tuple. -/
noncomputable def cnt [Fintype ι] (G : ∀ n, SimpleGraph (Vt V0 n)) (T : Tup V0 ι) : ℕ :=
  (Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2 ∧ FixedPair G (T.2 p.1) (T.2 p.2))).card

variable [Fintype ι]

theorem exists_max_tuple (G : ∀ n, SimpleGraph (Vt V0 n)) (Q : SimpleGraph ι) (t0 : ι → V0)
    (h0 : ∀ i j, (G 0).Adj (t0 i) (t0 j) ↔ Q.Adj i j) :
    ∃ Tm : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) Tm ∧ (∀ i j, bit G Tm i j ↔ Q.Adj i j) ∧
      ∀ T : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) T → (∀ i j, bit G T i j ↔ Q.Adj i j) →
        cnt G T ≤ cnt G Tm := by
  let A : Set ℕ := {k | ∃ T : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) T ∧
    (∀ i j, bit G T i j ↔ Q.Adj i j) ∧ cnt G T = k}
  have hne : A.Nonempty := ⟨_, ⟨0, t0⟩, Relation.ReflTransGen.refl, h0, rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨Fintype.card (ι × ι), ?_⟩
    rintro k ⟨T, _, _, rfl⟩
    exact Finset.card_le_univ _
  obtain ⟨Tm, hd, hind, hc⟩ := Nat.sSup_mem hne hbdd
  refine ⟨Tm, hd, hind, fun T hT hind' => ?_⟩
  rw [hc]
  exact le_csSup hbdd ⟨T, hT, hind', rfl⟩

variable {G : ∀ n, SimpleGraph (Vt V0 n)}

theorem claimA (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1))) (Q : SimpleGraph ι) (t0 : ι → V0)
    (ht0 : Function.Injective t0) (Tm : Tup V0 ι) (hd : Desc (⟨0, t0⟩ : Tup V0 ι) Tm)
    (hind : ∀ i j, bit G Tm i j ↔ Q.Adj i j)
    (hmax : ∀ T : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) T → (∀ i j, bit G T i j ↔ Q.Adj i j) →
      cnt G T ≤ cnt G Tm)
    (i j : ι) (hij : i ≠ j) (hfl : ¬ FixedPair G (Tm.2 i) (Tm.2 j))
    (U : Tup V0 Bool) (hU : Desc (⟨Tm.1, pr (Tm.2 i) (Tm.2 j)⟩ : Tup V0 Bool) U)
    (hbit : (G U.1).Adj (U.2 false) (U.2 true) ↔ Q.Adj i j) :
    ¬ FixedPair G (U.2 false) (U.2 true) := by
  intro hfix
  let f : Bool → ι := fun b => cond b j i
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f]
  have hTm : Function.Injective Tm.2 := hd.inj ht0
  have hcf : Tm.2 ∘ f = pr (Tm.2 i) (Tm.2 j) := by
    funext b; cases b <;> rfl
  have hU' : Desc (⟨Tm.1, Tm.2 ∘ f⟩ : Tup V0 Bool) U := by rw [hcf]; exact hU
  obtain ⟨t', hdesc, hcomp, hadj⟩ := Desc.extend G hG f hf Tm.2 hTm hU'
  have hti : t' i = U.2 false := congrFun hcomp false
  have htj : t' j = U.2 true := congrFun hcomp true
  let T'' : Tup V0 ι := ⟨U.1, t'⟩
  have hT''d : Desc (⟨0, t0⟩ : Tup V0 ι) T'' := Relation.ReflTransGen.trans hd hdesc
  have hT''ind : ∀ p q, bit G T'' p q ↔ Q.Adj p q := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      exact ⟨fun h => absurd h ((G _).loopless.irrefl _), fun h => absurd h (Q.loopless.irrefl _)⟩
    by_cases hb : (p = i ∨ p = j) ∧ (q = i ∨ q = j)
    · rcases hb with ⟨hp | hp, hq | hq⟩
      · exact absurd (hp.trans hq.symm) hpq
      · subst hp; subst hq
        show (G U.1).Adj (t' p) (t' q) ↔ _
        rw [hti, htj]; exact hbit
      · subst hp; subst hq
        show (G U.1).Adj (t' p) (t' q) ↔ _
        rw [hti, htj, (G _).adj_comm, Q.adj_comm]; exact hbit
      · exact absurd (hp.trans hq.symm) hpq
    · have hr : p ∉ Set.range f ∨ q ∉ Set.range f := by
        by_contra hcon
        push Not at hcon
        apply hb
        obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hcon
        refine ⟨?_, ?_⟩
        · cases a
          · exact Or.inl ha.symm
          · exact Or.inr ha.symm
        · cases b
          · exact Or.inl hb'.symm
          · exact Or.inr hb'.symm
      exact (hadj p q hpq hr).trans (hind p q)
  have hle := hmax T'' hT''d hT''ind
  have hlt : cnt G Tm < cnt G T'' := by
    unfold cnt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hij, ?_⟩
        show FixedPair G (t' i) (t' j)
        rw [hti, htj]; exact hfix
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _; exact hfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, FixedPair.mono G hdesc hp.2⟩
  omega

end EHLifts
