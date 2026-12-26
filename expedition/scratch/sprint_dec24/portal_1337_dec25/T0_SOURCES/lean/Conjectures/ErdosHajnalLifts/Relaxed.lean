import Conjectures.ErdosHajnalLifts.Stabilize
import Conjectures.ErdosHajnalLifts.Power

/-!
# The relaxed lift theorem along an infinite sequence
-/

namespace EHLifts

open Finset Classical

variable {V0 : Type} {ι : Type} [Fintype ι]
variable {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- Correcting one flexible pair at a time. -/
theorem flip_step (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1))) (Q : SimpleGraph ι) (t0 : ι → V0)
    (ht0 : Function.Injective t0) (Tm : Tup V0 ι) (hd : Desc (⟨0, t0⟩ : Tup V0 ι) Tm)
    (hind : ∀ i j, bit G Tm i j ↔ Q.Adj i j)
    (hmax : ∀ T : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) T → (∀ i j, bit G T i j ↔ Q.Adj i j) →
      cnt G T ≤ cnt G Tm)
    (T : Tup V0 ι) (hT : Desc Tm T) (i j : ι) (hij : i ≠ j)
    (hfl : ¬ FixedPair G (Tm.2 i) (Tm.2 j)) (hbit : bit G T i j ↔ Q.Adj i j) :
    ∃ T' : Tup V0 ι, Desc T T' ∧ ¬ (bit G T' i j ↔ bit G T i j) ∧
      ∀ p q, p ≠ q → ¬ ((p = i ∨ p = j) ∧ (q = i ∨ q = j)) → (bit G T' p q ↔ bit G T p q) := by
  have hnf : ¬ FixedPair G (T.2 i) (T.2 j) :=
    claimA hG Q t0 ht0 Tm hd hind hmax i j hij hfl ⟨T.1, pr (T.2 i) (T.2 j)⟩ (hT.pair i j) hbit
  have hTinj : Function.Injective T.2 := Desc.inj (Relation.ReflTransGen.trans hd hT) ht0
  unfold FixedPair at hnf
  obtain ⟨U, hU'⟩ := not_forall.mp hnf
  obtain ⟨hU, hUne⟩ := not_imp.mp hU'
  let f : Bool → ι := fun b => cond b j i
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f]
  have hcf : T.2 ∘ f = pr (T.2 i) (T.2 j) := by
    funext b; cases b <;> rfl
  have hU' : Desc (⟨T.1, T.2 ∘ f⟩ : Tup V0 Bool) U := by rw [hcf]; exact hU
  obtain ⟨t', hdesc, hcomp, hadj⟩ := Desc.extend G hG f hf T.2 hTinj hU'
  have hti : t' i = U.2 false := congrFun hcomp false
  have htj : t' j = U.2 true := congrFun hcomp true
  refine ⟨⟨U.1, t'⟩, hdesc, ?_, ?_⟩
  · show ¬ ((G U.1).Adj (t' i) (t' j) ↔ (G T.1).Adj (T.2 i) (T.2 j))
    rw [hti, htj]; exact hUne
  · intro p q hpq hb
    have hr : p ∉ Set.range f ∨ q ∉ Set.range f := by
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
    exact hadj p q hpq hr


theorem prop1 {p p' h : Prop} (a : ¬ (p' ↔ p)) (b : ¬ (p ↔ h)) : (p' ↔ h) := by tauto

theorem prop2 {x' y' y h h' : Prop} (s1 : x' ↔ y') (s3 : h ↔ h') (hflip : ¬ (y' ↔ y))
    (hab : ¬ (y ↔ h')) : (x' ↔ h) := by tauto

omit [Fintype ι] in
theorem bit_symm (T : Tup V0 ι) (p q : ι) : bit G T p q ↔ bit G T q p := by
  unfold bit; rw [(G _).adj_comm]

omit [Fintype ι] in
theorem bit_irrefl (T : Tup V0 ι) (p : ι) : ¬ bit G T p p :=
  (G _).loopless.irrefl _

/-- Case 1: every pair among the vertices `K a` is flexible, so we can realize any graph. -/
theorem process {W : Type} [Fintype W] (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1)))
    (Q : SimpleGraph ι) (t0 : ι → V0)
    (ht0 : Function.Injective t0) (Tm : Tup V0 ι) (hd : Desc (⟨0, t0⟩ : Tup V0 ι) Tm)
    (hind : ∀ i j, bit G Tm i j ↔ Q.Adj i j)
    (hmax : ∀ T : Tup V0 ι, Desc (⟨0, t0⟩ : Tup V0 ι) T → (∀ i j, bit G T i j ↔ Q.Adj i j) →
      cnt G T ≤ cnt G Tm)
    (H : SimpleGraph W) (K : W → ι) (hK : Function.Injective K)
    (hfl : ∀ a b, a ≠ b → ¬ FixedPair G (Tm.2 (K a)) (Tm.2 (K b))) :
    ∃ T : Tup V0 ι, Desc Tm T ∧ ∀ a b, (bit G T (K a) (K b) ↔ H.Adj a b) := by
  let wrong : Tup V0 ι → Finset (W × W) := fun T =>
    Finset.univ.filter (fun ab => ab.1 ≠ ab.2 ∧ ¬ (bit G T (K ab.1) (K ab.2) ↔ H.Adj ab.1 ab.2))
  have key : ∀ w : ℕ, ∀ T : Tup V0 ι, Desc Tm T → (wrong T).card ≤ w →
      (∀ a b, a ≠ b → ¬ (bit G T (K a) (K b) ↔ H.Adj a b) →
        (bit G T (K a) (K b) ↔ Q.Adj (K a) (K b))) →
      ∃ T' : Tup V0 ι, Desc Tm T' ∧ ∀ a b, (bit G T' (K a) (K b) ↔ H.Adj a b) := by
    intro w
    induction w with
    | zero =>
      intro T hT hw _
      refine ⟨T, hT, fun a b => ?_⟩
      by_cases hab : a = b
      · subst hab
        exact ⟨fun h => absurd h (bit_irrefl _ _), fun h => absurd h (H.loopless.irrefl _)⟩
      · by_contra hne
        have : (a, b) ∈ wrong T := by simp [wrong, hab, hne]
        have h0 : (wrong T).card = 0 := by omega
        rw [Finset.card_eq_zero] at h0
        rw [h0] at this
        simp at this
    | succ w ih =>
      intro T hT hw hinv
      by_cases hall : ∀ a b, (bit G T (K a) (K b) ↔ H.Adj a b)
      · exact ⟨T, hT, hall⟩
      obtain ⟨a, hab1⟩ := not_forall.mp hall
      obtain ⟨b, hab''⟩ := not_forall.mp hab1
      have hab : a ≠ b := by
        rintro rfl
        exact hab'' ⟨fun h => absurd h (bit_irrefl _ _), fun h => absurd h (H.loopless.irrefl _)⟩
      obtain ⟨T', hTT', hflip, hpres⟩ := flip_step hG Q t0 ht0 Tm hd hind hmax T hT (K a) (K b)
        (fun h => hab (hK h)) (hfl a b hab) (hinv a b hab hab'')
      have hT' : Desc Tm T' := Relation.ReflTransGen.trans hT hTT'
      have hgood : ∀ c d, c ≠ d → ¬ (bit G T' (K c) (K d) ↔ H.Adj c d) →
          ¬ ((K c = K a ∨ K c = K b) ∧ (K d = K a ∨ K d = K b)) := by
        intro c d hcd hcd2 hboth
        rcases hboth with ⟨h1 | h1, h2 | h2⟩
        · exact hcd (hK h1 ▸ hK h2 ▸ rfl)
        · obtain rfl := hK h1
          obtain rfl := hK h2
          exact hcd2 (prop1 hflip hab'')
        · obtain rfl := hK h1
          obtain rfl := hK h2
          exact hcd2 (prop2 (bit_symm T' _ _) (H.adj_comm _ _) hflip hab'')
        · exact hcd (hK h1 ▸ hK h2 ▸ rfl)
      have hsub : wrong T' ⊆ (wrong T).erase (a, b) := by
        intro ⟨c, d⟩ hcd
        simp only [wrong, Finset.mem_filter, Finset.mem_univ, true_and] at hcd
        simp only [wrong, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne := hgood c d hcd.1 hcd.2
        have heq := hpres (K c) (K d) (fun h => hcd.1 (hK h)) hne
        refine ⟨?_, hcd.1, fun h => hcd.2 (heq.trans h)⟩
        intro h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        subst h1; subst h2
        exact hne ⟨Or.inl rfl, Or.inr rfl⟩
      have hcard : (wrong T').card ≤ w := by
        have h1 := Finset.card_le_card hsub
        have hmem : (a, b) ∈ wrong T := by simp [wrong, hab, hab'']
        rw [Finset.card_erase_of_mem hmem] at h1
        omega
      refine ih T' hT' hcard ?_
      intro c d hcd hcd2
      have hne := hgood c d hcd hcd2
      have heq := hpres (K c) (K d) (fun h => hcd (hK h)) hne
      rw [heq]
      exact hinv c d hcd (fun h => hcd2 (heq.trans h))
  refine key (wrong Tm).card Tm Relation.ReflTransGen.refl le_rfl ?_
  intro a b _ _
  exact hind _ _

end EHLifts
