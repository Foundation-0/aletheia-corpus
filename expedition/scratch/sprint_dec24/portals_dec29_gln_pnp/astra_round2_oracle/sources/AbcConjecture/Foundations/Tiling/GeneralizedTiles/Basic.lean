module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.TermMaps
public import AbcConjecture.Foundations.Tiling.OneSidedTile

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev Views (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def viewParty : Option (κ × E) → TileParty E
  | none => .inl true
  | some q => .inr q.2

def seen (R : Views κ E Ω) (i : κ) : TileParty E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def idx (r : ρ) (i : κ) : TileParty E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def adjoinRegisterViews (R : Views κ E Ω) (S : Finset (TileParty E)) (M : Type) : Views κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (viewParty q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem adjoinRegisterViews_iff {R : Views κ E Ω} {S : Finset (TileParty E)} {q} {a b : Ω × M} :
    adjoinRegisterViews R S M q a b ↔ R q a.1 b.1 ∧ (viewParty q ∈ S → a.2 = b.2) := Iff.rfl

theorem seen_adjoinRegisterViews {R : Views κ E Ω} {S : Finset (TileParty E)} (ho : .inl false ∈ S) (i : κ) (p : TileParty E)
    (a b : Ω × M) : seen (adjoinRegisterViews R S M) i p a b ↔ seen R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure Ctx (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : IntegralFunctional (TileParty E)
  v : Matrix ρ κ ℤ
  P : Net (TileParty E)
  wP : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace Ctx
variable (C : Ctx ρ κ E)

def letters (R : Views κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → TileParty E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (idx r i p, {ω' | seen R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem letters_eq_iff (R : Views κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : TileParty E) :
    C.letters R (.inl (r, i, ω)) p = C.letters R (.inl (r', i', ω')) p ↔
      idx r i p = idx r' i' p ∧ seen R i p ω ω' := by
  have hcls (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [letters, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : seen R i' p = seen R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, hcls]

theorem letters_inj (R : Views κ E Ω) : Function.Injective (C.letters R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.letters_eq_iff R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.letters_eq_iff R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def net (R : Views κ E Ω) : Net (TileParty E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.letters R
  inj := C.letters_inj R

def wt (R : Views κ E Ω) (β : κ → ℝ) : (C.net R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.wP

def Ψ (R : Views κ E Ω) (β : κ → ℝ) : ℝ := (C.net R).val C.φ (.inl false) (C.wt R β)

theorem net_ne [Nonempty Ω] (R : Views κ E Ω) : ∃ u, (C.net R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem Ψ_le_add [Nonempty Ω] (R : Views κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.Ψ R β ≤ C.Ψ R β' + c := by
  refine Net.val_le_add _ _ (C.net_ne R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem Ψ_le [Nonempty Ω'] {R' : Views κ E Ω'} {R : Views κ E Ω} (e : Ω' → Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.Ψ R' β ≤ C.Ψ R β := by
  refine Net.val_le (N := C.net R) (N' := C.net R') _ _ (Sum.map (fun u => (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.net_ne R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.letters_eq_iff R ..).1 hp
      refine (C.letters_eq_iff R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.letters_eq_iff R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem Ψ_congr [Nonempty Ω'] {R' : Views κ E Ω'} {R : Views κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.Ψ R' β = C.Ψ R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.Ψ_le e e.injective (fun q a b => (h q a b).1) β)
    (C.Ψ_le e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem Ψ_cat [Nonempty Ω] [Fintype M] [Nonempty M] (R : Views κ E Ω) {S : Finset (TileParty E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.Ψ (adjoinRegisterViews R S M) β = C.Ψ R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := Net.val_cat (N := C.net R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl) (C.net_ne R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine Net.val_eq (N := (C.net R).cat Sum.isLeft ho m₀) (N' := C.net (adjoinRegisterViews R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.net_ne _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.letters_eq_iff R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.letters_eq_iff (adjoinRegisterViews R S M) ..).symm))
        rw [seen_adjoinRegisterViews ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [Net.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (Net.val_le_add _ _ (C.net_ne R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [net, wt, letters, idx]

theorem psi_registers_eq_psi_add_sum_log [Nonempty Ω] (R : Views κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (TileParty E)) (ho : ∀ k, .inl false ∈ S k) {R' : Views κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, viewParty p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.Ψ R' β = C.Ψ R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.Ψ_congr (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.Ψ_congr (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (adjoinRegisterViews R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, adjoinRegisterViews_iff, Fin.forall_fin_succ, and_assoc]),
      C.Ψ_cat R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end Ctx
end AbcFoundations.Tiling.TileContexts
