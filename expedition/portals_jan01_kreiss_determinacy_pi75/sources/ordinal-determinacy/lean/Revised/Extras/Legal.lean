import Revised.Extras.Play

/-! Fixed legal alphabets. The first illegal move loses under the
tagged payoff convention. A winning referee cannot offer even one
illegal answer at any reachable legal history. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

variable {w : Program D X} {s : Strategy (Letter X)}
  {x : Play (Letter X)} {r : Play (Letter w.state)} {n : ℕ}

/-- C is the player's legal part of X and B is the opponent's. -/
def Legal (b : Seat) (C B : Z) (i : ℕ) (z : Z) : Prop :=
  (turn i = b → z ∈ C) ∧ (turn i ≠ b → z ∈ B)

/-- This only specifies the result on plays with a first illegal move. -/
def FirstIllegal (D X A : Z) (b : Seat) (C B : Z) : Prop :=
  ∀ x : Play (Letter X), playZ x ∈ D → ∀ n,
    (∀ i < n, Legal b C B i (x i).val) → ¬ Legal b C B n (x n).val →
      (Weak.Outcome b (playZ x) A ↔ turn n ≠ b)

theorem allowed_legal (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (pay : FirstIllegal D X A b C B) (win : w.Wins b A)
    (h : Through w b x r n) (l : ∀ i < n, Legal b C B i (x i).val)
    (own : turn n = b) (allowed : pair (r (n+1)).val (x n).val ∈ w.ask (prefixAt x n) (r n)) :
    (x n).val ∈ C := by
  have next : Through w b x r (n+1) := by
    refine ⟨h.1,?_⟩
    intro i k
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|t
    · exact ⟨fun _ => allowed,fun u => (u own).elim⟩
    exact h.2 i t
  obtain ⟨y,hy,v,e⟩ := attainable m dc hx win next
  have pre (i) (k : i < n) : Legal b C B i (y i).val := by
    rw [e i (Nat.lt_succ_of_lt k)]
    exact l i k
  by_contra miss
  exact (pay y hy n pre (fun a => miss (by
    rw [← e n (Nat.lt_succ_self n)]; exact a.1 own))).mp v own

theorem legal_on_path (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (pay : FirstIllegal D X A b C B) (ne : B.Nonempty) (sub : B ⊆ X)
    (hs : strategyZ s ∈ D)
    (win : ∀ x, playZ x ∈ D → Follows b s x → (∀ n, turn n ≠ b → (x n).val ∈ B) →
      Companion.Outcome b A (playZ x))
    (h : OnPath b s B x n) (own : turn n = b) : (s (prefixAt x n)).val ∈ C := by
  obtain ⟨y,hy,f,l,e⟩ := extend_path m dc hx ne sub hs h
  have k : Weak.Outcome b (playZ y) A := by
    have z := win y hy f l
    cases b <;> exact z
  have all (j : ℕ) : Legal b C B j (y j).val := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_contra z
      have off := (pay y hy j ih z).mp k
      exact z ⟨fun t => (off t).elim,l j⟩
  rw [← prefix_eq e,← f n own]
  exact (all n).1 own

theorem totalize (m : ModelsZF D) (hx : X ∈ D) (hc : C ∈ D)
    (sub : C ⊆ X) (ne : C.Nonempty) (hs : strategyZ s ∈ D) :
    ∃ t : Strategy (Letter X), strategyZ t ∈ D ∧ (∀ l, (t l).val ∈ C) ∧
      ∀ l, (s l).val ∈ C → t l = s l := by
  classical
  obtain ⟨c,h⟩ := ne
  let t : Strategy (Letter X) := fun l => if (s l).val ∈ C then s l else ⟨c,sub h⟩
  let Q : Binary (Fin 4) := fun _ v p z =>
    ∃ y ∈ v 0, pair p y ∈ v 1 ∧ ((y ∈ v 2 ∧ z = y) ∨ (y ∉ v 2 ∧ z = v 3))
  let v := ![X,strategyZ s,C,c]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact hx
    exact hs
    exact hc
    exact m.trans _ hc h
  have q : Definable Q := by intro _ _ _ _; unfold Q; firstOrder
  have e : strategyZ t = filterPairs (prod (Positions D X) X) (Q D v) := by
    ext z
    constructor
    · intro k
      obtain ⟨l,rfl⟩ := mem_range.mp k
      refine pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m hx l,(t l).property⟩,
        _,(s l).property,(strategyZ_at s _ _).mpr rfl,?_⟩
      unfold t
      split
      · exact .inl ⟨by assumption,rfl⟩
      exact .inr ⟨by assumption,rfl⟩
    intro k
    obtain ⟨p,a,y,_,rfl⟩ := mem_prod.mp (mem_sep.mp k).1
    obtain ⟨l,rfl⟩ := as_list a
    obtain ⟨u,_,z,r⟩ := (pair_filterPairs.mp k).2
    have g := (strategyZ_at s l _).mp z
    apply (strategyZ_at t l _).mpr
    unfold t
    rcases r with ⟨k,u⟩|⟨k,u⟩
    · rw [ite_eq_left (show (s l).val ∈ C from g.symm ▸ k)]
      exact g.trans u.symm
    rw [ite_eq_right (show (s l).val ∉ C from g.symm ▸ k)]
    exact u.symm
  refine ⟨t,e.symm ▸ internal_pairs m (m.product (positions_in m hx) hx) (@q) hv,?_,?_⟩
  · intro l
    unfold t
    split
    · assumption
    exact h
  exact fun _ k => ite_eq_left k

end
end UniversalDet.Revised.Extras
