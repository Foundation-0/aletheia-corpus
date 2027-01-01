import Revised.Extras.Reach

/-! A finite history compatible with an ordinary strategy extends to
an internal play against a fixed type of opponent. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

variable {s : Strategy (Letter X)} {x : Play (Letter X)} {n : ℕ}

def OnPath (b : Seat) (s : Strategy (Letter X)) (B : Z) (x : Play (Letter X))
    (n : ℕ) : Prop :=
  ∀ i < n, (turn i = b → x i = s (prefixAt x i)) ∧ (turn i ≠ b → (x i).val ∈ B)

open TA.Tape

def reply : Rule 6 := fun _ v i _ l _ z =>
  ∃ a ∈ v 0, z = pair (v 1) a ∧
    (i ∈ v 2 → pair l a ∈ v 3) ∧
    (i ∉ v 2 → (i ∈ v 4 → pair i a ∈ v 5) ∧ (i ∉ v 4 → a = v 1))

theorem extend_path (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (ne : B.Nonempty) (sub : B ⊆ X) (hs : strategyZ s ∈ D)
    (a : OnPath b s B x n) :
    ∃ y : Play (Letter X), playZ y ∈ D ∧ Follows b s y ∧
      (∀ i, turn i ≠ b → (y i).val ∈ B) ∧ ∀ i < n, y i = x i := by
  obtain ⟨c,hc⟩ := ne
  have p := sub hc
  let v := ![X,c,Device.rounds b D,strategyZ s,natZ n,posZ (prefixAt x n)]
  have hv : InModel D v := by
    intro i; fin_cases i
    exact hx
    exact m.trans _ hx p
    exact Device.rounds_mem m b
    exact hs
    exact natZ_mem m n
    exact posZ_internal m hx _
  have code : Coded reply := by intro β g i p l r z; unfold reply; firstOrder
  obtain ⟨u,hu,k⟩ := run m dc hx hx p ⟨_,p⟩ (@code) hv
  let y := visible u
  have q (i) :
      (turn i = b → y i = s (prefixAt y i)) ∧
      (turn i ≠ b → (i < n → y i = x i) ∧ (¬ i < n → (y i).val = c)) := by
    have ex : ∃ z ∈ prod X X, step reply D v c u i z := by
      by_cases own : turn i = b
      · let l := prefixAt y i
        exact ⟨_,pair_mem_prod.mpr ⟨p,(s l).property⟩,_,(s l).property,rfl,
          fun _ => (strategyZ_at _ _ _).mpr rfl,fun h => (h ((Device.round_iff m i).mpr own)).elim⟩
      have off : natZ i ∉ Device.rounds b D := fun h => own ((Device.round_iff m i).mp h)
      by_cases e : i < n
      · exact ⟨_,pair_mem_prod.mpr ⟨p,(x i).property⟩,_,(x i).property,rfl,
          fun h => (off h).elim,fun _ => ⟨fun _ => history_at x e,
            fun h => (h (natZ_lt.mpr e)).elim⟩⟩
      exact ⟨_,pair_mem_prod.mpr ⟨p,p⟩,_,p,rfl,fun h => (off h).elim,
        fun _ => ⟨fun h => (e (natZ_lt.mp h)).elim,fun _ => rfl⟩⟩
    obtain ⟨z,_,e,f,l⟩ := k i ex
    have eq : (y i).val = z := (pair_inj.mp ((entry u c i).symm.trans e)).2
    constructor
    · intro t
      exact Subtype.ext (eq.trans ((strategyZ_at s _ _).mp (f ((Device.round_iff m i).mpr t))).symm)
    intro t
    obtain ⟨f,g⟩ := l (fun a => t ((Device.round_iff m i).mp a))
    refine ⟨?_,fun h => eq.trans (g (fun z => h (natZ_lt.mp z)))⟩
    intro h
    have bnd := posZ_isFunc (prefixAt x n)
    rw [Search.prefix_length] at bnd
    exact Subtype.ext (eq.trans ((bnd.2 _ (natZ_lt.mpr h)).unique
      (f (natZ_lt.mpr h)) (history_at x h)))
  refine ⟨y,visible_mem m hx hx u hu,fun i => (q i).1,?_,?_⟩
  · intro i t
    by_cases h : i < n
    · rw [((q i).2 t).1 h]
      exact (a _ h).2 t
    rw [((q i).2 t).2 h]
    exact hc
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro h
    by_cases t : turn i = b
    · rw [(q i).1 t,(a i h).1 t]
      exact congrArg s (prefix_eq (fun j k => ih _ k (lt_trans k h)))
    exact ((q i).2 t).1 h

end
end UniversalDet.Revised.Extras
