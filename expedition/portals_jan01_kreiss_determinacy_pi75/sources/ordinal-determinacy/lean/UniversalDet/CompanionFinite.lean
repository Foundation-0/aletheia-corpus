import UniversalDet.CompanionGames
import UniversalDet.SuccessorSeed

/-!
# Closure under finite responses

A finite history of letters in the seed is the image of a finite
history of old letters. This proves that the countable subalphabets
closed under one fixed strategy contain a club in the ambient model.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Successor
variable {W X A σ I Y p f g : Z}

theorem widen (sub : A ⊆ X) (h : IsFunc I A f) : IsFunc I X f := by
  refine ⟨?_,h.2⟩
  intro z hz
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_prod.mp (h.1 hz)
  exact pair_mem_prod.mpr ⟨hi,sub hu⟩

theorem from_subset (a : IsFunc I X f) (b : IsFunc I X g) (sub : f ⊆ g) : f = g :=
  Match.agree a b (isFunc_iff.mp b).2.1 sub (fun _ k => k)

theorem seed_pos (m : ModelsZF W) (hx : X ∈ W) (j : Image W) {n : ℕ}
    (fn : IsFunc (natZ n) (imageSupport j.map X) p) :
    ∃ l : List (Letter X), j.map (posZ l) = p := by
  have old (i : Fin n) : ∃ x : Letter X, pair (natZ i.val) (j.map x.val) ∈ p := by
    obtain ⟨z,hz,_⟩ := fn.2 _ (natZ_lt.mpr i.isLt)
    obtain ⟨x,rfl⟩ := mem_range.mp (pair_mem_prod.mp (fn.1 hz)).2
    exact ⟨x,hz⟩
  choose f hf using old
  let l := List.ofFn f
  have len : l.length = n := List.length_ofFn
  have h := posZ_internal m hx l
  have test : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have hv : InModel W ![natZ n,X,posZ l] :=
    by intro i; fin_cases i; exact natZ_mem m _; exact hx; exact h
  have eq := posZ_isFunc l
  rw [len] at eq
  have target : IsFunc (j.map (natZ n)) (j.map X) (j.map (posZ l)) :=
    (test.transfer j.elem m.trans j.trans _ hv).mp eq
  rw [j.nat] at target
  have sub : imageSupport j.map X ⊆ j.map X := by
    intro z hz
    obtain ⟨x,rfl⟩ := mem_range.mp hz
    exact (j.elem.mem (m.trans _ hx x.property) hx).mp x.property
  refine ⟨l,(from_subset (widen sub fn) target ?_).symm⟩
  intro z hz
  obtain ⟨i,hi,u,_,rfl⟩ := mem_prod.mp (fn.1 hz)
  obtain ⟨k,lt,rfl⟩ := natZ_cases hi
  rw [(fn.2 _ hi).unique hz (hf ⟨k,lt⟩)]
  have entry : pair (natZ k) (f ⟨k,lt⟩).val ∈ posZ l := by
    apply (posZ_iff _ _ _).mpr
    refine ⟨by rw [len]; exact lt,?_⟩
    simp [l]
  have r := j.elem.entry m.trans j.trans h entry
  rwa [j.nat] at r

def Closes (M w X σ a : Z) :=
  ∀ i ∈ w, ∀ p ∈ M, IsFunc i a p → ∀ y ∈ X, pair p y ∈ σ → y ∈ a

def preserved (W X σ : Z) :=
  (CountableIn W X).sep (Closes W omegaZ X σ)

theorem preserved_in (m : ModelsZF W) (hx : X ∈ W) (hs : σ ∈ W) :
    preserved W X σ ∈ W := by
  have code : Expressible (fun M (v : Option (Fin 3) → Z) =>
      Closes M (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold Closes; firstOrder
  exact code.sep m (countable_in m hx) ![omegaZ,X,σ]
    (by intro i; fin_cases i; exact m.omega_mem; exact hx; exact hs)

theorem strategy_unique (s : Strategy (Letter X)) : UniqueValues (strategyZ s) := by
  intro l x y k t
  obtain ⟨u,e⟩ := mem_range.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact (strategyZ_at s u _).mp t

theorem closes_seed (m : ModelsZF W) (hx : X ∈ W) (s : Strategy (Letter X))
    (hs : strategyZ s ∈ W) (j : Image W) :
    Closes j.target omegaZ (j.map X) (j.map (strategyZ s)) (imageSupport j.map X) := by
  intro i hi p _ fn y _ h
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨l,rfl⟩ := seed_pos m hx j fn
  have l' := j.elem.entry m.trans j.trans hs ((strategyZ_at s l _).mpr rfl)
  exact mem_range.mpr ⟨s l,j.elem.unique m.trans j.trans hs (strategy_unique s) l' h⟩

theorem strategy_club (m : ModelsZF W) (towers : Towers W) (hx : X ∈ W)
    (s : Strategy (Letter X)) (hs : strategyZ s ∈ W) :
    OnClub W X (preserved W X (strategyZ s)) := by
  obtain ⟨δ,lt,⟨t⟩⟩ := towers _ (m.rankOrdinal hx)
  have hc := preserved_in m hx hs
  apply t.criterion X hx lt _ hc sep_subset
  intro k
  let j := t.images k
  have code : Expressible (fun M (v : Fin 5 → Z) =>
      ∀ a ∈ v 0, Closes M (v 1) (v 2) (v 3) a → a ∈ v 4) := by unfold Closes; firstOrder
  have hv : InModel W ![CountableIn W X,omegaZ,X,strategyZ s,preserved W X (strategyZ s)] := by
    intro i; fin_cases i
    · exact countable_in m hx
    · exact m.omega_mem
    · exact hx
    · exact hs
    · exact hc
  have old : ∀ a ∈ CountableIn W X, Closes W omegaZ X (strategyZ s) a →
      a ∈ preserved W X (strategyZ s) := fun _ h e => mem_sep.mpr ⟨h,e⟩
  have seed := closes_seed m hx s hs j
  rw [← j.omega] at seed
  exact (code.transfer j.elem m.trans j.trans _ hv).mp old _ (t.domain X hx lt k) seed

end
end UniversalDet.Companion
