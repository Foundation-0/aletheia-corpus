import UniversalDet.SuccessorQuotient

/-!
# Absolute countable-subset spaces for countable transitive models

Only plays that occur in the specified worlds are quantified over.
An external countable list of old points need not be in either world.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {D M N X C A S : Z}

theorem same_countable (m : ModelsZF D) (sub : D ⊆ M) (old : OldPlays D M)
    (hx : X ∈ D) : CountableIn M X = CountableIn D X := by
  ext a
  constructor
  · intro k
    have h := (mem_sep.mp k).2
    have inc := (countable_parts k).2
    have pow := mem_powerset.mpr inc
    rcases h with lack|⟨f,hf,fn,surj⟩
    · have eq : a = ∅ := by
        ext x
        exact iff_of_false (fun t => lack ⟨x,t,rfl⟩) (notMem_empty _)
      exact mem_sep.mpr ⟨mem_inter.mpr ⟨pow,eq ▸ m.empty⟩,.inl lack⟩
    have big : IsFunc omegaZ X f := by
      refine ⟨?_,fn.2⟩
      intro z hz
      obtain ⟨i,hi,x,hh,rfl⟩ := mem_prod.mp (fn.1 hz)
      exact pair_mem_prod.mpr ⟨hi,inc hh⟩
    obtain ⟨p,rfl⟩ := isFunc_iff_play.mp big
    have mem := old X hx p hf
    have eq : a = X.sep (fun z => ∃ i ∈ omegaZ, pair i z ∈ playZ p) := by
      ext z
      rw [mem_sep]
      exact ⟨fun t => ⟨inc t,surj _ t⟩,
        fun ⟨_,_,_,entry⟩ => (pair_mem_prod.mp (fn.1 entry)).2⟩
    have hm : a ∈ D := by
      rw [eq]
      have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
          ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
      exact code.sep m hx ![omegaZ,playZ p] (by intro i; fin_cases i; exact m.omega_mem; exact mem)
    exact mem_sep.mpr ⟨mem_inter.mpr ⟨pow,hm⟩,.inr ⟨_,mem,fn,surj⟩⟩
  intro k
  obtain ⟨ha,h⟩ := mem_sep.mp k
  obtain ⟨pow,mem⟩ := mem_inter.mp ha
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨pow,sub mem⟩,?_⟩
  rcases h with lack|⟨f,hf,t⟩
  · exact .inl lack
  exact .inr ⟨f,sub hf,t⟩

theorem same_club (m : ModelsZF D) (left : D ⊆ M) (right : D ⊆ N)
    (one : OldPlays D M) (two : OldPlays D N)
    (hx : X ∈ D) (h : ClosedUnbounded M X C) (hc : C ∈ N) :
    ClosedUnbounded N X C := by
  have eq := same_countable m left one hx
  have eq' := same_countable m right two hx
  have dom : C ⊆ CountableIn D X := eq ▸ h.domain
  refine ⟨hc,eq' ▸ dom,?_,?_⟩
  · rw [eq',← eq]
    exact h.cofinal
  intro f hf k step
  exact h.closed f (left (two _ (countable_in m hx) (fun n => ⟨f n,dom (k n)⟩) hf)) k step

theorem closure_up (old : OldPlays D M) (ha : A ∈ D) (h : LiteralClosed D A S) :
    LiteralClosed M A S :=
  fun f hf => h f (old A ha f hf)

theorem old_trans (sub : D ⊆ M) (one : OldPlays D M) (two : OldPlays M N) :
    OldPlays D N :=
  fun x hx f hf => one x hx f (two x (sub hx) f hf)

end
end UniversalDet.Successor
