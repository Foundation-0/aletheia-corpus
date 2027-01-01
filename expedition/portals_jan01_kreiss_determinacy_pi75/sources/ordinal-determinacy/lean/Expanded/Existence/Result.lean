import UniversalDet.MeasureTrace
import Comparison.Normal

/-!
An internal normal measure from one extendible in a transitive ZF model.
The source rank is chosen to include every relevant sequence and family.
The rank cuts need only be transitive. We use elementarity for explicit
formulas there, and separation in the ambient model for the measure.
-/
namespace UniversalDet.Expanded.Existence
noncomputable section
open ZFSet Measure TA
variable {W : Z} {κ : Ord}

theorem normal (m : ModelsZF W) (k : ExtendibleIn W κ) :
    ∃ U, OrdNormal W κ.toZFSet U := by
  let I := κ.toZFSet
  let C := powers W I
  have hi : I ∈ W := k.2.1.1
  have hc : C ∈ W := m.power _ hi
  let B := insert I (insert C (insert (prod I C) (insert (prod omegaZ C) (∅ : Z))))
  have hb : B ∈ W := m.adjoin hi (m.adjoin hc
    (m.adjoin (m.product hi hc) (m.adjoin (m.product m.omega_mem hc) m.empty)))
  let θ := B.rank
  let M := rankIn W θ
  have inside {z : Z} (h : z ∈ B) : z ∈ M :=
    rankIn_iff.mpr ⟨m.trans _ hb h,rank_lt_of_mem h⟩
  have i := inside (show I ∈ B by simp [B])
  have c := inside (show C ∈ B by simp [B])
  have f := inside (show prod I C ∈ B by simp [B])
  have l := inside (show prod omegaZ C ∈ B by simp [B])
  have sub {A X : Z} (x : X ∈ M) (a : A ∈ W) (s : A ⊆ X) : A ∈ M :=
    rankIn_iff.mpr ⟨a,(rank_mono s).trans_lt (rankIn_iff.mp x).2⟩
  have lt : κ < θ := (Ordinal.rank_toZFSet κ).symm.trans_lt (rankIn_iff.mp i).2
  obtain ⟨ζ,j,_,g,e,mov⟩ := k.2.2 θ lt (m.rankOrdinal hb)
  have src := rankIn_trans m.trans θ
  have dst := rankIn_trans m.trans ζ
  have ord := Iteration.maps_ordinal e src dst i (isOrdinal_toZFSet _)
  have seed : I ∈ j I := ord.mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) mov.2
  have fixed {a : Z} (h : a ∈ I) : j a = a := by
    obtain ⟨β,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact mov.1 _ t
  let U := derived C j I
  have hu : U ∈ W := derived_mem m hc hi
    (m.restrictGraph g hc (fun _ a => src _ c a))
  have u : U ∈ M := sub c hu sep_subset
  have incl : U ⊆ C := sep_subset
  have unit : I ∈ U := mem_sep.mpr ⟨mem_powers.mpr ⟨hi,fun _ a => a⟩,seed⟩
  have proper : ∅ ∉ U := by
    intro h
    have eq : j ∅ = ∅ := fixed (by
      simpa [I] using Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans k.1))
    have a := (mem_sep.mp h).2
    rw [eq] at a
    exact notMem_empty _ a
  have up : ∀ A ∈ U, ∀ X ∈ C, A ⊆ X → X ∈ U := by
    intro A ha X hx h
    exact mem_sep.mpr ⟨hx,subset_map e src dst (src _ u ha) (src _ c hx) h
      (mem_sep.mp ha).2⟩
  have closed : ∀ A ∈ U, ∀ X ∈ U, A ∩ X ∈ U := by
    intro A ha X hx
    have a := mem_powers.mp (incl ha)
    have x := mem_powers.mp (incl hx)
    have b : A ∩ X ∈ C := mem_powers.mpr
      ⟨m.intersection a.1 x.1,fun _ h => a.2 (mem_inter.mp h).1⟩
    have p : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, z ∈ v 1 → z ∈ v 2) := by firstOrder
    have t : ∀ z ∈ j A, z ∈ j X → z ∈ j (A ∩ X) :=
      (p.transfer e src dst ![A,X,A ∩ X] (by
        intro r; fin_cases r; exact src _ u ha; exact src _ u hx; exact src _ c b)).mp
          (fun _ a b => mem_inter.mpr ⟨a,b⟩)
    exact mem_sep.mpr ⟨b,t _ (mem_sep.mp ha).2 (mem_sep.mp hx).2⟩
  have decide : ∀ A ∈ C, A ∈ U ∨ I \ A ∈ U := by
    intro A ha
    by_cases h : I ∈ j A
    · exact .inl (mem_sep.mpr ⟨ha,h⟩)
    have b : I \ A ∈ C := mem_powers.mpr
      ⟨m.difference hi (mem_powers.mp ha).1,fun _ t => (mem_sdiff.mp t).1⟩
    have p : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, (¬ z ∈ v 1) → z ∈ v 2) := by firstOrder
    have t : ∀ z ∈ j I, (¬ z ∈ j A) → z ∈ j (I \ A) :=
      (p.transfer e src dst ![I,A,I \ A] (by
        intro r; fin_cases r; exact i; exact src _ c ha; exact src _ c b)).mp
          (fun _ a b => mem_sdiff.mpr ⟨a,b⟩)
    exact .inr (mem_sep.mpr ⟨b,t _ seed h⟩)
  have complete : ∀ x : ℕ → Z, seqZ x ∈ W → (∀ n, x n ∈ U) → meet I x ∈ U := by
    intro x hx t
    have w : omegaZ ∈ M := src _ i (Ordinal.toZFSet_mem_toZFSet_iff.mpr k.1)
    have a (n : ℕ) := incl (t n)
    let y : Play (Letter C) := fun n => ⟨_,a n⟩
    have r : seqZ x ∈ M := sub l hx (play_isFunc y).1
    have b : meet I x ∈ C := mem_powers.mpr ⟨meet_mem m hi hc hx a,sep_subset⟩
    have p : Expressible (fun _ (v : Fin 5 → Z) =>
        ∀ z ∈ v 0, (∀ n ∈ v 1, ∃ A ∈ v 2, pair n A ∈ v 3 ∧ z ∈ A) → z ∈ v 4) := by
      firstOrder
    have t' : ∀ z ∈ j I, (∀ n ∈ j omegaZ, ∃ A ∈ j U, pair n A ∈ j (seqZ x) ∧ z ∈ A) →
        z ∈ j (meet I x) := by
      apply (p.transfer e src dst ![I,omegaZ,U,seqZ x,meet I x] (by
        intro q; fin_cases q; exact i; exact w; exact u; exact r; exact src _ c b)).mp
      change ∀ z ∈ I, (∀ n ∈ omegaZ, ∃ A ∈ U, pair n A ∈ seqZ x ∧ z ∈ A) → z ∈ meet I x
      intro z hz h
      unfold meet
      refine mem_sep.mpr ⟨hz,fun n => ?_⟩
      obtain ⟨A,_,entry,hit⟩ := h _ (natZ_in_omega n)
      exact (seqZ_apply _ _ _).mp entry ▸ hit
    refine mem_sep.mpr ⟨b,t' _ seed ?_⟩
    rw [show j omegaZ = omegaZ from mov.1 _ k.1]
    intro n hn
    obtain ⟨a',rfl⟩ := omegaZ_cases hn
    have v := e.entry src dst r (show pair (natZ a') (x a') ∈ seqZ x from
      (seqZ_apply _ _ _).mpr rfl)
    rw [fixed ((isOrdinal_toZFSet κ).mem_trans hn
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr k.1))] at v
    exact ⟨_,(e.mem (src _ u (t a')) u).mp (t a'),v,(mem_sep.mp (t a')).2⟩
  refine ⟨U,⟨⟨⟨incl,unit,proper,up,closed,decide,complete⟩,hu⟩,?_,?_⟩⟩
  · intro x hx
    let A := I.sep fun y => x ∈ y
    have s : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) := by
      firstOrder
    have a : A ∈ C := mem_powers.mpr
      ⟨s.sep m hi (fun _ => x) (fun _ => m.trans _ hi hx),sep_subset⟩
    have p : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, v 1 ∈ z → z ∈ v 2) := by firstOrder
    have base : ∀ z ∈ I, x ∈ z → z ∈ A := fun _ k v => mem_sep.mpr ⟨k,v⟩
    have t : ∀ z ∈ j I, j x ∈ z → z ∈ j A :=
      (p.transfer e src dst ![I,x,A] (by
        intro q; fin_cases q; exact i; exact src _ i hx; exact src _ c a)).mp base
    exact mem_sep.mpr ⟨a,t _ seed ((fixed hx).symm ▸ hx)⟩
  · intro F hf fn
    have r : F ∈ M := sub f hf (by
      intro p hp
      obtain ⟨x,hx,Y,hy,rfl⟩ := mem_prod.mp (fn.1 hp)
      exact pair_mem_prod.mpr ⟨hx,incl hy⟩)
    let A := ordDiagonal I U F
    have s : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∀ x ∈ v none, ∃ Y ∈ v (some 0), pair x Y ∈ v (some 1) ∧ v none ∈ Y) := by
      firstOrder
    have a : A ∈ C := mem_powers.mpr
      ⟨s.sep m hi ![U,F] (by intro q; fin_cases q; exact hu; exact hf),sep_subset⟩
    have p : Expressible (fun _ (v : Fin 4 → Z) =>
        ∀ z ∈ v 0, (∀ x ∈ z, ∃ Y ∈ v 1, pair x Y ∈ v 2 ∧ z ∈ Y) → z ∈ v 3) := by
      firstOrder
    have base : ∀ z ∈ I, (∀ x ∈ z, ∃ Y ∈ U, pair x Y ∈ F ∧ z ∈ Y) → z ∈ A :=
      fun _ k v => mem_sep.mpr ⟨k,v⟩
    have t : ∀ z ∈ j I, (∀ x ∈ z, ∃ Y ∈ j U, pair x Y ∈ j F ∧ z ∈ Y) → z ∈ j A :=
      (p.transfer e src dst ![I,U,F,A] (by
        intro q; fin_cases q; exact i; exact u; exact r; exact src _ c a)).mp base
    refine mem_sep.mpr ⟨a,t _ seed ?_⟩
    intro x hx
    obtain ⟨Y,hY,_⟩ := fn.2 x hx
    have h := (pair_mem_prod.mp (fn.1 hY)).2
    have v := e.entry src dst r hY
    rw [fixed hx] at v
    exact ⟨_,(e.mem (src _ u h) u).mp h,v,(mem_sep.mp h).2⟩

theorem unbounded (m : ModelsZF W) (large : UnboundedExtendibles W) :
    ∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α, ExtendibleIn W κ ∧
      ∃ U, OrdNormal W κ.toZFSet U := by
  intro α h
  obtain ⟨κ,t,k⟩ := large α h
  exact ⟨κ,t,k,normal m k⟩

end
end UniversalDet.Expanded.Existence
