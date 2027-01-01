import UniversalDet.MeasureInput

/-!
# Derived measures at a moving tag

All lists in the completeness test are lists of the final ZFC model W.
OldPlays brings them back to the diagonal D. The rank estimate then
places them inside the source of the same fixed embedding.
-/
namespace UniversalDet.Measure
noncomputable section
open ZFSet
variable {D W K M N I C A B ξ : Z} {S : Ord → Z} {κ η ζ : Ord}
    {q : Z → Z} {E : Z → Prop}

def derived (C : Z) (q : Z → Z) (ξ : Z) := C.sep fun A => ξ ∈ q A

theorem derived_mem (m : ModelsZF D) (hc : C ∈ D) (hξ : ξ ∈ D)
    (hg : graphOn C q ∈ D) : derived C q ξ ∈ D := by
  have h : derived C q ξ =
      C.sep (fun A => ∃ B ∈ D, pair A B ∈ graphOn C q ∧ ξ ∈ B) := by
    ext A
    rw [derived,mem_sep,mem_sep]
    apply and_congr_right
    intro ha
    have e : pair A (q A) ∈ graphOn C q := pair_graphOn.mpr ⟨ha,rfl⟩
    exact ⟨fun t => ⟨_,snd_in m.trans (m.trans _ hg e),e,t⟩,
      fun ⟨_,_,a,b⟩ => (pair_graphOn.mp a).2 ▸ b⟩
  rw [h]
  have p : Expressible (fun V (v : Option (Fin 2) → Z) =>
    ∃ B ∈ V, pair (v none) B ∈ v (some 0) ∧ v (some 1) ∈ B) := by firstOrder
  exact p.sep m hc ![graphOn C q,ξ] (by intro i; fin_cases i; exact hg; exact hξ)

theorem subset_map (e : Elementary E M N q) (m : M.IsTransitive) (n : N.IsTransitive)
    (ha : A ∈ M) (hb : B ∈ M) (h : A ⊆ B) : q A ⊆ q B := by
  have p : Expressible (fun _ (v : Fin 2 → Z) => ∀ z ∈ v 0, z ∈ v 1) := by firstOrder
  exact (p.transfer e m n ![A,B] (by intro i; fin_cases i; exact ha; exact hb)).mp h

def allEntries (ω C f z : Z) := ∀ i ∈ ω, ∀ A ∈ C, pair i A ∈ f → z ∈ A

theorem entries_iff {x : ℕ → Z} (h : ∀ n, x n ∈ C) (z : Z) :
    allEntries omegaZ C (seqZ x) z ↔ ∀ n, z ∈ x n := by
  constructor
  · exact fun t n => t _ (natZ_in_omega n) _ (h n) ((seqZ_apply _ _ _).mpr rfl)
  · intro t i hi A _ a
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (seqZ_apply _ _ _).mp a ▸ t n

theorem meet_mem (m : ModelsZF D) (hi : I ∈ D) (hc : C ∈ D)
    {x : ℕ → Z} (hx : seqZ x ∈ D) (h : ∀ n, x n ∈ C) : meet I x ∈ D := by
  have eq : meet I x = I.sep (allEntries omegaZ C (seqZ x)) := by
    ext z
    rw [meet,mem_sep,mem_sep,entries_iff h]
  rw [eq]
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      allEntries (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold allEntries
    firstOrder
  exact p.sep m hi ![omegaZ,C,seqZ x]
    (by intro i; fin_cases i; exact m.omega_mem; exact hc; exact hx)

theorem derived_complete (e : Tagged K S E κ η ζ q)
    (m : ModelsZF D) (old : OldPlays D W) (sub : D ⊆ K)
    (hc : C ∈ D) (alg : Algebra D I C) (hi : I ∈ D) (pad : C.rank < η)
    (hξ : ξ ∈ q I) (x : ℕ → Z) (hx : seqZ x ∈ W) (h : ∀ n, x n ∈ derived C q ξ) :
    meet I x ∈ derived C q ξ := by
  have t : ∀ n, x n ∈ C := fun n => (mem_sep.mp (h n)).1
  let y : Play (Letter C) := fun n => ⟨_,t n⟩
  have hd : seqZ x ∈ D := old C hc y hx
  have hm := meet_mem m hi hc hd t
  have hm' := (alg _).mpr ⟨hm,sep_subset⟩
  have c := rankIn_iff.mpr ⟨sub hc,pad⟩
  have i := e.source _ c ((alg I).mpr ⟨hi,fun _ a => a⟩)
  have w : omegaZ ∈ rankIn K η := e.ordinal (e.big.trans e.src)
  have r := (rank_mono (play_isFunc y).1).trans_lt
    (Iteration.rank_prod_lt e.lim (rankIn_iff.mp w).2 pad)
  have f : seqZ x ∈ rankIn K η := rankIn_iff.mpr ⟨sub hd,r⟩
  have xmem := fun n => e.source _ c (t n)
  have maps := e.elem.seq e.source e.target e.jump e.big w x xmem f
  have p : Expressible (fun _ (v : Fin 5 → Z) =>
      ∀ z ∈ v 0, allEntries (v 1) (v 2) (v 3) z → z ∈ v 4) := by
    unfold allEntries
    firstOrder
  have hv : InModel (rankIn K η) ![I,omegaZ,C,seqZ x,meet I x] := by
    intro k; fin_cases k; exact i; exact w; exact c; exact f; exact e.source _ c hm'
  have base : ∀ z ∈ I, allEntries omegaZ C (seqZ x) z → z ∈ meet I x :=
    fun z hz ha => mem_sep.mpr ⟨hz,(entries_iff t z).mp ha⟩
  have a : ∀ z ∈ q I, allEntries (q omegaZ) (q C) (q (seqZ x)) z → z ∈ q (meet I x) :=
    (p.transfer e.elem e.source e.target _ hv).mp base
  refine mem_sep.mpr ⟨hm',a _ hξ ?_⟩
  rw [maps,show q omegaZ = omegaZ from e.jump.1 _ e.big]
  apply (entries_iff (x := q ∘ x) (C := q C)
    (fun n => (e.elem.mem (xmem n) c).mp (t n)) ξ).mpr
  exact fun n => (mem_sep.mp (h n)).2

theorem derived_ultra (e : Tagged K S E κ η ζ q)
    (m : ModelsZF D) (old : OldPlays D W) (sub : D ⊆ K)
    (hc : C ∈ D) (alg : Algebra D I C) (hi : I ∈ D) (pad : C.rank < η)
    (hξ : ξ ∈ q I) : Ultra W I C (derived C q ξ) := by
  have c := rankIn_iff.mpr ⟨sub hc,pad⟩
  have incl : derived C q ξ ⊆ C := sep_subset
  have unit := (alg I).mpr ⟨hi,fun _ h => h⟩
  have i := e.source _ c unit
  refine ⟨incl,mem_sep.mpr ⟨unit,hξ⟩,?_,?_,?_,?_,
    derived_complete e m old sub hc alg hi pad hξ⟩
  · intro he
    have empty := e.source _ c (incl he)
    have p : Expressible (fun _ (v : Fin 1 → Z) => ∀ z ∈ v 0, ¬z ∈ v 0) := by firstOrder
    have a : ∀ z ∈ q ∅, ¬z ∈ q ∅ :=
      (p.transfer e.elem e.source e.target ![∅]
        (by intro k; fin_cases k; exact empty)).mp (fun _ _ => notMem_empty _)
    exact a ξ (mem_sep.mp he).2 (mem_sep.mp he).2
  · intro A ha B hb s
    exact mem_sep.mpr ⟨hb,subset_map e.elem e.source e.target (e.source _ c (incl ha))
      (e.source _ c hb) s (mem_sep.mp ha).2⟩
  · intro A ha B hb
    have a := (alg _).mp (incl ha)
    have b := (alg _).mp (incl hb)
    have hi' := (alg _).mpr ⟨m.intersection a.1 b.1,fun _ z => a.2 (mem_inter.mp z).1⟩
    have p : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, z ∈ v 1 → z ∈ v 2) := by firstOrder
    have hv : InModel (rankIn K η) ![A,B,A ∩ B] := by
      intro k; fin_cases k
      · exact e.source _ c (incl ha)
      · exact e.source _ c (incl hb)
      · exact e.source _ c hi'
    have t : ∀ z ∈ A, z ∈ B → z ∈ A ∩ B := fun _ l r => mem_inter.mpr ⟨l,r⟩
    have l : ∀ z ∈ q A, z ∈ q B → z ∈ q (A ∩ B) :=
      (p.transfer e.elem e.source e.target _ hv).mp t
    exact mem_sep.mpr ⟨hi',l ξ (mem_sep.mp ha).2 (mem_sep.mp hb).2⟩
  · intro A ha
    by_cases h : ξ ∈ q A
    · exact .inl (mem_sep.mpr ⟨ha,h⟩)
    have hdiff := (alg _).mpr ⟨m.difference hi ((alg _).mp ha).1,fun _ z => (mem_sdiff.mp z).1⟩
    have p : Expressible (fun _ (v : Fin 3 → Z) =>
        ∀ z ∈ v 0, (¬z ∈ v 1) → z ∈ v 2) := by firstOrder
    have hv : InModel (rankIn K η) ![I,A,I \ A] := by
      intro k; fin_cases k; exact i; exact e.source _ c ha; exact e.source _ c hdiff
    have t : ∀ z ∈ I, (¬z ∈ A) → z ∈ I \ A := fun _ l r => mem_sdiff.mpr ⟨l,r⟩
    have l : ∀ z ∈ q I, (¬z ∈ q A) → z ∈ q (I \ A) :=
      (p.transfer e.elem e.source e.target _ hv).mp t
    exact .inr (mem_sep.mpr ⟨hdiff,l ξ hξ h⟩)

end
end UniversalDet.Measure
