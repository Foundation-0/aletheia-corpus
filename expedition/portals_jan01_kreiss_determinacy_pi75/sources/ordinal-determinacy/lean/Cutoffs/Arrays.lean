import Cutoffs.Choice

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- The internal pairing of natural numbers is onto as well as one-to-one. -/
theorem num_onto (m : ModelsZF D) (a : i ∈ omegaZ) :
    ∃ j ∈ omegaZ, ∃ k ∈ omegaZ, num D j k = i := by
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  exact ⟨_,natZ_in_omega (Nat.unpair n).1,_,natZ_in_omega (Nat.unpair n).2,
    by rw [num_eq m,Nat.pair_unpair]⟩

def unflatten (D s : Z) :=
  graphOn omegaZ fun i => graphOn omegaZ fun j => ev s (num D i j)

theorem arrays (m : ModelsZF D) (hx : X ∈ D) :
    ImageOf D (sequences D X) (sequences D (sequences D X)) := by
  have w := m.omega_mem
  have t := table_mem m
  have hf : Fn D (unflatten D) := by unfold unflatten num; model
  have map (s : Z) (a : s ∈ sequences D X) :
      unflatten D s ∈ sequences D (sequences D X) := by
    obtain ⟨hs,f⟩ := word.mp a
    apply word.mpr
    refine ⟨hf.val hs,graph_fn ?_⟩
    intro i b
    have hi := m.trans _ w b
    exact word.mpr ⟨graph_mem m w (by unfold num; model),
      graph_fn fun _ c => value f (num_mem m b c)⟩
  apply image_fn m (sequences_in m hx) hf map
  intro y a
  obtain ⟨hy,f⟩ := word.mp a
  let r (n : Z) := ⋃₀ (X.sep fun x => ∃ i ∈ omegaZ, ∃ j ∈ omegaZ,
    num D i j = n ∧ ev (ev y i) j = x)
  have hr : Fn D r := by unfold r num; model
  have atij (i : Z) (b : i ∈ omegaZ) (j : Z) (c : j ∈ omegaZ) :
      r (num D i j) = ev (ev y i) j := by
    apply singleton_union (value (word.mp (value f b)).2 c)
    intro z _
    constructor
    · rintro ⟨k,d,l,e,g,rfl⟩
      obtain ⟨rfl,rfl⟩ := (num_inj m d e b c).mp g
      rfl
    rintro rfl
    exact ⟨i,b,j,c,rfl,rfl⟩
  have aa : graphOn omegaZ r ∈ sequences D X := by
    refine word.mpr ⟨graph_mem m w hr,graph_fn ?_⟩
    intro n b
    obtain ⟨i,c,j,d,rfl⟩ := num_onto m b
    rw [atij i c j d]
    exact value (word.mp (value f c)).2 d
  have v := (word.mp (map _ aa)).2
  refine ⟨_,aa,graph_ext v f ?_⟩
  intro i b
  apply graph_ext (word.mp (value v b)).2 (word.mp (value f b)).2
  intro j c
  unfold unflatten
  rw [ev_graph b,ev_graph c,ev_graph (num_mem m b c),atij _ b _ c]

theorem constant_word (m : ModelsZF D) (hx : X ∈ D) (a : x ∈ X) :
    graphOn omegaZ (fun _ => x) ∈ sequences D X :=
  word.mpr ⟨graph_mem m m.omega_mem (Tm.const (m.trans _ hx a)),graph_fn fun _ _ => a⟩

theorem letters (m : ModelsZF D) (hx : X ∈ D) : ImageOf D (sequences D X) X := by
  have h := natZ_mem m 0
  apply image_fn m (sequences_in m hx) (f := fun w => ev w (natZ 0)) (by model)
    (fun _ a => value (word.mp a).2 (natZ_in_omega _))
  exact fun _ a => ⟨_,constant_word m hx a,ev_graph (natZ_in_omega _)⟩

theorem pairs (m : ModelsZF D) (hx : X ∈ D) (a : ImageOf D X A) (b : ImageOf D X B) :
    ImageOf D (sequences D X) (prod A B) := by
  classical
  obtain ⟨F,hf,f,c⟩ := a
  obtain ⟨G,hg,g,d⟩ := b
  have z := natZ_mem m 0
  have o := natZ_mem m 1
  let read (w : Z) := pair (ev F (ev w (natZ 0))) (ev G (ev w (natZ 1)))
  apply image_fn m (sequences_in m hx) (f := read) (by unfold read; model)
    (fun _ t => pair_mem_prod.mpr ⟨value f (value (word.mp t).2 (natZ_in_omega _)),
      value g (value (word.mp t).2 (natZ_in_omega _))⟩)
  intro p hp
  obtain ⟨x,r,y,s,rfl⟩ := mem_prod.mp hp
  obtain ⟨i,u,rfl⟩ := c _ r
  obtain ⟨j,v,rfl⟩ := d _ s
  have hi := m.trans _ hx u
  have hj := m.trans _ hx v
  let l (n : Z) := if n = natZ 0 then i else j
  have h : Fn D l := by unfold l; model
  have k : graphOn omegaZ l ∈ sequences D X :=
    word.mpr ⟨graph_mem m m.omega_mem h,graph_fn fun n _ => by unfold l; split <;> assumption⟩
  refine ⟨_,k,?_⟩
  unfold read
  rw [ev_graph (natZ_in_omega 0),ev_graph (natZ_in_omega 1)]
  simp [l,natZ_inj]

theorem joint_codes (m : ModelsZF D) (hx : X ∈ D)
    (a : ImageOf D (sequences D X) A) (b : ImageOf D (sequences D X) B) :
    ImageOf D (sequences D X) (prod A B) :=
  ImageOf.comp m (sequences_in m hx) (arrays m hx) (pairs m (sequences_in m hx) a b)

end
end UniversalDet.Cutoffs
