import Cutoffs.Basic
import Boundary.Uniform

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

/-- Countable choice for an internal relation. First cover all requests
by an internal sequence using DC, then read the first successful index. -/
theorem choose_word (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) {p : Z → Z → Prop}
    (hp : Boundary.Rel D (fun v : Option Unit → Z => p (v (some ())) (v none)))
    (r : ∀ i ∈ omegaZ, ∃ x ∈ X, p i x) :
    ∃ F ∈ sequences D X, ∀ i ∈ omegaZ, p i (ev F i) := by
  have hw := m.omega_mem
  let E := (prod X omegaZ).sep fun z => ∃ i ∈ omegaZ, ∃ x ∈ X, z = pair x i ∧ p i x
  have he : E ∈ D := by
    apply Rel.sep m (m.product hx hw)
    apply Rel.bex m (Tm.const hw)
    apply Rel.bex m (Tm.const hx)
    apply Rel.conj
    · model
    exact hp.lift (Option.elim · none (fun _ => some none))
  have pairE (x i : Z) (a : x ∈ X) (b : i ∈ omegaZ) : pair x i ∈ E ↔ p i x := by
    constructor
    · intro k
      obtain ⟨_,_,_,_,d,q⟩ := (mem_sep.mp k).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp d
      exact q
    exact fun t => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,_,b,_,a,rfl,t⟩
  obtain ⟨a,b,_⟩ := r _ (natZ_in_omega 0)
  obtain ⟨w,t,g⟩ := TA.cover m dc hx he (omega_small m (X := omegaZ) (fun _ l => l))
    ⟨a,b⟩ (fun i c => by obtain ⟨x,e,q⟩ := r _ c; exact ⟨x,e,(pairE x i e c).mpr q⟩)
  let test (i : Z) := omegaZ.sep fun j => pair (ev (playZ w) j) i ∈ E
  let f (i : Z) := ev (playZ w) (firstIn (test i))
  have hf : Fn D f := by unfold f test firstIn; model
  have d (i : Z) (c : i ∈ omegaZ) : f i ∈ X ∧ p i (f i) := by
    obtain ⟨j,k⟩ := g _ c
    have eq : ev (playZ w) (natZ j) = (w j).val :=
      ev_eq (isFunc_iff.mp (play_isFunc w)).2.1 ((seqZ_apply _ _ _).mpr rfl)
    have z : (test i).Nonempty := ⟨_,mem_sep.mpr ⟨natZ_in_omega j,by rw [eq]; exact k⟩⟩
    obtain ⟨l,q⟩ := mem_sep.mp (first (isOrdinal_toZFSet _) sep_subset z).1
    have y := value (play_isFunc w) l
    exact ⟨y,(pairE _ _ y c).mp q⟩
  refine ⟨_,word.mpr ⟨graph_mem m hw hf,graph_fn (fun _ c => (d _ c).1)⟩,?_⟩
  exact fun _ c => by rw [ev_graph c]; exact (d _ c).2

theorem lift_words (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (sur : ImageOf D X Y) :
    ImageOf D (sequences D X) (sequences D Y) := by
  obtain ⟨F,hf,f,c⟩ := sur
  let q (s : Z) := graphOn omegaZ fun i => ev F (ev s i)
  have hw := m.omega_mem
  have hq : Fn D q := by unfold q; model
  have w (s : Z) (a : s ∈ sequences D X) : q s ∈ sequences D Y :=
    word.mpr ⟨hq.val (word.mp a).1,graph_fn fun _ b => value f (value (word.mp a).2 b)⟩
  apply image_fn m (sequences_in m hx) hq w
  intro t a
  obtain ⟨ht,u⟩ := word.mp a
  obtain ⟨s,b,e⟩ := choose_word m dc hx (p := fun i x => ev F x = ev t i) (by model)
    (fun _ k => c _ (value u k))
  exact ⟨_,b,graph_ext (word.mp (w s b)).2 u (fun i d => by unfold q; rw [ev_graph d]; exact e i d)⟩

end
end UniversalDet.Cutoffs
