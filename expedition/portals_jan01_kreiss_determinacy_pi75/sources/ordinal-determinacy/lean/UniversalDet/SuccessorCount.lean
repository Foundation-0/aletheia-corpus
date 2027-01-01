import UniversalDet.SuccessorDomains
import UniversalDet.LimitSmall

/-!
# The countable subsets in a tower ultrapower

Each individual countable argument is mapped pointwise. The image
of the entire support as a set of individual images is countable in
the target even when the support is uncountable in the ground.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M X Y a : Z} {δ : Ord}

def CountTest (M w a : Z) :=
  (¬ ∃ z ∈ a, z = z) ∨
    ∃ f ∈ M, IsFunc w a f ∧ ∀ z ∈ a, ∃ i ∈ w, pair i z ∈ f

theorem countTest (h : a ∈ CountableIn M X) : CountTest M omegaZ a := (mem_sep.mp h).2

theorem countable_image (m : ModelsZF M) (j : Image M)
    (ha : a ∈ CountableIn M X) : j.map a = imageSupport j.map a := by
  have am := (countable_parts ha).1
  ext z
  constructor
  · intro k
    rcases countTest ha with no|⟨f,hf,fn,surj⟩
    · have code : Expressible (fun _ (v : Fin 1 → Z) => ¬ ∃ x ∈ v 0, x = x) := by firstOrder
      have lack : ¬ ∃ x ∈ j.map a, x = x :=
        (code.transfer j.elem m.trans j.trans (fun _ => a) (fun _ => am)).mp no
      exact (lack ⟨z,k,rfl⟩).elim
    have code : Expressible (fun _ (v : Fin 3 → Z) =>
        IsFunc (v 0) (v 1) (v 2) ∧ ∀ y ∈ v 1, ∃ i ∈ v 0, pair i y ∈ v 2) := by firstOrder
    have hv : InModel M ![omegaZ,a,f] :=
      by intro i; fin_cases i; exact m.omega_mem; exact am; exact hf
    have h' : IsFunc (j.map omegaZ) (j.map a) (j.map f) ∧
        ∀ y ∈ j.map a, ∃ i ∈ j.map omegaZ, pair i y ∈ j.map f :=
      (code.transfer j.elem m.trans j.trans _ hv).mp ⟨fn,surj⟩
    rw [j.omega] at h'
    obtain ⟨i,hi,hiz⟩ := h'.2 z k
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨x,kx,_⟩ := fn.2 _ hi
    have e := j.elem.entry m.trans j.trans hf kx
    rw [j.nat] at e
    exact mem_range.mpr ⟨⟨x,(pair_mem_prod.mp (fn.1 kx)).2⟩,(h'.1.2 _ hi).unique e hiz⟩
  intro k
  obtain ⟨x,rfl⟩ := mem_range.mp k
  exact (j.elem.mem (m.trans _ am x.property) am).mp x.property

theorem target_model (m : ModelsZFC M) (j : Image M) : ModelsZFC j.target := by
  have ht := j.elem.zf_up m.1 j.trans (j.omega ▸ j.elem.maps m.1.omega_mem)
  exact ⟨ht,(j.elem.choice m.1 ht).mp m.2⟩

theorem seed_mem (s : OrdinaryTower M δ) (k : s.Index) (hx : X ∈ M)
    (small : X.rank < δ) : imageSupport (s.images k).map X ∈ (s.images k).target :=
  (s.images k).trans _ ((s.images k).elem.maps (countable_in s.base.model hx))
    (s.domain X hx small k)

theorem seed_count (s : OrdinaryTower M δ) (k : s.Index) (hx : X ∈ M)
    (small : X.rank < δ) :
    imageSupport (s.images k).map X ∈ CountableIn (s.images k).target ((s.images k).map X) := by
  have m := s.base.model
  let j := s.images k
  let Y := CountableIn M X
  have code : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ a ∈ v 0, CountTest W (v 1) a) := by unfold CountTest; firstOrder
  have hv : InModel M ![Y,omegaZ] := by intro i; fin_cases i; exact countable_in m hx; exact m.omega_mem
  have h : ∀ a ∈ j.map Y, CountTest j.target (j.map omegaZ) a :=
    (code.transfer j.elem m.trans j.trans _ hv).mp (fun _ ha => countTest ha)
  rw [j.omega] at h
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,seed_mem s k hx small⟩,
    h _ (s.domain _ hx small k)⟩
  intro z hz
  obtain ⟨x,rfl⟩ := mem_range.mp hz
  exact (j.elem.mem (m.trans _ hx x.property) hx).mp x.property

end
end UniversalDet.Successor
