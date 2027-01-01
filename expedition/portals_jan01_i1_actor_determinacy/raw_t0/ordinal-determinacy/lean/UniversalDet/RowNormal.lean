import UniversalDet.RowSchema
/-! Normalization evaluates to the original row wherever legal and
to the empty graph elsewhere. Omitted rows stay omitted. -/
namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P R K D U L F p x y g : Z} {α : Type} {γ δ : Ord}

def Canonical (M P R K D U L : Z) :=
  Typed P (prod K D) U L ∧ Norm M P R K D U L L

theorem canonical_code (p r k d u l : α) :
    Expressible (fun W v => Canonical W (v p) (v r) (v k) (v d) (v u) (v l)) :=
  Expressible.conj (typed_code p k d u l) (norm_code p r k d u l l)

theorem typed_ext (a : Typed P K U L) (b : Typed P K U F)
    (h : ∀ p x y, triple p x y ∈ L ↔ triple p x y ∈ F) : L = F := by
  ext w
  constructor
  · intro hw
    obtain ⟨p,_,x,_,y,_,rfl⟩ := a.parts hw
    exact (h p x y).mp hw
  · intro hw
    obtain ⟨p,_,x,_,y,_,rfl⟩ := b.parts hw
    exact (h p x y).mpr hw

theorem Valid.congr (ok : Valid M γ δ L g) (eq : active L g = active F g) : Valid M γ δ F g := by
  unfold Valid at *
  rwa [← eq]

theorem valid_empty (m : ModelsZF (extension M g)) (h : 0 < γ) (e : active L g = ∅) :
    Valid M γ δ L g := by
  rw [Valid,e]
  exact ⟨fun _ _ _ k => k.elim,Set.empty_subset _,0,h,_,m.empty,
    fun {_ _ _} a => (notMem_empty _ a).elim,fun _ ⟨_,k⟩ => k.elim⟩

theorem typed_empty : Typed P K U ∅ := fun _ a => (notMem_empty _ a).elim

variable (c : Context M P R γ δ) (hu : U ∈ M)
include c hu

local notation "𝓝" => normalize M P R γ.toZFSet δ.toZFSet U

theorem canonical_empty : Canonical M P R γ.toZFSet δ.toZFSet U ∅ := by
  have k : Typed P (slot γ δ) U ∅ := typed_empty
  refine ⟨k,(norm_iff c.base.model (space_mem c hu) c.base.model.empty).mpr
    (typed_ext k normal_typed ?_)⟩
  intro p x y
  rw [normal_iff c hu c.base.model.empty k]
  refine ⟨fun a => (notMem_empty _ a).elim,?_⟩
  rintro ⟨hp,_,_,h⟩
  obtain ⟨g,gen,hg⟩ := c.base.through c.count hp
  obtain ⟨_,_,_,e,_⟩ := (h g gen hg).2
  exact (notMem_empty _ e).elim

variable (hl : L ∈ M) (d : Typed P (slot γ δ) U L)
include hl d

theorem active_normal (gen : Generic M P R g) :
    Active (𝓝 L) g x y ↔ Valid M γ δ L g ∧ Active L g x y := by
  constructor
  · rintro ⟨p,hp,v,k,rfl⟩
    exact ((normal_iff c hu hl d).mp k).2.2.2 _ gen hp
  · rintro ⟨ok,p,hp,v,k,rfl⟩
    obtain ⟨a,ha,h⟩ := decide c hl d gen ok
    obtain ⟨q,hq,r,l⟩ := gen.directed _ hp _ ha
    obtain ⟨u,hx,hv⟩ := d.types k
    refine ⟨q,hq,v,(normal_iff c hu hl d).mpr ⟨gen.cond _ hq,hx,hv,?_⟩,rfl⟩
    intro w s hw
    exact ⟨h w s (s.upward _ hw _ (gen.cond _ ha) l),p,s.upward _ hw _ u r,v,k,rfl⟩

theorem normal_valid (gen : Generic M P R g) : Valid M γ δ (𝓝 L) g := by
  by_cases h : Valid M γ δ L g
  · apply h.congr
    exact Set.ext fun _ => ((active_normal c hu hl d gen).trans (and_iff_right h)).symm
  · apply valid_empty (c.base.zf gen) c.positive
    exact Set.eq_empty_of_forall_notMem fun _ a => h ((active_normal c hu hl d gen).mp a).1

theorem normal_canonical : Canonical M P R γ.toZFSet δ.toZFSet U (𝓝 L) := by
  have n := normalize_mem c hu hl
  refine ⟨normal_typed,(norm_iff c.base.model (space_mem c hu) n).mpr
    (typed_ext normal_typed normal_typed ?_)⟩
  intro p x y
  have k := @normal_typed M P R γ.toZFSet δ.toZFSet U L
  rw [normal_iff c hu n k,normal_iff c hu hl d]
  constructor
  · rintro ⟨hp,hx,hy,h⟩
    exact ⟨hp,hx,hy,fun g gen u => ⟨normal_valid c hu hl d gen,
      (active_normal c hu hl d gen).mpr (h _ gen u)⟩⟩
  · rintro ⟨hp,hx,hy,h⟩
    exact ⟨hp,hx,hy,fun g gen u => (active_normal c hu hl d gen).mp (h _ gen u).2⟩

omit d in
theorem Canonical.valid (h : Canonical M P R γ.toZFSet δ.toZFSet U L)
    (gen : Generic M P R g) : Valid M γ δ L g := by
  have eq := (norm_iff c.base.model (space_mem c hu) hl).mp h.2
  exact eq.symm ▸ normal_valid c hu hl h.1 gen

end
end UniversalDet.Row
