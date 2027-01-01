import UniversalDet.RowDecide

namespace UniversalDet.Row
noncomputable section
open ZFSet Iteration Forcing
variable {M P R K D U L F w p x y : Z} {α : Type} {γ δ : Ord}

def space (P K D U : Z) := prod P (prod (prod K D) U)

theorem in_space : w ∈ space P K D U ↔
    ∃ p ∈ P, ∃ x ∈ prod K D, ∃ y ∈ U, w = triple p x y := by
  constructor
  · intro h
    obtain ⟨p,hp,u,hu,rfl⟩ := mem_prod.mp h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hu
    exact ⟨p,hp,x,hx,y,hy,rfl⟩
  · rintro ⟨p,hp,x,hx,y,hy,rfl⟩
    exact pair_mem_prod.mpr ⟨hp,pair_mem_prod.mpr ⟨hx,hy⟩⟩

theorem space_code (p k d u w : α) :
    Expressible (fun _ v => v w ∈ space (v p) (v k) (v d) (v u)) := by
  have h : Expressible (fun W (v : α → Z) => ∃ a ∈ v p, ∃ t ∈ W, v w = pair a t ∧
      ∃ x ∈ W, ∃ y ∈ v u, t = pair x y ∧ ∃ i ∈ v k, ∃ j ∈ v d, x = pair i j) := by firstOrder
  obtain ⟨φ,r⟩ := h
  refine ⟨φ,fun W m S v hv => (r W m S v hv).trans ?_⟩
  dsimp only
  rw [in_space]
  constructor
  · rintro ⟨a,ha,t,_,e,x,_,y,hy,rfl,i,hi,j,hj,rfl⟩
    exact ⟨a,ha,_,pair_mem_prod.mpr ⟨hi,hj⟩,y,hy,e⟩
  · rintro ⟨a,ha,x,hx,y,hy,e⟩
    have t := hv w
    rw [e] at t
    exact ⟨a,ha,_,snd_in m t,e,x,fst_in m (snd_in m t),y,hy,rfl,mem_prod.mp hx⟩

theorem typed_code (p k d u l : α) :
    Expressible (fun _ v => Typed (v p) (prod (v k) (v d)) (v u) (v l)) := by
  have h : Expressible (fun _ (v : α → Z) =>
      ∀ w ∈ v l, w ∈ space (v p) (v k) (v d) (v u)) := by
    apply Expressible.boundedAll
    apply space_code
  obtain ⟨φ,r⟩ := h
  exact ⟨φ,fun W m S v hv => (r W m S v hv).trans
    ⟨fun k _ e => k _ e,fun k _ e => k e⟩⟩

def Pick (M P R K D L w : Z) :=
  ∃ p ∈ M, ∃ t ∈ M, w = pair p t ∧ ∃ x ∈ M, ∃ y ∈ M, t = pair x y ∧
    Selected M P R K D L p x y

def Norm (M P R K D U L F : Z) :=
  ∀ w ∈ M, w ∈ F ↔ w ∈ space P K D U ∧ Pick M P R K D L w

def normalize (M P R K D U L : Z) :=
  (space P K D U).sep (Pick M P R K D L)

theorem pick_code (p r k d l w : α) :
    Expressible (fun W v => Pick W (v p) (v r) (v k) (v d) (v l) (v w)) := by
  unfold Pick
  repeat' first
    | apply selected_code
    | apply Expressible.bound
    | apply Expressible.ordered
    | apply Expressible.conj

theorem norm_code (p r k d u l f : α) :
    Expressible (fun W v => Norm W (v p) (v r) (v k) (v d) (v u) (v l) (v f)) := by
  unfold Norm
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  apply Expressible.conj
  · apply space_code
  · apply pick_code

theorem norm_iff (m : ModelsZF M) (ha : space P K D U ∈ M) (hf : F ∈ M) :
    Norm M P R K D U L F ↔ F = normalize M P R K D U L := by
  constructor
  · intro k
    ext w
    rw [normalize,mem_sep]
    exact ⟨fun h => (k _ (m.trans _ hf h)).mp h,fun h => (k _ (m.trans _ ha h.1)).mpr h⟩
  · rintro rfl w _
    exact mem_sep

theorem space_mem (c : Context M P R γ δ) (hu : U ∈ M) :
    space P γ.toZFSet δ.toZFSet U ∈ M :=
  c.base.model.product c.base.order.conditions
    (c.base.model.product (c.base.model.product c.row c.high) hu)

theorem normalize_mem (c : Context M P R γ δ) (hu : U ∈ M) (hl : L ∈ M) :
    normalize M P R γ.toZFSet δ.toZFSet U L ∈ M := by
  apply (pick_code (some 0) (some 1) (some 2) (some 3) (some 4) none).sep c.base.model
    (space_mem c hu) ![P,R,γ.toZFSet,δ.toZFSet,L]
  intro i; fin_cases i
  · exact c.base.order.conditions
  · exact c.base.order.order
  · exact c.row
  · exact c.high
  · exact hl

theorem normal_typed : Typed P (prod K D) U (normalize M P R K D U L) := ZFSet.sep_subset

theorem normal_iff (c : Context M P R γ δ) (hu : U ∈ M) (hl : L ∈ M)
    (d : Typed P (slot γ δ) U L) :
    triple p x y ∈ normalize M P R γ.toZFSet δ.toZFSet U L ↔
      p ∈ P ∧ x ∈ slot γ δ ∧ y ∈ U ∧
      ∀ g, Generic M P R g → p ∈ g → Valid M γ δ L g ∧ Active L g x (val g y) := by
  have m := c.base.model
  rw [normalize,mem_sep]
  constructor
  · rintro ⟨h,q,_,u,_,e,v,hv,a,ha,f,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp f
    obtain ⟨hp,t⟩ := pair_mem_prod.mp h
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp t
    exact ⟨hp,hx,hy,(selected_iff c hl d hp hv ha).mp k⟩
  · rintro ⟨hp,hx,hy,k⟩
    have h := m.trans _ (m.product c.row c.high) hx
    have u := m.trans _ hu hy
    exact ⟨pair_mem_prod.mpr ⟨hp,pair_mem_prod.mpr ⟨hx,hy⟩⟩,p,c.base.point hp,_,
      m.ordered h u,rfl,x,h,y,u,rfl,(selected_iff c hl d hp h u).mpr k⟩

end
end UniversalDet.Row
