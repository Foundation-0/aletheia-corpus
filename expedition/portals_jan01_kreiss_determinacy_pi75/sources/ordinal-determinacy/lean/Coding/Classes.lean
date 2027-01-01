import Coding.Centres

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Search.Code.Listing
variable {W : Z} {ι : Type}

def Assigned (D W K X G R : Z) := IsFunc X K R ∧
  ∀ x ∈ X, ∀ i ∈ K, pair x i ∈ R → First D W K X G x i

theorem assigned_code (w k a g r : ι) :
    Expressible (fun D v => Assigned D (v w) (v k) (v a) (v g) (v r)) := by
  unfold Assigned
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.impl
  · firstOrder
  apply first_code

theorem Assigned.unique (o : K.IsOrdinal) (a : Assigned D W K X G R)
    (b : Assigned D W K X G P) : R = P := by
  apply graph_ext a.1 b.1
  intro x h
  exact First.unique o (value a.1 h) (value b.1 h)
    (a.2 _ h _ (value a.1 h) (entry a.1 h)) (b.2 _ h _ (value b.1 h) (entry b.1 h))

theorem assigned (m : ModelsZF D) (ad : Boundary.AD D) (t : Theta D K)
    (hx : X ∈ D) (s : X ⊆ powers D (Cantor D)) (w : Selection D X) :
    ∃ R ∈ D, Assigned D omegaZ K X w.graph R := by
  let P := fun W (v : Option (Fin 4) → Z) =>
    ∃ x ∈ v (some 0), ∃ i ∈ v (some 1), v none = pair x i ∧
      First W (v (some 2)) (v (some 1)) (v (some 0)) (v (some 3)) x i
  have e : Expressible P := by
    unfold P
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply first_code
  let R := (prod X K).sep fun z => ∃ x ∈ X, ∃ i ∈ K,
    z = pair x i ∧ First D omegaZ K X w.graph x i
  have b : R ∈ D := e.sep m (m.product hx t.1) ![X,K,omegaZ,w.graph]
    (by intro i; fin_cases i; exact hx; exact t.1; exact m.omega_mem; exact w.member)
  have hit (x i : Z) (u : pair x i ∈ R) : First D omegaZ K X w.graph x i := by
    obtain ⟨_,y,_,j,_,g,h⟩ := mem_sep.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp g
    exact h
  refine ⟨_,b,⟨sep_subset,?_⟩,fun _ _ _ _ r => hit _ _ r⟩
  intro x h
  obtain ⟨i,l,p⟩ := first_exists m ad t hx s w h
  exact ⟨_,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,l⟩,_,h,_,l,rfl,p⟩,
    fun j q => First.unique t.2.1 (pair_mem_prod.mp (mem_sep.mp q).1).2 l (hit x j q) p⟩

def cell (X R i : Z) := X.sep fun x => pair x i ∈ R

theorem cell_small (m : ModelsZF D) (t : Theta D K) (hx : X ∈ D)
    (s : X ⊆ powers D (Cantor D)) (w : Selection D X)
    (d : Assigned D omegaZ K X w.graph R) (l : i ∈ K) :
    ¬ Emb D K (cell X R i) := by
  rintro ⟨F,b,p⟩
  have g (j : Z) (e : j ∈ K) : Eligible D omegaZ K X w.graph (ev F j) i :=
    (d.2 _ (mem_sep.mp (p.1 _ e)).1 i l (mem_sep.mp (p.1 _ e)).2).1
  by_cases h : Long D K X w.graph
  · obtain ⟨y,a,q⟩ := h _ l
    apply no_cover m t b p (fixed m (m.trans _ hx a))
    intro j e
    obtain ⟨z,_,u,r⟩ := ((g j e).resolve_right (fun k => k.1 h)).2
    obtain rfl := Listing.value_unique w q u
    exact signed_trace m (s (mem_sep.mp (p.1 _ e)).1) r
  obtain ⟨j,e⟩ := t.2.2.1
  have f (a : Z) (k : a ∈ K) := ((g a k).resolve_left (fun r => h r.1)).2
  have v := m.trans _ hx (f j e).element
  apply no_cover m t b p (g := fun _ => ev F j) (by model)
  intro k a
  exact ⟨_,tag_real m 0,Listing.value_unique w (f _ e) (f _ a)⟩

end
end VerificationMaster.Coding
