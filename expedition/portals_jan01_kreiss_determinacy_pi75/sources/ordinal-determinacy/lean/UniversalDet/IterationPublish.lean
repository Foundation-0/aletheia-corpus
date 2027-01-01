import UniversalDet.IterationWindow

/-! A total reading of a list name on the worlds. Outside the chosen
cone the reading is constantly the cone point. Inside it the individual
entries are tested by literal graph membership. Every checked parameter
may use the deciding condition itself as its anchor. -/
namespace UniversalDet.Iteration
open ZFSet Forcing Search.Code
noncomputable section
variable {D B T I P q H z i p s : Z}

def Reads (i p q H f : Z) : Prop := (q ∈ H ∧ pair i p ∈ f) ∨ (q ∉ H ∧ p = q)

theorem reads_code : Expressible (fun _ (v : Fin 5 → Z) =>
    Reads (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold Reads
  firstOrder

def reading (i p s q H z : Z) : Fin 5 → Z := ![check s i,check s p,check s q,H,z]

theorem reading_mem (d : ModelsZF D) (hi : i ∈ D) (hp : p ∈ D) (hs : s ∈ D)
    (hq : q ∈ D) (hh : H ∈ D) (hz : z ∈ D) : InModel D (reading i p s q H z) := by
  intro j
  fin_cases j
  · exact check_mem d hs hi
  · exact check_mem d hs hp
  · exact check_mem d hs hq
  · exact hh
  · exact hz

theorem read_filter {W G : Z} (m : ModelsZF W) (ev : Evaluates D W G)
    (sub : G ⊆ B) (hs : s ∈ G) (hv : InModel D (reading i p s q (filterName B) z)) :
    Holds W reads_code.choose (val G ∘ reading i p s q (filterName B) z) ↔
      Reads i p q G (val G z) := by
  have v : InModel W (val G ∘ reading i p s q (filterName B) z) :=
    fun j => (ev _).mpr ⟨_,hv j,rfl⟩
  have eq : val G ∘ reading i p s q (filterName B) z = ![i,p,q,G,val G z] := by
    funext j
    fin_cases j
    · exact val_check hs _
    · exact val_check hs _
    · exact val_check hs _
    · exact val_filterName sub
    · rfl
  rw [eq] at v ⊢
  exact reads_code.choose_spec _ m.trans _ _ v

def Posted (D B T i p s q H z : Z) : Prop :=
  ∃ l ∈ D, ∃ u ∈ D, ∃ r ∈ D, Trace Collects D s i l ∧ Trace Collects D s p u ∧
    Trace Collects D s q r ∧ forces D B T s reads_code.choose ![l,u,r,H,z]

theorem posted_code {α : Type} (b t i p s q h z : α) :
    Expressible (fun W v => Posted W (v b) (v t) (v i) (v p) (v s) (v q) (v h) (v z)) := by
  unfold Posted
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  apply Expressible.conj
  · apply trace_code collects_code
  let k := fun j : α => some (some (some j))
  have u := forces_code reads_code.choose (k b) (k t) (k s)
    ![some (some none),some none,none,k h,k z]
  have eq (v : Option (Option (Option α)) → Z) :
      v ∘ ![some (some none),some none,none,k h,k z] =
        ![v (some (some none)),v (some none),v none,v (k h),v (k z)] := by
    funext j
    fin_cases j <;> rfl
  simp only [eq] at u
  exact u

theorem posted_iff (d : ModelsZF D) (hi : i ∈ D) (hp : p ∈ D) (hs : s ∈ D) (hq : q ∈ D) :
    Posted D B T i p s q H z ↔ forces D B T s reads_code.choose (reading i p s q H z) := by
  constructor
  · rintro ⟨l,hl,u,hu,r,hr,e₁,e₂,e₃,h⟩
    rw [(check_iff d hs hi hl).mp e₁,(check_iff d hs hp hu).mp e₂,
      (check_iff d hs hq hr).mp e₃] at h
    exact h
  · intro h
    have hl := check_mem d hs hi
    have hu := check_mem d hs hp
    have hr := check_mem d hs hq
    exact ⟨_,hl,_,hu,_,hr,(check_iff d hs hi hl).mpr rfl,(check_iff d hs hp hu).mpr rfl,
      (check_iff d hs hq hr).mpr rfl,h⟩

def publish (D B T I P q H z : Z) :=
  filterPairs (prod (prod I B) P) fun e p =>
    ∃ i ∈ D, ∃ s ∈ D, e = pair i s ∧ Posted D B T i p s q H z

theorem publish_mem (b : Base D B T) (hi : I ∈ D) (hp : P ∈ D)
    (hq : q ∈ D) (hh : H ∈ D) (hz : z ∈ D) : publish D B T I P q H z ∈ D := by
  let v := ![B,T,q,H,z]
  have hv : InModel D v := by
    intro j
    fin_cases j
    · exact b.order.conditions
    · exact b.order.order
    · exact hq
    · exact hh
    · exact hz
  let k := fun j : Fin 5 => some (some (some j))
  have e : Expressible (fun W (r : Option (Option (Option (Fin 5))) → Z) =>
      ∃ l ∈ W, ∃ s ∈ W, r (some none) = pair l s ∧
        Posted W (r (k 0)) (r (k 1)) l (r none) s (r (k 2)) (r (k 3)) (r (k 4))) := by
    apply Expressible.bound
    apply Expressible.bound
    apply Expressible.conj
    · apply Expressible.ordered
    · apply posted_code
  obtain ⟨φ,hφ⟩ := e
  have bound := b.model.product (b.model.product hi b.order.conditions) hp
  apply b.model.filter bound _ v hv φ
  intro x hx y hy t ht
  apply hφ D b.model.trans _ (bindVar y (bindVar x (bindVar t v)))
  rintro (_|_|_|j)
  · exact hy
  · exact hx
  · exact b.model.trans _ bound ht
  · exact hv j

theorem publish_iff (b : Base D B T) (hi : I ∈ D) (hp : P ∈ D)
    (hq : q ∈ D) (hil : i ∈ I) (hpl : p ∈ P) (hs : s ∈ B) :
    pair (pair i s) p ∈ publish D B T I P q H z ↔
      forces D B T s reads_code.choose (reading i p s q H z) := by
  have hm := b.model.trans _ hi hil
  rw [publish,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨hil,hs⟩,hpl⟩),
    ← posted_iff b.model hm (b.model.trans _ hp hpl) (b.point hs) hq]
  constructor
  · rintro ⟨_,_,_,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact h
  · exact fun h => ⟨_,hm,_,b.point hs,rfl,h⟩

end
end UniversalDet.Iteration
