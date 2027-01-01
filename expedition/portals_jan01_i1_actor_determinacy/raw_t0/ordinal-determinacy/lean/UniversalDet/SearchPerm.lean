import UniversalDet.SearchRows

/-! The permutation of conditions is a set in the ground. -/
namespace UniversalDet.Search.Code.Collapse
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M p q : Z} {δ : Ord}

def Contains (M p i b z : Z) := ∃ a ∈ M, a = P₂ i b ∧ P₂ a z ∈ p

def Action (M ω D K G p q : Z) :=
  ∀ i ∈ ω, ∃ j ∈ ω, Switch K G i j ∧
    ∀ b ∈ D, ∀ z ∈ b, Contains M p i b z ↔ Contains M q j b z

theorem contains_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    {b : Z} (hb : b ∈ δ.toZFSet) (p : Z) (i : ℕ) (z : Z) :
    Contains M p (natZ i) b z ↔ cell i b z ∈ p := by
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,m.ordered (natZ_mem m i) (m.trans _ hd hb),rfl,h⟩

theorem action_iff (m : ModelsZF M) (hd : δ.toZFSet ∈ M)
    (hp : LevyCondition δ p) (hq : LevyCondition δ q) (k : ℕ) :
    Action M omegaZ δ.toZFSet (natZ (2*k)) (rowGraph k) p q ↔ act k p = q := by
  constructor
  · intro h
    have eq (n : ℕ) (b) (hb : b ∈ δ.toZFSet) (z) (hz : z ∈ b) :
        cell n b z ∈ act k p ↔ cell n b z ∈ q := by
      obtain ⟨a,_,e,t⟩ := h _ (natZ_in_omega (flipRow k n))
      have at' := t _ hb z hz
      rw [← (switch_iff _ _).mp e,flipRow_inv,contains_iff m hd hb,contains_iff m hd hb] at at'
      have e' := act_cell (b := b) (z := z) hp k (flipRow k n)
      rw [flipRow_inv] at e'
      exact e'.trans at'
    ext z
    constructor
    · intro hz
      obtain ⟨i,b,hb,y,hy,rfl⟩ := as_cell (act_valid hp k) hz
      exact (eq i b hb y hy).mp hz
    · intro hz
      obtain ⟨i,b,hb,y,hy,rfl⟩ := as_cell hq hz
      exact (eq i b hb y hy).mpr hz
  · rintro rfl i hi
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    refine ⟨_,natZ_in_omega (flipRow k n),(switch_iff _ _).mpr rfl,fun b hb z _ => ?_⟩
    rw [contains_iff m hd hb,contains_iff m hd hb,act_cell hp]

theorem graph_in (m : ModelsZF M) (hd : δ.toZFSet ∈ M) (k : ℕ) :
    graphOn (levy δ) (act k) ∈ M := by
  let v : Fin 5 → Z := ![omegaZ,δ.toZFSet,natZ (2*k),rowGraph k,levy δ]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact m.omega_mem
    · exact hd
    · exact natZ_mem m _
    · exact rowGraph_in m _
    · exact levy_in m hd
  have ep : Expressible (fun V (w : Option (Fin 5) → Z) =>
      ∃ p ∈ w (some 4), ∃ q ∈ w (some 4), w none = P₂ p q ∧
        Action V (w (some 0)) (w (some 1)) (w (some 2)) (w (some 3)) p q) := by
    unfold Action Switch Contains
    firstOrder
  let A := prod (levy δ) (levy δ)
  have eq : graphOn (levy δ) (act k) = A.sep (fun z => ∃ p ∈ levy δ, ∃ q ∈ levy δ,
      z = P₂ p q ∧ Action M omegaZ δ.toZFSet (natZ (2*k)) (rowGraph k) p q) := by
    ext z
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_graphOn.mp h
      have hq := act_valid (levy_mem.mp hp) k
      have kq := levy_mem.mpr hq
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hp,kq⟩,p,hp,_,kq,rfl,
        (action_iff m hd (levy_mem.mp hp) hq k).mpr rfl⟩
    · intro h
      obtain ⟨p,hp,q,hq,rfl,k'⟩ := (mem_sep.mp h).2
      exact pair_graphOn.mpr ⟨hp,((action_iff m hd (levy_mem.mp hp) (levy_mem.mp hq) k).mp k').symm⟩
  rw [eq]
  exact ep.sep m (m.product (levy_in m hd) (levy_in m hd)) v hv

theorem empty_valid (δ : Ord) : LevyCondition δ ∅ :=
  ⟨⟨[],by simp⟩,fun _ _ _ h => False.elim (notMem_empty _ h),
    fun _ h => False.elim (notMem_empty _ h)⟩

theorem permutes (δ : Ord) (k : ℕ) :
    Iteration.Permutes (levy δ) (reverse (levy δ)) {∅} (graphOn (levy δ) (act k)) := by
  have into (p) (hp : p ∈ levy δ) : act k p ∈ levy δ := levy_mem.mpr (act_valid (levy_mem.mp hp) k)
  constructor
  · constructor
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_graphOn.mp hz
      exact pair_mem_prod.mpr ⟨hp,into _ hp⟩
    · intro p hp
      exact ⟨_,pair_graphOn.mpr ⟨hp,rfl⟩,fun _ h => (pair_graphOn.mp h).2⟩
  · intro p hp
    exact ⟨_,into _ hp,pair_graphOn.mpr ⟨into _ hp,(act_inv (levy_mem.mp hp) k).symm⟩⟩
  · intro p hp q hq _ _ e g
    have eq := (pair_graphOn.mp e).2.symm.trans (pair_graphOn.mp g).2
    rw [← act_inv (levy_mem.mp hp) k,eq,act_inv (levy_mem.mp hq)]
  · intro p hp q hq u hu v hv e g
    rw [reverse_mem,reverse_mem,and_iff_right hp,and_iff_right hq,
      and_iff_right hu,and_iff_right hv,(pair_graphOn.mp e).2,(pair_graphOn.mp g).2]
    exact ⟨act_mono,fun h => by
      simpa only [act_inv (levy_mem.mp hp),act_inv (levy_mem.mp hq)] using act_mono (k := k) h⟩
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact pair_graphOn.mpr ⟨levy_mem.mpr (empty_valid δ),ZFSet.ext (fun z => by simp [act_mem])⟩

end
end UniversalDet.Search.Code.Collapse
