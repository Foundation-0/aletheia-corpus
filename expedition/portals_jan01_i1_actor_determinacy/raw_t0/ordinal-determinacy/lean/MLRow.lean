import MLFlip

/-! Rebuild a normalized row from all the decisions for a transported
    graph name. The raw name need not lie below the reservoir bound. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Row
variable {M P R g p x y t A U N L F X : Z} {γ δ : Ord} {α : Type}

def Shift (M P R A L p x y : Z) :=
  ∃ N ∈ M, ∃ B ∈ M, Depicts M L N ∧ Trace Rename M A N B ∧ Hit M P R B p x y

theorem shift_code (p r a l s x y : α) :
    Expressible (fun W v => Shift W (v p) (v r) (v a) (v l) (v s) (v x) (v y)) := by
  unfold Shift
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · apply depicts_code
  apply Expressible.conj
  · apply trace_code rename_code
  apply hit_code

def Select (M P R A L w : Z) :=
  ∃ p ∈ M, ∃ z ∈ M, w = pair p z ∧ ∃ x ∈ M, ∃ y ∈ M, z = pair x y ∧ Shift M P R A L p x y

theorem select_code (p r a l w : α) :
    Expressible (fun W v => Select W (v p) (v r) (v a) (v l) (v w)) := by
  unfold Select
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply shift_code

def rolled (M P R K D U A L : Z) := (space P K D U).sep (Select M P R A L)

def Rolls (M P R K D U A L F : Z) :=
  ∀ w ∈ M, w ∈ F ↔ w ∈ space P K D U ∧ Select M P R A L w

theorem rolls_code (p r k d u a l f : α) :
    Expressible (fun W v => Rolls W (v p) (v r) (v k) (v d) (v u) (v a) (v l) (v f)) := by
  unfold Rolls
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · apply space_code
  apply select_code

theorem roll_mem (c : Context M P R γ δ) (hu : U ∈ M) (ha : A ∈ M) (hl : L ∈ M) :
    rolled M P R γ.toZFSet δ.toZFSet U A L ∈ M :=
  (select_code (some 0) (some 1) (some 2) (some 3) none).sep c.base.model (space_mem c hu)
    ![P,R,A,L] (by intro i; fin_cases i; exact c.base.order.conditions; exact c.base.order.order
                   exact ha; exact hl)

theorem rolls_iff (c : Context M P R γ δ) (hu : U ∈ M) (hf : F ∈ M) :
    Rolls M P R γ.toZFSet δ.toZFSet U A L F ↔
      F = rolled M P R γ.toZFSet δ.toZFSet U A L := by
  constructor
  · intro h
    ext w
    rw [rolled,mem_sep]
    exact ⟨fun z => (h _ (c.base.model.trans _ hf z)).mp z,
      fun z => (h _ (c.base.model.trans _ (space_mem c hu) z.1)).mpr z⟩
  rintro rfl _ _
  exact mem_sep

theorem linked (b : Base M P R) (hA : A ⊆ prod P P)
    (hn : N ∈ M) (hl : L ∈ M) (dep : Depicts M L N) (d : Typed P X U L)
    (ha : A ∈ M) (hg : p ∈ g) :
    Holds (extension M g) (.link 0 1 2) (val g ∘ ![check p x,y,act A N]) ↔
      Active L (Iteration.pull P A g) x (val g y) := by
  have k := ((act_recursive b.model ha).total hn).1
  have eq : val g ∘ ![check p x,y,act A N] = ![x,val g y,val g (act A N)] := by
    funext i; fin_cases i; exact val_check hg _; rfl; rfl
  rw [eq,← dep.link b.model hl hn d,← val_act hA]
  exact Form.sat_link (b.transitive g) _ _ 0 1 2 ((eval_extension _ _ _).mpr ⟨_,k,rfl⟩)

variable (c : Context M P R γ δ) (hu : U ∈ M) (f : Flip M P R A) (hl : L ∈ M)
  (d : Typed P (slot γ δ) U L)
include c f hl d

theorem shift_iff (hp : p ∈ P) (hx : x ∈ M) (hy : y ∈ M) :
    Shift M P R A L p x y ↔
    ∀ h, Generic M P R h → p ∈ h → Active L (Iteration.pull P A h) x (val h y) := by
  have b := c.base
  have m := b.model
  have a := b.point hp
  have k := check_mem m a hx
  have w := act_recursive m f.inside
  have e (N : Z) (n : N ∈ M) (dep : Depicts M L N) :
      forces M P R p (.link 0 1 2) ![check p x,y,act A N] ↔
      ∀ h, Generic M P R h → p ∈ h → Active L (Iteration.pull P A h) x (val h y) := by
    have v : InModel M ![check p x,y,act A N] := by
      intro i; fin_cases i; exact k; exact hy; exact (w.total n).1
    rw [b.semantics c.count hp _ _ v]
    exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun h =>
      linked b f.bound n hl dep d f.inside h
  constructor
  · rintro ⟨N,n,B,u,dep,r,z,hz,t,q⟩
    rw [(w.iff n u).mp r,(check_iff m a hx hz).mp t] at q
    exact (e N n dep).mp q
  intro j
  obtain ⟨N,n,dep⟩ := d.name m hl
  have z := (w.total n).1
  exact ⟨N,n,_,z,dep,(w.iff n z).mpr rfl,_,k,(check_iff m a hx k).mpr rfl,(e N n dep).mpr j⟩

include hu
local notation "𝓡" => rolled M P R γ.toZFSet δ.toZFSet U A L

theorem triple_roll : Row.triple p x y ∈ 𝓡 ↔ p ∈ P ∧ x ∈ slot γ δ ∧ y ∈ U ∧
    ∀ h, Generic M P R h → p ∈ h → Active L (Iteration.pull P A h) x (val h y) := by
  have m := c.base.model
  rw [rolled,mem_sep]
  constructor
  · rintro ⟨r,s,_,z,_,e,a,ha,u,hb,l,w⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    obtain ⟨hp,j⟩ := pair_mem_prod.mp r
    obtain ⟨hx,hy⟩ := pair_mem_prod.mp j
    exact ⟨hp,hx,hy,(shift_iff c f hl d hp ha hb).mp w⟩
  rintro ⟨hp,hx,hy,w⟩
  have a := m.trans _ (m.product c.row c.high) hx
  have u := m.trans _ hu hy
  exact ⟨pair_mem_prod.mpr ⟨hp,pair_mem_prod.mpr ⟨hx,hy⟩⟩,p,c.base.point hp,_,
    m.ordered a u,rfl,x,a,y,u,rfl,(shift_iff c f hl d hp a u).mpr w⟩

#print axioms triple_roll
end
end UniversalDet.MitchellChoice.Relabel
