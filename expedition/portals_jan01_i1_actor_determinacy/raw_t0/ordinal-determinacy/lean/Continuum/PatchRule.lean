import Continuum.Slice
namespace CanonicalContinuum.Matrix
open ZFSet UniversalDet UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M A L U V B C X Y Z' D E F H J i j k x y z : Z}
variable {K R S t u W : Z}

variable {a b d : Z → Z → Prop}

def chooseRule (a b d : Z → Z → Prop) (i x : Z) :=
  (a i x ∧ b i x) ∨ (¬ a i x ∧ d i x)

theorem choose_yes (p : a i x) : chooseRule a b d i x ↔ b i x := by
  simp only [chooseRule,p,true_and,not_true_eq_false,false_and,or_false]

theorem choose_no (p : ¬ a i x) : chooseRule a b d i x ↔ d i x := by
  simp only [chooseRule,p,false_and,not_false_eq_true,true_and,false_or]

theorem Policy.branch (f : Frame M A L) (h : Policy M A L a)
    (k : Policy M A L b) (m : Policy M A L d) : Policy M A L (chooseRule a b d) := by
  obtain ⟨X,hx,p⟩ := h.internal
  obtain ⟨Y,hy,q⟩ := k.internal
  obtain ⟨Z',hz,r⟩ := m.internal
  constructor
  · refine ⟨(X ∩ Y) ∪ (Z' \ X),f.model.un (f.model.intersection hx hy) (f.model.difference hz hx),?_⟩
    intro i hi x t
    rw [mem_union,mem_inter,mem_sdiff,p _ hi _ t,q _ hi _ t,r _ hi _ t]
    exact or_congr Iff.rfl and_comm
  intro i hi x t y u w
  unfold chooseRule
  rw [h.local_rule _ hi _ t _ u w,k.local_rule _ hi _ t _ u w,m.local_rule _ hi _ t _ u w]

theorem cellPolicy (f : Frame M A L) (h : K ∈ M) :
    Policy M A L (fun i _ => i ∈ K) :=
  ⟨⟨_,f.model.product h f.matrices,fun _ _ _ u => pair_mem_prod.trans (and_iff_left u)⟩,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem pastPolicy (f : Frame M A L) (h : H ∈ M) (s : H ⊆ A) (m : t ∈ M) :
    Policy M A L (fun i x => Past L H i x t) := by
  have p : InModel M ![L,H,t] := by intro n; fin_cases n; exact f.order; exact h; exact m
  have c : Expressible (fun _ (w : Option (Option (Option (Fin 3))) → Z) =>
      Past (w (some (some (some 0)))) (w (some (some (some 1)))) (w (some none))
        (w none) (w (some (some (some 2))))) := by
    unfold Past relates
    firstOrder
  apply Policy.make f p c (fun _ _ _ _ _ _ => Iff.rfl)
  intro i _ x _ y _ v
  exact ⟨fun a j k l => (v j (s k) l).symm.trans (a _ k l),
    fun a j k l => (v j (s k) l).trans (a _ k l)⟩

/-- Keep old equations and set lost free bits to zero. -/
def fallback (L U B : Z) :=
  chooseRule (fun i _ => i ∈ U) (fun i _ => i ∈ (∅ : Z)) (bit L U B)

theorem Split.fallback_policy (b : Split M A L U B) : Policy M A L (fallback L U B) :=
  (cellPolicy b.frame b.free).branch b.frame (cellPolicy b.frame b.frame.model.empty) b.policy

def patch (L U B K V R S t u : Z) :=
  chooseRule (fun i _ => i ∈ K) (bit L U B)
    (chooseRule (fun i x => Past L (U ∩ K) i x t) (bit L V R)
      (chooseRule (fun i x => Past L (U ∩ K) i x u) (bit L V S) (fallback L U B)))

theorem patch_policy (b : Split M A L U B) (r : Split M A L V R) (s : Split M A L V S)
    (k : K ∈ M) (ht : t ∈ M) (hu : u ∈ M) : Policy M A L (patch L U B K V R S t u) := by
  have f := b.frame
  have h := f.model.intersection b.free k
  have sub : U ∩ K ⊆ A := fun _ w => b.cells (mem_inter.mp w).1
  exact (cellPolicy f k).branch f b.policy ((pastPolicy f h sub ht).branch f r.policy
    ((pastPolicy f h sub hu).branch f s.policy b.fallback_policy))

/-- A point lies in the common region when the assignments coincide on
every free predecessor. No global agreement at unrelated cells is needed. -/
def Overlap (A L U K t u R S : Z) :=
  ∀ i ∈ A, i ∉ K → Past L (U ∩ K) i t u →
    ∀ y ∈ R, ∃ z ∈ S, Earlier A L i y z ∧ (i ∈ y ↔ i ∈ z)

theorem overlap_bits (r : Split M A L V R) (s : Split M A L V S)
    (o : Overlap A L U K t u R S) (hi : i ∈ A) (k : i ∉ K) (v : i ∉ V)
    (hx : x ∈ space M A) (a : Past L (U ∩ K) i x t) (b : Past L (U ∩ K) i x u) :
    bit L V R i x ↔ bit L V S i x := by
  obtain ⟨y,hy,c⟩ := r.total x hx
  obtain ⟨z,hz,e,w⟩ := o i hi k (fun j jh l => (a j jh l).symm.trans (b j jh l)) y hy
  exact (r.agrees hi v hy (fun j jh _ => c j jh)).trans (w.trans (s.agrees hi v hz
    (fun j jh l => (c j jh).trans (e j (r.cells jh) l))).symm)


end
end CanonicalContinuum.Matrix
