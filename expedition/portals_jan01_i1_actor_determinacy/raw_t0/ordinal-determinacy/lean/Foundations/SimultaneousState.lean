import Foundations.SimultaneousAppend

/-! A position records a sample, a set of frozen supports, and
the permanent assignment of tasks to countably many slots. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def rowTest (W I o F a : Z) :=
  (∀ t ∈ F, ∃ i ∈ I, ∃ x ∈ W, t = pair i x) ∧
  (∀ i ∈ I, ∀ y ∈ W, pair i y ∈ F → y ∈ a) ∧ UniqueValues F ∧
  (∃ n ∈ o, ∀ i ∈ o, ∀ j ∈ o, ∀ y ∈ W,
    ∀ z ∈ I, z = pair i j → pair z y ∈ F → i ∈ n) ∧
  ∀ y ∈ a, ∃ i ∈ I, pair i y ∈ F

theorem row_code (w i o f a : ι) :
    Expressible (fun _ v => rowTest (v w) (v i) (v o) (v f) (v a)) := by
  unfold rowTest
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (Search.Code.Collapse.unique_expressible _)
  firstOrder

theorem row_iff : rowTest W slots omegaZ F a ↔ Rows W a F := by
  constructor
  · rintro ⟨r,t,u,⟨n,h,k⟩,z⟩
    exact ⟨fun _ i => mem_prod.mpr (r _ i),t,u,
      ⟨_,h,fun _ i _ j _ y => k _ i _ j _ y _ (pair_mem_prod.mpr ⟨i,j⟩) rfl⟩,z⟩
  rintro ⟨r,t,u,⟨n,h,k⟩,z⟩
  refine ⟨fun _ i => mem_prod.mp (r i),t,u,⟨_,h,?_⟩,z⟩
  rintro i hi j hj y hy _ _ rfl
  exact k _ hi _ hj _ hy

abbrev ledgers (M W : Z) := (prod slots W).powerset ∩ M
abbrev state (a X F : Z) := pair a (pair X F)

def positions (M W S T : Z) :=
  (prod T (prod S (ledgers M W))).sep fun p => ∃ a ∈ T, ∃ X ∈ S, ∃ F ∈ ledgers M W,
    ∃ y ∈ M, p = pair a y ∧ y = pair X F ∧ X ∈ a ∧ rowTest W slots omegaZ F a

theorem ledgers_mem (m : ModelsZF M) (hw : W ∈ M) : ledgers M W ∈ M :=
  m.power _ (m.product (m.product m.omega_mem m.omega_mem) hw)

theorem positions_mem (m : ModelsZF M) (hw : W ∈ M) (hs : S ∈ M) (ht : T ∈ M) :
    positions M W S T ∈ M := by
  have i := m.product m.omega_mem m.omega_mem
  have g := ledgers_mem m hw
  have c : Expressible (fun V (v : Option (Fin 6) → Z) =>
    ∃ a ∈ v (some 0), ∃ X ∈ v (some 1), ∃ F ∈ v (some 2),
      ∃ y ∈ V, v none = pair a y ∧ y = pair X F ∧ X ∈ a ∧
        rowTest (v (some 3)) (v (some 4)) (v (some 5)) F a) := by
    iterate 3 apply Expressible.bounded
    apply Expressible.bound
    iterate 3 apply Expressible.conj (by firstOrder)
    apply row_code
  exact c.sep m (m.product ht (m.product hs g)) ![T,S,ledgers M W,W,slots,omegaZ] (by
    intro j; fin_cases j; exact ht; exact hs; exact g; exact hw; exact i; exact m.omega_mem)

theorem decode (h : p ∈ positions M W S T) :
    ∃ a ∈ T, ∃ X ∈ S, ∃ F ∈ M, p = state a X F ∧ X ∈ a ∧ Rows W a F := by
  obtain ⟨a,ha,X,hx,F,hf,_,_,rfl,rfl,i,j⟩ := (mem_sep.mp h).2
  exact ⟨_,ha,_,hx,_,(mem_inter.mp hf).2,rfl,i,row_iff.mp j⟩

theorem encode (m : ModelsZF M) (hs : S ∈ M) (ha : a ∈ T) (x : X ∈ S)
    (e : X ∈ a) (hf : F ∈ M) (r : Rows W a F) : state a X F ∈ positions M W S T := by
  have l := mem_inter.mpr ⟨mem_powerset.mpr r.entries,hf⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha,pair_mem_prod.mpr ⟨x,l⟩⟩,_,ha,_,x,_,l,
    _,m.ordered (m.trans _ hs x) hf,rfl,rfl,e,row_iff.mpr r⟩

theorem state_inj (h : state a X F = state b Y G) : a = b ∧ X = Y ∧ F = G :=
  ⟨(pair_inj.mp h).1,pair_inj.mp (pair_inj.mp h).2⟩

end
end UniversalDet.Foundations.Simultaneous
