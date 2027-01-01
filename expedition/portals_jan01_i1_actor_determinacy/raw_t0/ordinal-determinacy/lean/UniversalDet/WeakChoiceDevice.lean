import UniversalDet.WeakSafety
import UniversalDet.CompanionRestrict

/-!
# Fix a referee by one use of Choice in the outer universe

The referee selects an answer for each nonempty request. Its compiled
table is on actual finite positions and current states in K. A request
is identified by its members, not by a name or an external enumeration.
-/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Companion Iteration
variable {D K X Q B L F Y H : Z}

/-- Connections to a graph of ordered pairs of ordered pairs. -/
def Answers (K T p r s x : Z) := ∃ a ∈ K, ∃ b ∈ K,
  a = pair p r ∧ b = pair s x ∧ pair a b ∈ T

structure Device (K : Z) (w : Program D X) where
  table : Z
  internal : table ∈ K
  pick : List (Letter X) → Letter w.state → Letter w.state × Letter X
  allowed : ∀ l r, pair (pick l r).1.val (pick l r).2.val ∈ w.ask l r
  exact_answer : ∀ l r s x, Answers K table (posZ l) r.val s x ↔
    (pick l r).1.val = s ∧ (pick l r).2.val = x

namespace Device
def tableOf (L B Y H F K : Z) :=
  filterPairs (prod (prod L B) Y) fun a b => ∃ Q ∈ K,
    (∀ z ∈ Q, z ∈ Y) ∧ (∀ z ∈ Y, z ∈ Q ↔ pair a z ∈ H) ∧ pair Q b ∈ F

theorem table_mem (m : ModelsZF K) (hl : L ∈ K) (hb : B ∈ K) (hy : Y ∈ K)
    (hh : H ∈ K) (hf : F ∈ K) : tableOf L B Y H F K ∈ K := by
  let k := fun j : Fin 3 => some (some (some j))
  have p : Expressible (fun M (v : Option (Option (Option (Fin 3))) → Z) =>
      ∃ Q ∈ M, (∀ z ∈ Q, z ∈ v (k 0)) ∧
        (∀ z ∈ v (k 0), z ∈ Q ↔ pair (v (some none)) z ∈ v (k 1)) ∧
          pair Q (v none) ∈ v (k 2)) := by firstOrder
  obtain ⟨φ,hφ⟩ := p
  have hv : InModel K ![Y,H,F] := by intro i; fin_cases i; exact hy; exact hh; exact hf
  have b := m.product (m.product hl hb) hy
  apply m.filter b _ _ hv φ
  intro x hx y hy' z hz
  exact hφ _ m.trans _ _ (((hv.cons (m.trans _ b hz)).cons hx).cons hy')

variable (w : Program D X)

theorem ask_mem (m : ModelsZF K) (sub : D ⊆ K) (hx : X ∈ K)
    (l : List (Letter X)) (r : Letter w.state) : w.ask l r ∈ K := by
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact h.sep m (m.product (sub w.states) hx) ![pair (posZ l) r.val,w.rule]
    (by
      intro i; fin_cases i
      · exact m.ordered (posZ_internal m hx l) (m.trans _ (sub w.states) r.property)
      · exact sub w.instructions)

theorem select (m : ModelsZFC K) (sub : D ⊆ K) (hx : X ∈ K) :
    ∃ F ∈ K, UniqueValues F ∧ ∀ l r, ∃ z ∈ w.ask l r, pair (w.ask l r) z ∈ F := by
  let Y := prod w.state X
  let P := Y.powerset ∩ K
  let T := P.sep fun A => A.Nonempty
  have p : P ∈ K := m.1.power _ (m.1.product (sub w.states) hx)
  have code : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ z ∈ v none, z ∈ v none) := by firstOrder
  have t : T ∈ K := by
    have eq : T = P.sep (fun A => ∃ z ∈ A, z ∈ A) := by
      ext z
      simp only [T,mem_sep,ZFSet.Nonempty,Set.Nonempty,and_self]
      rfl
    rw [eq]
    exact code.sep m.1 p ![X] (by intro i; fin_cases i; exact hx)
  obtain ⟨F,hf,f,g⟩ := m.2 T t (fun _ a => (mem_sep.mp a).2)
  refine ⟨F,hf,isFunc_unique f,?_⟩
  intro l r
  have h : w.ask l r ∈ T :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (by unfold Program.ask request Y; exact sep_subset),
      ask_mem w m.1 sub hx l r⟩,w.total l r⟩
  obtain ⟨z,hz,_⟩ := f.2 _ h
  exact ⟨z,g _ h _ hz,hz⟩

theorem exists_device (m : ModelsZFC K) (sub : D ⊆ K) (hx : X ∈ K) :
    _root_.Nonempty (Device K w) := by
  obtain ⟨F,hf,u,g⟩ := select w m sub hx
  have b := sub w.states
  have y := m.1.product b hx
  have r := sub w.instructions
  have picks (l : List (Letter X)) (a : Letter w.state) :
      ∃ z : Letter w.state × Letter X, pair z.1.val z.2.val ∈ w.ask l a ∧
        pair (w.ask l a) (pair z.1.val z.2.val) ∈ F := by
    obtain ⟨z,hz,fz⟩ := g l a
    obtain ⟨d,rfl,_⟩ := w.decode hz
    exact ⟨d,hz,fz⟩
  choose pick hpick using picks
  refine ⟨⟨_,table_mem m.1 (positions_in m.1 hx) b y r hf,pick,
    fun l a => (hpick l a).1,?_⟩⟩
  intro l a s x
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h⟩
    obtain ⟨_,U,_,t,e,hU⟩ := pair_filterPairs.mp h
    have eq : U = w.ask l a := by
      ext z
      unfold Program.ask request
      rw [mem_sep]
      exact ⟨fun h => ⟨t _ h,(e _ (t _ h)).mp h⟩,fun h => (e _ h.1).mpr h.2⟩
    subst U
    exact pair_inj.mp (u (hpick l a).2 hU)
  · rintro ⟨rfl,rfl⟩
    have l' := pair_mem_prod.mpr ⟨position m.1 hx l,a.property⟩
    have x' := pair_mem_prod.mpr ⟨(pick l a).1.property,(pick l a).2.property⟩
    refine ⟨_,m.1.trans _ (m.1.product (positions_in m.1 hx) b) l',_,
      m.1.trans _ y x',rfl,rfl,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l',x'⟩,
        _,ask_mem w m.1 sub hx l a,?_,?_,(hpick l a).2⟩⟩
    · intro z h
      unfold Program.ask request at h
      exact (mem_sep.mp h).1
    · intro z hz
      unfold Program.ask request
      rw [mem_sep,and_iff_right hz]

end Device
end
end UniversalDet.Weak
