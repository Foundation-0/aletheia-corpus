import V3Invariant.Rows
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
namespace Ramsey
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

theorem run (m : ModelsZFC M) (k : K ∈ M) (u : U ∈ M) (f : F ∈ M) :
    ∃ G : ℕ → Z, seqZ G ∈ M ∧ G 0 = F ∧ ∀ n, G (n+1) = reduce M K U (G n) := by
  let B := insert F (TA.powers M (TA.powers M K))
  have b : B ∈ M := m.1.adjoin f (m.1.power _ (m.1.power _ k))
  have h := reduce_fn m.1 k u
  have r := graph_mem m.1 b h
  have a : F ∈ B := mem_insert _ _
  obtain ⟨g,p,t,v⟩ := dc_zfc m B b _ r (by
    intro x y
    exact ⟨reduce M K U x,mem_insert_of_mem _ (TA.mem_powers.mpr
      ⟨h.val (m.1.trans _ b y),sep_subset⟩),pair_graphOn.mpr ⟨y,rfl⟩⟩) ⟨F,a⟩
  exact ⟨fun n=>(g n).val,p,congrArg Subtype.val t,fun n=>(pair_graphOn.mp (v n)).2⟩

theorem simultaneous (m : ModelsZFC M) (k : Application.Inaccessible M κ)
    (u : OrdNormal M Λ U) (f : F ∈ M) :
    ∃ H ∈ U, ∃ G : ℕ → Z, seqZ G ∈ M ∧ G 0 = F ∧
      (∀ n, G (n+1) = reduce M Λ U (G n)) ∧
      ∀ n, ∀ i ∈ H, ∃ b ∈ i, i ∈ diagonal M Λ U (G n) := by
  obtain ⟨G,p,t,v⟩ := run m k.cardinal.1 u.internal f
  let q := fun x=>diagonal M Λ U (ev (seqZ G) x)
  have z := m.1
  have e : Fn M q := (diagonal_fn z k.cardinal.1 u.internal).use (by model)
  have w : IsFunc omegaZ M (seqZ G) := by
    have a : ∀ i, G i ∈ M := by
      intro i
      exact snd_in z.trans (z.trans _ p ((seqZ_apply G i _).mpr rfl))
    exact play_isFunc (fun i=>⟨G i,a i⟩ : Play (Letter M))
  obtain ⟨A,h,y⟩ := u.complete_below z (isOrdinal_toZFSet κ) _
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr k.uncountable) _ (graph_mem z z.omega_mem e)
    (graph_fn fun _ i=>diagonal_mem z k u (value w i))
  have o := u.tails _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.omega0_pos.trans k.uncountable))
  refine ⟨_,u.inter _ o _ h,G,p,t,v,?_⟩
  intro n i b
  obtain ⟨a,c⟩ := mem_inter.mp b
  have s := y _ (natZ_in_omega n) _ (pair_graphOn.mpr ⟨natZ_in_omega n,rfl⟩) c
  change i ∈ diagonal M Λ U (ev (seqZ G) (natZ n)) at s
  rw [ev_eq (isFunc_unique w) ((seqZ_apply G n _).mpr rfl)] at s
  exact ⟨_,(mem_sep.mp a).2,s⟩

/-- A finite set of the indicated size, independent of either model. -/
def Arity (n : ℕ) (X : Z) := ∃ s : Finset Z, s.card = n ∧ ∀ x : Z, x ∈ X ↔ x ∈ s

theorem Arity.finite (h : Arity n X) : UniversalDet.Search.Code.Collapse.finite X := by
  obtain ⟨s,_,t⟩ := h
  exact ⟨s.toList,fun _=>(t _).trans Finset.mem_toList.symm⟩

theorem arity_iff : UniversalDet.Search.Code.Collapse.finite X ↔ ∃ n, Arity n X := by
  classical
  constructor
  · rintro ⟨s,t⟩
    exact ⟨_,s.toFinset,rfl,fun _=>(t _).trans List.mem_toFinset.symm⟩
  exact fun ⟨_,e⟩=>e.finite

theorem Arity.zero (h : Arity 0 X) : X = ∅ := by
  obtain ⟨s,r,u⟩ := h
  ext x
  simp [u x,Finset.card_eq_zero.mp r]

theorem Arity.top (h : Arity (n+1) X) (s : X ⊆ K) (o : K.IsOrdinal) :
    ∃ i ∈ X, ∀ x ∈ X, x = i ∨ x ∈ i := by
  obtain ⟨t,e,p⟩ := h
  obtain ⟨i,b,r⟩ := t.exists_max_image ZFSet.rank (Finset.card_pos.mp (by omega))
  refine ⟨_,(p _).mpr b,?_⟩
  intro x a
  rcases (o.mem (s a)).mem_trichotomous (o.mem (s ((p _).mpr b))) with j|j|j
  · exact Or.inr j
  · exact Or.inl j
  exact ((not_le_of_gt (rank_lt_of_mem j)) (r _ ((p _).mp a))).elim

theorem Arity.erase (h : Arity (n+1) X) (b : i ∈ X) : Arity n (X \ {i}) := by
  classical
  obtain ⟨t,e,p⟩ := h
  refine ⟨t.erase i,by rw [Finset.card_erase_of_mem ((p _).mp b),e]; rfl,?_⟩
  intro x
  simp [p x,and_comm]

end Ramsey
end
end V3Invariant
