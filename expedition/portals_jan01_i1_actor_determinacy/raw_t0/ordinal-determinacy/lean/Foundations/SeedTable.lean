import Foundations.SeedRelation

/-! Build the table of tests from the chart. Each row is keyed by
a support and a binary incidence relation of small rank. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}

def Row (D w Y B R E F q a : Z) :=
  ∃ z ∈ B, Stands D w Y B R E z a ∧ ∃ U ∈ D, ∃ G ∈ D, z = pair U G ∧
    ∃ A ∈ D, q = pair U A ∧ Incidence D F G A

theorem row_code (w y b r e f q a : ι) :
    Expressible (fun D v => Row D (v w) (v y) (v b) (v r) (v e) (v f) (v q) (v a)) := by
  unfold Row
  apply Expressible.bounded
  apply Expressible.conj (stands_code _ _ _ _ _ _ _)
  apply Expressible.bound
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply incidence_code

def Table (D w K Y B R E F X T : Z) :=
  ∀ q ∈ K, ∀ a ∈ X, pair q a ∈ T ↔ Row D w Y B R E F q a

theorem table_code (w k y b r e f x t : ι) :
    Expressible (fun D v =>
      Table D (v w) (v k) (v y) (v b) (v r) (v e) (v f) (v x) (v t)) := by
  unfold Table
  apply Expressible.boundedAll
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  apply row_code

theorem make_table (d : ModelsZF D) (hk : K ∈ D) (hy : Y ∈ D) (hb : B ∈ D)
    (hr : R ∈ D) (hf : F ∈ D) (hx : X ∈ D) :
    ∃ T ∈ D, Table D omegaZ K Y B R ∅ F X T := by
  let T := (prod K X).sep fun z =>
    ∃ q ∈ K, ∃ a ∈ X, z = pair q a ∧ Row D omegaZ Y B R ∅ F q a
  have e : Expressible (fun W (v : Option (Fin 8) → Z) =>
      ∃ q ∈ v (some 1), ∃ a ∈ v (some 7), v none = pair q a ∧
        Row W (v (some 0)) (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5))
          (v (some 6)) q a) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply row_code
  have ht : T ∈ D := e.sep d (d.product hk hx) ![omegaZ,K,Y,B,R,∅,F,X] (by
    intro j; fin_cases j; exact d.omega_mem; exact hk; exact hy; exact hb; exact hr; exact d.empty
    exact hf; exact hx)
  refine ⟨_,ht,?_⟩
  intro q hq a ha
  constructor
  · intro u
    obtain ⟨_,_,_,_,l,w⟩ := (mem_sep.mp u).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp l
    exact w
  exact fun u => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hq,ha⟩,_,hq,_,ha,rfl,u⟩

theorem Table.move (d : ModelsZF D) (v : ModelsZF V)
    (e : Elementary (fun _ => False) D V i) (sm : SmallColumns D V (rankIn V κ) i)
    (sc : SupercompactIn V κ) (hy : Y ∈ D) (hb : B ∈ D) (hr : R ∈ D)
    (hf : F ∈ D) (hx : X ∈ D) (ht : T ∈ D)
    (a : Table D omegaZ (rankIn V κ) Y B R ∅ F X T) :
    Table V omegaZ (rankIn V κ) (i Y) (i B) (i R) ∅ (i F) (i X) (i T) := by
  have hk := v.rank_mem sc.2.1.1
  have q := sm _ hk (fun _ k => k)
  have ho : omegaZ ⊆ rankIn V κ :=
    fun _ k => rankIn_iff.mpr ⟨v.trans _ v.omega_mem k,
      (rank_lt_of_mem k).trans ((Ordinal.rank_toZFSet _).trans_lt sc.1)⟩
  have u : InModel D ![omegaZ,rankIn V κ,Y,B,R,∅,F,X,T] := by
    intro j; fin_cases j; exact d.omega_mem; exact q.1; exact hy; exact hb; exact hr; exact d.empty
    exact hf; exact hx; exact ht
  have t := ((table_code (0 : Fin 9) 1 2 3 4 5 6 7 8).transfer e d.trans v.trans _ u).mp a
  change Table V (i omegaZ) (i (rankIn V κ)) (i Y) (i B) (i R) (i ∅) (i F) (i X) (i T) at t
  rwa [(sm _ v.omega_mem ho).2,q.2,(sm _ v.empty (fun _ k => (notMem_empty _ k).elim)).2] at t

end
end UniversalDet.Foundations.Extender
