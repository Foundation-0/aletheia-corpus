import Foundations.TestTransfer

/-! A bounded test for approximation. Quantifying over subsets of a
single set B permits elementarity to move the test. -/
namespace UniversalDet.Stronger.Transfer
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Foundations Foundations.Berkeley
open Foundations.Transfer
variable {M W J L D V K B A X Y F Q R : Z} {κ δ η α β θ ζ : Ord} {i : Z → Z}

def Detect (M K B F Q : Z) :=
  ∀ A ∈ M, A ⊆ B → Agrees K B F Q A → A ∈ Q

def Local (M D : Z) (δ : Ord) (B : Z) :=
  let K := rankIn D δ
  Detect M K B ((prod K B).powerset ∩ D) (B.powerset ∩ D)

theorem detect_code : Expressible (fun M (v : Fin 4 → Z) =>
    Detect M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Detect Agrees
  firstOrder

theorem restricted_test (d : ModelsZF D) (hd : δ.toZFSet ∈ D) (hb : B ∈ D)
    (le : A ⊆ B) (test : Test D δ B A) (hs : X ∈ D)
    (small : Approx.SmallIn D δ X) : A ∩ X ∈ D := by
  obtain ⟨β,lt,t,ht,r⟩ := small
  let R := rankIn D β
  have hr : R ∈ D := d.rank_mem (d.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  let Y := R.sep fun x => ∃ y ∈ B, pair x y ∈ t
  have hy : Y ∈ D := by
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1)) := by firstOrder
    exact e.sep d hr ![B,t] (by intro j; fin_cases j; exact hb; exact ht)
  have yk : Y ∈ rankIn D δ := rankIn_iff.mpr
    ⟨hy,((rank_mono (show Y ⊆ R from sep_subset)).trans (rankIn_le D β)).trans_lt lt⟩
  let f := prod Y B ∩ t
  have hf := d.intersection (d.product hy hb) ht
  have fn : IsFunc Y B f := by
    refine ⟨fun _ h => (mem_inter.mp h).1,?_⟩
    intro x hx
    obtain ⟨u,y,k,e⟩ := mem_sep.mp hx
    exact ⟨_,mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hx,k⟩,e⟩,fun _ q =>
      (r.1.2 x u).unique (mem_inter.mp q).2 e⟩
  have bound : f ⊆ prod (rankIn D δ) B := by
    intro p hp
    obtain ⟨x,hx,y,b,rfl⟩ := mem_prod.mp (fn.1 hp)
    exact pair_mem_prod.mpr ⟨rankIn_trans d.trans δ _ yk hx,b⟩
  obtain ⟨S,p,w⟩ := test Y yk f (mem_inter.mpr ⟨mem_powerset.mpr bound,hf⟩) fn
  have b := mem_powerset.mp (mem_inter.mp p).1
  have e : A ∩ X = S ∩ X := by
    ext y
    rw [mem_inter,mem_inter]
    apply and_congr_left
    intro hx
    by_cases yb : y ∈ B
    · obtain ⟨x,u,a⟩ := r.2 _ hx
      have hxy : x ∈ Y := mem_sep.mpr ⟨u,y,yb,a⟩
      exact (w x hxy y yb (mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hxy,yb⟩,a⟩)).symm
    exact iff_of_false (fun h => yb (le h)) (fun h => yb (b h))
  rw [e]
  exact d.intersection (mem_inter.mp p).2 hs

theorem detect (d : ModelsZF D) (m : M ⊆ W) (hd : δ.toZFSet ∈ D)
    (hb : B ∈ D) (ap : Approx.Property W D δ) : Local M D δ B := by
  intro A ha ab t
  exact mem_inter.mpr ⟨mem_powerset.mpr ab,
    ap A (m ha) (fun _ k => d.trans _ hb (ab k)) (fun _ => restricted_test d hd hb ab t)⟩

theorem move (m : ModelsZF M) (u : Image M) (j : ModelsZF J)
    (v : Image J) (l : ModelsZF v.target) (eq : v.map = u.map) (sub : J ⊆ M)
    (hd : δ.toZFSet ∈ J) (hb : B ∈ J) (h : Local M J δ B) :
    Local u.target v.target (v.map δ.toZFSet).rank (v.map B) := by
  let K := rankIn J δ
  have hk := j.rank_mem hd
  have hp := j.product hk hb
  have hf := j.power _ hp
  have hq := j.power _ hb
  let w := ![K,B,(prod K B).powerset ∩ J,B.powerset ∩ J]
  have hw : InModel M w := by
    intro a; fin_cases a; exact sub hk; exact sub hb; exact sub hf; exact sub hq
  have t : Detect u.target (v.map K) (v.map B) (v.map ((prod K B).powerset ∩ J))
      (v.map (B.powerset ∩ J)) := by
    rw [eq]
    exact (detect_code.transfer u.elem m.trans u.trans w hw).mp h
  rw [Persist.map_power j v hp,Persist.map_power j v hb,product_map v.elem j l hk hb] at t
  unfold K at t
  rw [map_rankIn v.elem j l.trans hd] at t
  exact t

end
end UniversalDet.Stronger.Transfer
