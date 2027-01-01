import Ising.Shared.Criticality.BoundaryConditions.Graph
import Ising.Shared.Criticality.BoundaryConditions.Partition

/-!
# FV-ADCS, combinatorial layer: the deterministic count of coarse trifurcations

Notes L5 / N8, referee repair R2. Let `η` be a finite set of bonds, `Y` a finite set of
vertices, and `(D i, F i)`, `i ∈ X`, **cores**: the vertex sets `D i` are pairwise disjoint,
every bond of `F i` has both ends in `D i`, and `D i` is connected by the bonds of `F i`. The
core `i` is a **coarse trifurcation** of `η` when `adcsCT η Y (D i) (F i)` holds: `F i ⊆ η`,
and after removing the bonds of `F i` three points of `Y`, pairwise disconnected, are still
connected to `D i`.

* `adcs_card_tri_cluster_le`: in the cluster of a vertex `c`, the number of coarse
  trifurcations is at most `|Y ∩ cluster| - 2`;
* `adcs_card_tri_le`: the number of coarse trifurcations is at most `|Y|`.

Both are proved here from the partition lemma `AdcsPartition.adcs_card_le_of_compatible`. The
statements are free of currents and analysis.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- Connectivity in a set of bonds is an equivalence relation. -/
theorem adcsConn_equivalence (ξ : Finset (Sym2 V)) : Equivalence (adcsConn ξ) :=
  ⟨adcsConn_refl ξ, adcsConn_symm, adcsConn_trans⟩

/-- The bonds of a core are not bonds of a disjoint core: `F_j ⊆ η \ F_i` when `F_j ⊆ η`. -/
theorem adcs_core_bonds_subset_sdiff {η Fi Fj : Finset (Sym2 V)} {Di Dj : Finset V}
    (hFi : ∀ e ∈ Fi, ∀ v ∈ e, v ∈ Di) (hFj : ∀ e ∈ Fj, ∀ v ∈ e, v ∈ Dj)
    (hd : Disjoint Di Dj) (hj : Fj ⊆ η) : Fj ⊆ η \ Fi := by
  intro e he
  refine Finset.mem_sdiff.2 ⟨hj he, fun hei ↦ ?_⟩
  induction e using Sym2.ind with
  | h a b =>
    exact Finset.disjoint_left.1 hd (hFi _ hei a (Sym2.mem_mk_left a b))
      (hFj _ he a (Sym2.mem_mk_left a b))

/-- **Detour around a core.** If `y` is connected to the core `D_j` after the removal of
`F_j`, and this cannot be continued to the core `D_i` (`y` is not connected to `D_i` in
`η \ F_j`), then the connection avoids `D_i`, so `y` is connected to `D_j` in `η \ F_i`. -/
theorem adcs_connTo_other_core {η Fi Fj : Finset (Sym2 V)} {Di Dj : Finset V}
    (hFi : ∀ e ∈ Fi, ∀ v ∈ e, v ∈ Di) {y : V} (hj : adcsConnTo (η \ Fj) y Dj)
    (hn : ¬ adcsConnTo (η \ Fj) y Di) : adcsConnTo (η \ Fi) y Dj := by
  obtain ⟨z, hz, hyz⟩ := hj
  refine ⟨z, hz, ?_⟩
  have key : adcsConn ((η \ Fj) \ Fi) y z := by
    refine adcs_conn_induction (T := fun u ↦ adcsConn ((η \ Fj) \ Fi) y u) hyz
      (adcsConn_refl _ y) fun u v hu huv ↦ ?_
    have hnot : s(u, v) ∉ Fi := fun h ↦
      hn ⟨u, hFi _ h u (Sym2.mem_mk_left u v), adcsConn_mono Finset.sdiff_subset hu⟩
    exact adcsConn_trans hu (adcsConn_of_mem (Finset.mem_sdiff.2 ⟨huv, hnot⟩))
  refine adcsConn_mono (fun e he ↦ ?_) key
  rw [Finset.mem_sdiff] at he ⊢
  exact ⟨(Finset.mem_sdiff.1 he.1).1, he.2⟩

open Classical in
/-- **Trifurcation count in one cluster** (L5, per-cluster form). The coarse trifurcations
whose core is connected in `η` to the vertex `c` are at most `|{y ∈ Y | c ↔ y}| - 2` (natural
subtraction).

Proof (referee §2, L5): let `C` be the cluster of `c`, `Y_C = Y ∩ C`, and `T` the set of the
coarse trifurcations `i` with `D i` connected to `c`; then `D i ⊆ C` (`F i ⊆ η` connects
`D i`). Apply `adcs_card_le_of_compatible` to `Y_C`, `T` and `r i = adcsConn (η \ F i)`:

* three classes: the three points of `adcsTri (η \ F i) Y (D i)` are connected to `D i ⊆ C`
  in `η \ F i ⊆ η`, so they lie in `Y_C`;
* compatibility, `i ≠ j` in `T`: `F j ⊆ η \ F i` (the cores are disjoint), so `D j` lies in one
  class `b` of `r i`; likewise `D i` lies in one class `Q` of `r j`. Let `y ∈ Y_C` be outside
  `Q`. By `adcsConnTo_sdiff`, `y` is connected to `D j` in `η \ F j`; this connection does not
  visit `D i` (otherwise `y ∈ Q`), so it uses no bond of `F i` and `y ∈ b`
  (`adcs_connTo_other_core`). Representatives `p ∈ Y_C ∩ b`, `q ∈ Y_C ∩ Q` exist because
  `r j` and `r i` have three classes. -/
theorem adcs_card_tri_cluster_le {ι : Type*} (η : Finset (Sym2 V)) (Y : Finset V)
    (X : Finset ι) (D : ι → Finset V) (F : ι → Finset (Sym2 V))
    (hF : ∀ i ∈ X, ∀ e ∈ F i, ∀ v ∈ e, v ∈ D i)
    (hdisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (D i) (D j))
    (hconn : ∀ i ∈ X, ∀ y ∈ D i, ∀ z ∈ D i, adcsConn (F i) y z) (c : V) :
    #{i ∈ X | adcsCT η Y (D i) (F i) ∧ adcsConnTo η c (D i)} ≤
      #{y ∈ Y | adcsConn η c y} - 2 := by
  set T := {i ∈ X | adcsCT η Y (D i) (F i) ∧ adcsConnTo η c (D i)} with hTdef
  set Yc := {y ∈ Y | adcsConn η c y} with hYc
  have hmemT : ∀ i, i ∈ T ↔ i ∈ X ∧ adcsCT η Y (D i) (F i) ∧ adcsConnTo η c (D i) := fun i ↦ by
    rw [hTdef, Finset.mem_filter]
  -- the cores of `T` lie in the cluster of `c`
  have hF1 : ∀ i ∈ T, ∀ z ∈ D i, adcsConn η c z := by
    intro i hi z hz
    obtain ⟨hiX, hCT, z₀, hz₀, hcz₀⟩ := (hmemT i).1 hi
    exact adcsConn_trans hcz₀ (adcsConn_mono hCT.1 (hconn i hiX z₀ hz₀ z hz))
  have hF2 : ∀ i ∈ T, ∀ y, adcsConnTo (η \ F i) y (D i) → adcsConn η c y := by
    rintro i hi y ⟨z, hz, hyz⟩
    exact adcsConn_trans (hF1 i hi z hz) (adcsConn_symm (adcsConn_mono Finset.sdiff_subset hyz))
  have hF3 : ∀ i ∈ T, ∀ y, adcsConn η c y → adcsConnTo (η \ F i) y (D i) := by
    intro i hi y hy
    obtain ⟨hiX, -, z₀, hz₀, hcz₀⟩ := (hmemT i).1 hi
    exact adcsConnTo_sdiff (hF i hiX) ⟨z₀, hz₀, adcsConn_trans (adcsConn_symm hy) hcz₀⟩
  -- the core `D j` is connected in `η \ F i`
  have hG1 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ z ∈ D j, ∀ z' ∈ D j, adcsConn (η \ F i) z z' := by
    intro i hi j hj hij z hz z' hz'
    obtain ⟨hiX, -, -⟩ := (hmemT i).1 hi
    obtain ⟨hjX, hCTj, -⟩ := (hmemT j).1 hj
    exact adcsConn_mono (adcs_core_bonds_subset_sdiff (hF i hiX) (hF j hjX)
      (hdisj i hiX j hjX hij) hCTj.1) (hconn j hjX z hz z' hz')
  -- three classes
  have h3 : ∀ i ∈ T, ∃ a ∈ Yc, ∃ b ∈ Yc, ∃ c' ∈ Yc, ¬ adcsConn (η \ F i) a b ∧
      ¬ adcsConn (η \ F i) a c' ∧ ¬ adcsConn (η \ F i) b c' := by
    intro i hi
    obtain ⟨-, hCT, -⟩ := (hmemT i).1 hi
    obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, h12, h13, h23, c₁, c₂, c₃⟩ := hCT.2
    exact ⟨b₁, Finset.mem_filter.2 ⟨h₁, hF2 i hi b₁ c₁⟩, b₂,
      Finset.mem_filter.2 ⟨h₂, hF2 i hi b₂ c₂⟩, b₃, Finset.mem_filter.2 ⟨h₃, hF2 i hi b₃ c₃⟩,
      h12, h13, h23⟩
  refine adcs_card_le_of_compatible Yc T (fun i ↦ adcsConn (η \ F i))
    (fun i _ ↦ adcsConn_equivalence _) h3 ?_
  intro i hi j hj hij
  obtain ⟨hiX, -, -⟩ := (hmemT i).1 hi
  have hcluster : ∀ y ∈ Yc, adcsConn η c y := fun y hy ↦ (Finset.mem_filter.1 hy).2
  -- a point `q` of `Y_C` in the class of `D i` for `r j`
  have hq : ∃ q ∈ Yc, adcsConnTo (η \ F j) q (D i) := by
    by_contra hno
    obtain ⟨a, ha, b, hb, -, -, hab, -, -⟩ := h3 i hi
    have hcy : ∀ y ∈ Yc, adcsConnTo (η \ F i) y (D j) := fun y hy ↦
      adcs_connTo_other_core (hF i hiX) (hF3 j hj y (hcluster y hy)) fun h ↦ hno ⟨y, hy, h⟩
    obtain ⟨z, hz, haz⟩ := hcy a ha
    obtain ⟨z', hz', hbz'⟩ := hcy b hb
    exact hab (adcsConn_trans haz
      (adcsConn_trans (hG1 i hi j hj hij z hz z' hz') (adcsConn_symm hbz')))
  obtain ⟨q, hqY, zq, hzq, hqz⟩ := hq
  -- a point `p` of `Y_C` in the class of `D j` for `r i`
  have hp : ∃ p ∈ Yc, adcsConnTo (η \ F i) p (D j) := by
    obtain ⟨a, ha, b, hb, -, -, hab, -, -⟩ := h3 j hj
    by_cases hA : adcsConnTo (η \ F j) a (D i)
    · have hB : ¬ adcsConnTo (η \ F j) b (D i) := by
        rintro ⟨z', hz', hbz'⟩
        obtain ⟨z, hz, haz⟩ := hA
        exact hab (adcsConn_trans haz
          (adcsConn_trans (hG1 j hj i hi (Ne.symm hij) z hz z' hz') (adcsConn_symm hbz')))
      exact ⟨b, hb, adcs_connTo_other_core (hF i hiX) (hF3 j hj b (hcluster b hb)) hB⟩
    · exact ⟨a, ha, adcs_connTo_other_core (hF i hiX) (hF3 j hj a (hcluster a ha)) hA⟩
  obtain ⟨p, hpY, zp, hzp, hpz⟩ := hp
  refine ⟨p, hpY, q, hqY, fun y hy hyq ↦ ?_⟩
  have hnot : ¬ adcsConnTo (η \ F j) y (D i) := by
    rintro ⟨z, hz, hyz⟩
    exact hyq (adcsConn_trans hyz
      (adcsConn_trans (hG1 j hj i hi (Ne.symm hij) z hz zq hzq) (adcsConn_symm hqz)))
  obtain ⟨z, hz, hyz⟩ :=
    adcs_connTo_other_core (hF i hiX) (hF3 j hj y (hcluster y hy)) hnot
  exact adcsConn_trans hyz (adcsConn_trans (hG1 i hi j hj hij z hz zp hzp) (adcsConn_symm hpz))

open Classical in
/-- **Deterministic trifurcation count** (L5). For pairwise disjoint cores, each connected by
its own bonds, the number of coarse trifurcations of any configuration `η` is at most `|Y|`.

Proof: every coarse trifurcation has its core in a cluster that meets `Y`; group the coarse
trifurcations by cluster, apply `adcs_card_tri_cluster_le` in each cluster, and use that the
sets `Y ∩ cluster` are disjoint. -/
theorem adcs_card_tri_le {ι : Type*} (η : Finset (Sym2 V)) (Y : Finset V)
    (X : Finset ι) (D : ι → Finset V) (F : ι → Finset (Sym2 V))
    (hF : ∀ i ∈ X, ∀ e ∈ F i, ∀ v ∈ e, v ∈ D i)
    (hdisj : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (D i) (D j))
    (hconn : ∀ i ∈ X, ∀ y ∈ D i, ∀ z ∈ D i, adcsConn (F i) y z) :
    #{i ∈ X | adcsCT η Y (D i) (F i)} ≤ #Y := by
  set f : V → (SimpleGraph.fromEdgeSet (η : Set (Sym2 V))).ConnectedComponent :=
    (SimpleGraph.fromEdgeSet (η : Set (Sym2 V))).connectedComponentMk with hfdef
  have hf : ∀ u v, f u = f v ↔ adcsConn η u v := fun u v ↦ SimpleGraph.ConnectedComponent.eq
  set T := {i ∈ X | adcsCT η Y (D i) (F i)} with hT
  have hcover : T ⊆ (Y.image f).biUnion fun C ↦ {i ∈ T | ∃ z ∈ D i, f z = C} := by
    intro i hi
    obtain ⟨-, hCT⟩ := Finset.mem_filter.1 hi
    obtain ⟨b₁, h₁, -, -, -, -, -, -, -, ⟨z, hz, hbz⟩, -, -⟩ := hCT.2
    refine Finset.mem_biUnion.2 ⟨f b₁, Finset.mem_image_of_mem f h₁,
      Finset.mem_filter.2 ⟨hi, z, hz, ?_⟩⟩
    exact (hf z b₁).2 (adcsConn_symm (adcsConn_mono Finset.sdiff_subset hbz))
  have hcl : ∀ C ∈ Y.image f, #{i ∈ T | ∃ z ∈ D i, f z = C} ≤ #{y ∈ Y | f y = C} := by
    intro C hC
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hC
    have h := adcs_card_tri_cluster_le η Y X D F hF hdisj hconn y
    have e1 : {i ∈ T | ∃ z ∈ D i, f z = f y} =
        {i ∈ X | adcsCT η Y (D i) (F i) ∧ adcsConnTo η y (D i)} := by
      ext i
      simp only [hT, Finset.mem_filter, and_assoc]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, adcsConn_symm ((hf z y).1 hzy)⟩
      · rintro ⟨z, hz, hyz⟩
        exact ⟨z, hz, (hf z y).2 (adcsConn_symm hyz)⟩
    have e2 : {y' ∈ Y | f y' = f y} = {y' ∈ Y | adcsConn η y y'} := by
      ext y'
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      rw [hf]
      exact ⟨adcsConn_symm, adcsConn_symm⟩
    rw [e1, e2]
    exact h.trans (Nat.sub_le _ _)
  calc #T ≤ #((Y.image f).biUnion fun C ↦ {i ∈ T | ∃ z ∈ D i, f z = C}) :=
        Finset.card_le_card hcover
    _ ≤ ∑ C ∈ Y.image f, #{i ∈ T | ∃ z ∈ D i, f z = C} := Finset.card_biUnion_le
    _ ≤ ∑ C ∈ Y.image f, #{y ∈ Y | f y = C} := Finset.sum_le_sum hcl
    _ = #Y := (Finset.card_eq_sum_card_image f Y).symm

end Ising3D
