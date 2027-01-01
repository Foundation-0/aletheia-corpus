import Foundations.StretchTree

/-! The closed outcome of the auxiliary game suffices for the
avoiding strategy in the collapse of δ. The strategy itself belongs
to that extension. The witness tree is an arbitrary ground tree. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}
open Descriptive

abbrev edgesOf (M : Z) (D : tree (Letter X × Letter Y)) := children M X Y (nodes D)
abbrev systemOf (M K : Z) (D : tree (Letter X × Letter Y)) (F : Z) :=
  System M K (nodes D) (edgesOf M D) F

variable {D' : tree (Letter X × Letter Y)} {Z' : Z}

theorem tree_system (m : ModelsZF M) (k : K ∈ M) (d : ModelsZF K)
    (x : X ∈ M) (y : Y ∈ M) (t : treeZ D' ∈ M) :
    ∃ F, systemOf M K D' F :=
  system m k d (nodes_mem m t) (children_mem m x y (nodes_mem m t))

def history (x : Play (Letter X)) (y : Play (Letter Y)) (i : ℕ) :=
  nodeZ (prefixAt (fun n => (x n,y n)) i)

theorem history_zero (x : Play (Letter X)) (y : Play (Letter Y)) :
    history x y 0 = root := by simpa [history,prefixAt] using (emptyNode (X := X) (Y := Y))

theorem path (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M) (ht : treeZ D' ∈ M)
    (l : X ⊆ K) {x : Play (Letter X)} {y : Play (Letter Y)} (b : Branch D' x y) :
    Path M K (nodes D') (edgesOf M D') (fun n => (x n).val) (history x y) := by
  have t (n) : history x y n ∈ nodes D' :=
    mem_insert_of_mem _ ((mem_treeZ D' _).mpr (b n))
  refine ⟨t,fun n => l (x n).property,?_⟩
  intro n
  apply (edge_iff m hx (nodes_mem m ht) (t n) (x n).property (t (n+1))).mpr
  apply (child_iff m hx hy _ (x n)).mpr
  exact ⟨y n,by unfold history; rw [Search.prefix_succ]⟩

theorem avoid (m : ModelsZFC M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (col : Collapsed M δ E) (hx : X ∈ rankIn M δ) (hy : Y ∈ M) (ht : treeZ D' ∈ M)
    (hb : B ∈ M) (hl : L ∈ M)
    (tot : ∀ b : Letter B, ∃ v : Letter (rankIn M δ), pair b.val v.val ∈ L)
    (start : Letter B) {reply : Letter (prod B (rankIn M δ)) → Letter X}
    (hp : letterZ reply ∈ M) {next : Letter (prod B (rankIn M δ)) → Letter X → Letter B}
    (hh : H ∈ M) (tab : Machine.Table H next)
    (safe : ∀ x r v, Machine.Executes L start reply next x r v →
      ∃ w, Run M (rankIn M δ) (nodes D') (edgesOf M D') L root
        (fun n => (x n).val) (fun n => (r n).val) (fun n => (v n).val) w) :
    (worldGames E X).Can .first (fun x => ¬ Projects D' (Tracks E _) x) := by
  have k := Magidor.cut m.1 sc
  have h := m.1.rank_mem sc.2.1.1
  obtain ⟨F,d⟩ := tree_system m.1 h k (Preserve.low hx) hy ht
  apply Machine.avoid m sc col (Preserve.low hx) hb h (fun _ v => v)
    hl tot start hp hh tab D'
  intro x _ r v f _ y _ b
  obtain ⟨w,j⟩ := safe _ _ _ f
  have p := path m.1 (Preserve.low hx) hy ht (fun _ i => k.trans _ hx i) b
  rw [← history_zero x y] at j
  exact ⟨fun _ _ e => j.injective (congrArg Subtype.val e),
    _,_,initial d (p.1 0) j,fun _ _ _ q => advance d unb sc p j q⟩

end
end UniversalDet.Foundations.Stretch
