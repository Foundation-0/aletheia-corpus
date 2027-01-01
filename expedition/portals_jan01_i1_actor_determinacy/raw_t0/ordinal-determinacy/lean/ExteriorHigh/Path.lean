import ExteriorHigh.Tree
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive

def Path (M O X U T x : Z) :=
  ∃ y ∈ M, IsFunc O U y ∧ ∀ n ∈ O, ∃ p ∈ M, ∃ q ∈ M,
    Node X U n p q ∧ (∀ r ∈ p, r ∈ x) ∧ (∀ r ∈ q, r ∈ y) ∧ pair p q ∈ T

theorem zip_prefix (x : Play (Letter X)) (y : Play (Letter U)) (n : ℕ) :
    nodeZ (prefixAt (fun k => (x k,y k)) n) =
      pair (posZ (prefixAt x n)) (posZ (prefixAt y n)) := by
  simp [nodeZ,prefixAt,List.map_ofFn,Function.comp_def]

theorem path_iff (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M)
    (t : tree (Letter X × Letter U)) (x : Play (Letter X)) :
    Path M omegaZ X U (treeZ t) (playZ x) ↔ Projects t (Tracks M U) x := by
  constructor
  · rintro ⟨y,hy,fy,h⟩
    obtain ⟨y,rfl⟩ := isFunc_iff_play.mp fy
    refine ⟨y,hy,?_⟩
    intro n
    obtain ⟨p,_,q,_,⟨a,b⟩,c,d,k⟩ := h _ (natZ_in_omega n)
    rw [Match.agree a (Match.history x n) (isFunc_iff.mp (play_isFunc x)).2.1
          (fun _ l => c _ l) (history_sub x n),
        Match.agree b (Match.history y n) (isFunc_iff.mp (play_isFunc y)).2.1
          (fun _ l => d _ l) (history_sub y n),← zip_prefix] at k
    exact (mem_treeZ _ _).mp k
  rintro ⟨y,hy,k⟩
  refine ⟨_,hy,play_isFunc y,?_⟩
  intro n hn
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  refine ⟨_,posZ_internal m hx _,_,posZ_internal m hu _,⟨Match.history x i,Match.history y i⟩,
    fun _ a => history_sub x i a,fun _ b => history_sub y i b,?_⟩
  rw [← zip_prefix]
  exact (mem_treeZ _ _).mpr (k i)

def Ground (M O X A U V T H : Z) :=
  ∀ x ∈ M, IsFunc O X x →
    (Path M O X U T x ↔ x ∈ A) ∧ (Path M O X V H x ↔ x ∉ A)

def Covers (M O X U V T H : Z) :=
  ∀ x ∈ M, IsFunc O X x → (Path M O X U T x ↔ ¬ Path M O X V H x)

theorem ground_iff (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (t : PairTrees (Letter X) (Letter U) (Letter V)) :
    Ground M omegaZ X A U V (treeZ t.positive) (treeZ t.negative) ↔
    t.Represents (Tracks M X) (Tracks M U) (Tracks M V) (fun x => playZ x ∈ A) := by
  constructor
  · intro h x a
    have r := h _ a (play_isFunc x)
    rw [path_iff m hx hu,path_iff m hx hv] at r
    exact r
  intro h x a f
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  rw [path_iff m hx hu,path_iff m hx hv]
  exact h x a

theorem covers_iff (m : ModelsZF M) (hx : X ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (t : PairTrees (Letter X) (Letter U) (Letter V)) :
    Covers M omegaZ X U V (treeZ t.positive) (treeZ t.negative) ↔
    t.Covers (Tracks M X) (Tracks M U) (Tracks M V) := by
  constructor
  · intro h x a
    have r := h _ a (play_isFunc x)
    rw [path_iff m hx hu,path_iff m hx hv] at r
    exact r
  intro h x a f
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  rw [path_iff m hx hu,path_iff m hx hv]
  exact h x a

end
end UniversalDet.ExteriorHigh
