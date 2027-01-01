import Category.Book

/-! Baire fusion in transitive ZF. The union of two meager sets
uses the union of each pair of nowhere dense sets. For a single
sequence of nowhere dense sets choose the least code of a suitable
refinement at each stage. Assemble the union of the prefixes by
internal separation. Neither argument uses a choice principle. -/
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary
variable {D A B F G n k i j c x y z : Z}

theorem nowhere_join (a : Nowhere D A) (b : Nowhere D B) : Nowhere D (A ∪ B) := by
  intro n hn x hx
  obtain ⟨k,hk,y,hy,sub,p,avoid⟩ := a _ hn _ hx
  obtain ⟨l,hl,z,hz,inc,q,miss⟩ := b _ hk _ hy
  refine ⟨l,hl,z,hz,fun _ h => inc (sub h),fun i h => (p _ h).trans (q i (sub h)),?_⟩
  intro w hw e
  rcases mem_union.mp hw with t|t
  · exact avoid w t (fun i h => (q _ h).trans (e i (inc h)))
  exact miss w t e

theorem combine (m : ModelsZF D) (a : Meager D A) (b : Meager D B) :
    Meager D (A ∪ B) := by
  obtain ⟨F,hf,fn,dense,cov⟩ := a
  obtain ⟨G,hg,gn,dense',cov'⟩ := b
  let H (n : Z) := ev F n ∪ ev G n
  have maps (n) (hn : n ∈ omegaZ) : H n ∈ powers D (Cantor D) := by
    obtain ⟨u,v⟩ := mem_powers.mp (value fn hn)
    obtain ⟨u',v'⟩ := mem_powers.mp (value gn hn)
    refine mem_powers.mpr ⟨m.un u u',fun _ k => ?_⟩
    exact (mem_union.mp k).elim (fun l => v l) (fun l => v' l)
  refine ⟨_,graph_mem (q := H) m m.omega_mem (by unfold H; uniform),graph_fn maps,?_,?_⟩
  · intro n hn
    rw [ev_graph hn]
    exact nowhere_join (dense _ hn) (dense' _ hn)
  intro x hx
  rcases mem_union.mp hx with k|k
  · obtain ⟨n,hn,l⟩ := cov _ k
    exact ⟨n,hn,by rw [ev_graph hn]; exact mem_union.mpr (.inl l)⟩
  obtain ⟨n,hn,l⟩ := cov' _ k
  exact ⟨n,hn,by rw [ev_graph hn]; exact mem_union.mpr (.inr l)⟩

namespace Fusion

def Extends (n x k y : Z) := (∀ i ∈ n, i ∈ k) ∧ prefixEq n x y

theorem Extends.trans {l : Z} (p : Extends n x k y) (q : Extends k y l z) :
    Extends n x l z :=
  ⟨fun i h => q.1 i (p.1 _ h),fun i h => (p.2 _ h).trans (q.2 i (p.1 _ h))⟩

variable {f g : Z → Z}

theorem chain (s : ∀ i : ℕ, Extends (f (natZ i)) (g (natZ i))
    (f (natZ (i+1))) (g (natZ (i+1)))) {i j : ℕ} (le : i ≤ j) :
    Extends (f (natZ i)) (g (natZ i)) (f (natZ j)) (g (natZ j)) := by
  induction j, le using Nat.le_induction with
  | base => exact ⟨fun _ h => h,fun _ _ => Iff.rfl⟩
  | succ k _ ih => exact ih.trans (s k)

theorem limit (m : ModelsZF D) (hf : Fn D f) (hg : Fn D g)
    (hw : ∀ i : ℕ, f (natZ i) ∈ omegaZ)
    (s : ∀ i : ℕ, Extends (f (natZ i)) (g (natZ i))
      (f (natZ (i+1))) (g (natZ (i+1)))) :
    ∃ y ∈ Cantor D, ∀ i : ℕ, prefixEq (f (natZ i)) (g (natZ i)) y := by
  let y := omegaZ.sep fun a => ∃ j ∈ omegaZ, a ∈ f j ∧ a ∈ g j
  have w := m.omega_mem
  have hy : y ∈ Cantor D := mem_powers.mpr ⟨Rel.sep m w (by model),sep_subset⟩
  refine ⟨y,hy,?_⟩
  intro i a h
  have aω : a ∈ omegaZ := (isOrdinal_toZFSet _).subset_of_mem (hw i) h
  constructor
  · exact fun b => mem_sep.mpr ⟨aω,_,natZ_in_omega i,h,b⟩
  intro b
  obtain ⟨_,j,hj,k,l⟩ := mem_sep.mp b
  obtain ⟨j,rfl⟩ := omegaZ_cases hj
  rcases le_total i j with le|le
  · exact ((chain s le).2 a h).mpr l
  exact ((chain s le).2 a k).mp l

def stepCode (D F n c : Z) :=
  least (omegaZ.sep fun b =>
    Extends (width D c) (sample D c) (width D b) (sample D b) ∧
    ∀ z ∈ ev F n, ¬ prefixEq (width D b) (sample D b) z)

def advance (D F t : Z) :=
  num D (insert (hd D t) (hd D t)) (stepCode D F (hd D t) (tl D t))

set_option maxHeartbeats 800000 in
theorem advance_fn (m : ModelsZF D) (hF : F ∈ D) : Fn D (advance D F) := by
  have w := m.omega_mem
  have table := table_mem m
  have h := hd_fn m
  have t := tl_fn m
  have s := sample_fn m
  have p := least_fn m
  unfold Fn advance num stepCode Extends prefixEq width
  apply Tm.app m (Tm.const table)
  apply Tm.ordered m (Tm.adjoin m h h)
  apply p.use
  repeat' first | apply h.use | apply t.use | apply s.use | modelStep

theorem step_good (m : ModelsZF D) (hc : c ∈ omegaZ)
    (e : Nowhere D (ev F n)) :
    let b := stepCode D F n c
    b ∈ omegaZ ∧ Extends (width D c) (sample D c) (width D b) (sample D b) ∧
      ∀ z ∈ ev F n, ¬ prefixEq (width D b) (sample D b) z := by
  let R (b : Z) := Extends (width D c) (sample D c) (width D b) (sample D b) ∧
    ∀ z ∈ ev F n, ¬ prefixEq (width D b) (sample D b) z
  suffices w : (omegaZ.sep R).Nonempty from mem_sep.mp (least_mem sep_subset w)
  obtain ⟨k,hk,y,hy,sub,p,skip⟩ := e _ (hd_mem m hc) _ (sample_mem m hc)
  obtain ⟨b,hb,eq,q,_⟩ := code m hk hy hy
  refine ⟨b,mem_sep.mpr ⟨hb,?_⟩⟩
  unfold R
  rw [eq]
  refine ⟨⟨fun _ l => sub l,fun i r => (p _ r).trans (q i (sub r))⟩,?_⟩
  exact fun z h a => skip _ h (fun i r => (q _ r).trans (a i r))

def path (D F c i : Z) :=
  walk D (advance D F) (num D (natZ 0) c) i

theorem path_spec (m : ModelsZF D) (hF : F ∈ D) (hc : c ∈ omegaZ)
    (dense : ∀ n ∈ omegaZ, Nowhere D (ev F n)) :
    let p := path D F c
    tl D (p (natZ 0)) = c ∧
    (∀ i : ℕ, tl D (p (natZ i)) ∈ omegaZ) ∧
    (∀ i : ℕ,
      let a := tl D (p (natZ i))
      let b := tl D (p (natZ (i+1)))
      Extends (width D a) (sample D a) (width D b) (sample D b) ∧
        ∀ z ∈ ev F (natZ i), ¬ prefixEq (width D b) (sample D b) z) := by
  let p := path D F c
  have hf := advance_fn m hF
  have hx := m.trans _ m.omega_mem (num_mem m (natZ_in_omega 0) hc)
  have eq (i : ℕ) : p (natZ i) = (advance D F)^[i] (num D (natZ 0) c) :=
    walk_eq m hf hx i
  have zero : p (natZ 0) = num D (natZ 0) c := eq 0
  have start : tl D (p (natZ 0)) = c := by
    rw [zero,tl_num m (natZ_in_omega _) hc]
  have next (i : ℕ) (u : hd D (p (natZ i)) = natZ i) :
      p (natZ (i+1)) =
        num D (natZ (i+1)) (stepCode D F (natZ i) (tl D (p (natZ i)))) := by
    rw [eq,Function.iterate_succ_apply',← eq]
    unfold advance
    rw [u,natZ_step]
  have inv (i : ℕ) : hd D (p (natZ i)) = natZ i ∧ tl D (p (natZ i)) ∈ omegaZ := by
    induction i with
    | zero =>
      rw [start,zero]
      exact ⟨hd_num m (natZ_in_omega _) hc,hc⟩
    | succ i ih =>
      have b := (step_good m ih.2 (dense _ (natZ_in_omega i))).1
      rw [next i ih.1,hd_num m (natZ_in_omega _) b,tl_num m (natZ_in_omega _) b]
      exact ⟨rfl,b⟩
  refine ⟨start,fun i => (inv i).2,?_⟩
  intro i
  have z := step_good m (inv i).2 (dense _ (natZ_in_omega i))
  dsimp only
  have j := next i (inv i).1
  unfold p at j z
  rw [j,tl_num m (natZ_in_omega _) z.1]
  exact z.2

end Fusion

open Fusion in
theorem baire (m : ModelsZF D) (hn : n ∈ omegaZ) (hx : x ∈ Cantor D)
    (b : Meager D A) : ∃ y ∈ Cantor D, prefixEq n x y ∧ y ∉ A := by
  obtain ⟨F,hF,_,dense,cov⟩ := b
  obtain ⟨c,hc,we,start,_⟩ := code m hn hx hx
  let a := fun i => tl D (path D F c i)
  have hp : Fn D a := (tl_fn m).use
    (walk_fn m (advance_fn m hF) (m.trans _ m.omega_mem (num_mem m (natZ_in_omega 0) hc)))
  obtain ⟨z,t,r⟩ := path_spec m hF hc dense
  obtain ⟨y,hy,along⟩ := limit (f := fun i => width D (a i)) (g := fun i => sample D (a i))
    m ((hd_fn m).use hp) ((sample_fn m).use hp) (fun i => hd_mem m (t i)) (fun i => (r i).1)
  have zero : a (natZ 0) = c := z
  have base := along 0
  rw [zero,we] at base
  refine ⟨y,hy,fun i h => (start i h).trans (base i h),?_⟩
  intro bad
  obtain ⟨i,hi,k⟩ := cov _ bad
  obtain ⟨j,rfl⟩ := omegaZ_cases hi
  exact (r j).2 y k (along (j+1))

end
end UniversalDet.Stronger.Category
