import Continuum.Games
import UniversalDet.FixedOld

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion
variable {B C X A P R t G Q S u H : Z}

theorem omega_countable (m : ModelsZF B) : omegaZ ∈ CountableIn B omegaZ := by
  let f := (prod omegaZ omegaZ).sep fun z => ∃ i ∈ omegaZ, z = pair i i
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ i ∈ v (some 0), v none = pair i i) := by firstOrder
  have hf : f ∈ B := e.sep m (m.product m.omega_mem m.omega_mem)
    (fun _ => omegaZ) (fun _ => m.omega_mem)
  have ent (i : Z) (hi : i ∈ omegaZ) : pair i i ∈ f :=
    mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,hi⟩,i,hi,rfl⟩
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => h),m.omega_mem⟩,
    .inr ⟨f,hf,⟨sep_subset,?_⟩,fun i hi => ⟨i,hi,ent _ hi⟩⟩⟩
  intro i hi
  refine ⟨i,ent _ hi,?_⟩
  intro j hj
  obtain ⟨k,_,eq⟩ := (mem_sep.mp hj).2
  exact (pair_inj.mp eq).2.trans (pair_inj.mp eq).1.symm

theorem reals_eq (b : ModelsZF B) (c : ModelsZF C) (sub : B ⊆ C) (old : OldPlays B C) :
    omegaZ.powerset ∩ C = omegaZ.powerset ∩ B := by
  ext a
  rw [mem_inter,mem_inter,mem_powerset]
  apply and_congr_right
  intro ha
  refine ⟨fun h => ?_,fun h => sub h⟩
  have hc := Fixed.count_sub c (omega_countable c) h ha
  rw [Successor.same_countable b sub old b.omega_mem] at hc
  exact (countable_parts hc).1

theorem old_lists (b : ModelsZF B) (c : ModelsZF C) (old : OldPlays B C)
    (ord : ∀ α : UniversalDet.Ord, α.toZFSet ∈ C → α.toZFSet ∈ B)
    (x : ℕ → Z) (h : seqZ x ∈ C) (k : ∀ n, x n ∈ B) : seqZ x ∈ B := by
  let T := rankIn B (seqZ x).rank
  have ht : T ∈ B := b.rank_mem (ord _ (c.rankOrdinal h))
  have mem (n : ℕ) : x n ∈ T := by
    have e : pair (natZ n) (x n) ∈ seqZ x := (seqZ_apply x n _).mpr rfl
    exact rankIn_iff.mpr ⟨k n,
      (rank_lt_of_mem (show x n ∈ ({natZ n,x n} : Z) by simp)).trans
        ((rank_lt_of_mem (show ({natZ n,x n} : Z) ∈ pair (natZ n) (x n) by simp [pair])).trans
          (rank_lt_of_mem e))⟩
  exact old T ht (fun n => ⟨_,mem n⟩) h

structure Shared (B C : Z) : Prop where
  ground : B ⊆ C
  model : ModelsZFC C
  count : (C : Set Z).Countable
  ordinals : ∀ α : UniversalDet.Ord, α.toZFSet ∈ C ↔ α.toZFSet ∈ B
  plays : OldPlays B C
  wins : ∀ X ∈ B, ∀ A ∈ B, ∀ i, Wins C X A i ↔ Wins B X A i

theorem step (m : ModelsZFC B) (cnt : (B : Set Z).Countable)
    (o : GroundOrder B P R) (top : IsTop P R t) (cl : LiteralClosed B P R)
    (gen : Generic B P R G) : Shared B (extension B G) := by
  have b : Base B P R := ⟨m.1,o⟩
  exact ⟨b.ground gen,b.zfc gen m.2,extension_countable cnt _,
    fun _ => ⟨Successor.old_ordinal b,fun h => b.ground gen h⟩,
    b.old (dc_zfc m) cl gen (eval_extension _ _),
    fun _ hx _ ha _ => closed_win_iff m cnt o top cl gen hx ha⟩

theorem Shared.trans (f : Shared B A) (g : Shared A C) : Shared B C :=
  ⟨fun _ h => g.ground (f.ground h),g.model,g.count,fun α => (g.ordinals α).trans (f.ordinals α),
   Successor.old_trans f.ground f.plays g.plays,
   fun X hx Y hy i => (g.wins X (f.ground hx) Y (f.ground hy) i).trans (f.wins X hx Y hy i)⟩

theorem two_step (m : ModelsZFC B) (cnt : (B : Set Z).Countable)
    (o : GroundOrder B P R) (top : IsTop P R t) (cl : LiteralClosed B P R)
    (gen : Generic B P R G) (p : GroundOrder (extension B G) Q S)
    (last : IsTop Q S u) (cls : LiteralClosed (extension B G) Q S)
    (gen' : Generic (extension B G) Q S H) :
    Shared B (extension (extension B G) H) := by
  have a := step m cnt o top cl gen
  exact a.trans (step a.model a.count p last cls gen')

theorem Shared.lists (f : Shared B C) (m : ModelsZF B) (x : ℕ → Z) (k : ∀ n, x n ∈ B) :
    seqZ x ∈ C ↔ seqZ x ∈ B :=
  ⟨fun h => old_lists m f.model.1 f.plays (fun α => (f.ordinals α).mp) x h k,fun h => f.ground h⟩

theorem Shared.ordinal_lists (f : Shared B C) (m : ModelsZF B) (x : ℕ → UniversalDet.Ord) :
    seqZ (fun n => (x n).toZFSet) ∈ C ↔ seqZ (fun n => (x n).toZFSet) ∈ B := by
  refine ⟨fun h => ?_,fun h => f.ground h⟩
  refine (f.lists m _ ?_).mp h
  intro n
  exact (f.ordinals _).mp (snd_in f.model.1.trans
    (f.model.1.trans _ h ((seqZ_apply _ n _).mpr rfl)))

theorem Shared.games (f : Shared B C) (m : ModelsZF B) (hx : X ∈ B) (ha : IsPayoff B X A) :
    IsPayoff C X A ∧ (∀ i, Wins C X A i ↔ Wins B X A i) ∧
    (WinnerIn C X A ↔ WinnerIn B X A) ∧ (¬ WinnerIn C X A ↔ ¬ WinnerIn B X A) ∧
    ¬ (Wins C X A .first ∧ Wins C X A .second) :=
  ⟨⟨f.ground ha.1,ha.2⟩,f.wins _ hx _ ha.1,outcomes m hx (f.wins _ hx _ ha.1)⟩

end CanonicalContinuum
