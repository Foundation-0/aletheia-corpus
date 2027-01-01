import SieveInventory
import Expanded.Result

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

theorem ord_iff {M : Sieve.Region Z} :
    Sieve.ordinal M x ↔ M x ∧ x.IsOrdinal := by
  rw [←Search.Code.Listing.ordinal_iff]
  exact ⟨fun ⟨a,t,h⟩ => ⟨a,fun i hi j hj => ⟨t i hi j hj,h i hi j hj⟩⟩,
    fun ⟨a,h⟩ => ⟨a,fun i hi j hj => (h i hi j hj).1,fun i hi j hj => (h i hi j hj).2⟩⟩

theorem omega_iff {M : Sieve.Region Z} :
    Sieve.omega M x ↔ M x ∧ x = omegaZ := by
  have h (a : Z) : Sieve.limit a ↔ Limit.NoLast a := by
    simp [Sieve.limit,Sieve.inhabited,Limit.NoLast]
  rw [Sieve.omega,ord_iff,←Seed.omega_iff,Seed.Omega,Search.Code.Listing.ordinal_iff]
  simp only [h,and_assoc]

theorem pair_iff : Sieve.pair x y i ↔ i = pair x y := by
  constructor
  · rintro ⟨a,b,ha,hb,hi⟩
    have ea : a = {x} := ZFSet.ext fun t => (ha t).trans mem_singleton.symm
    have eb : b = {x,y} := ZFSet.ext fun t => (hb t).trans mem_pair.symm
    subst a b
    exact ZFSet.ext fun t => (hi t).trans mem_pair.symm
  · rintro rfl
    exact ⟨{x},{x,y},fun _ => mem_singleton,fun _ => mem_pair,fun _ => mem_pair⟩

theorem at_iff : Sieve.atGraph f x y ↔ pair x y ∈ f := by
  simp [Sieve.atGraph,pair_iff]
theorem maps_iff {M : Sieve.Region Z} :
    Sieve.maps M f X Y ↔ M f ∧ IsFunc X Y f := by
  constructor
  · rintro ⟨⟨hf,domain,unique⟩,img⟩
    refine ⟨hf,fun p hp => ?_,fun t ht => ?_⟩
    · obtain ⟨a,b,ha,h⟩ := domain p hp
      rw [pair_iff.mp h] at hp ⊢
      exact pair_mem_prod.mpr ⟨ha,img a b (at_iff.mpr hp)⟩
    · obtain ⟨b,hb,h⟩ := unique t ht
      exact ⟨b,at_iff.mp hb,fun _ hy => h _ (at_iff.mpr hy)⟩
  · rintro ⟨hf,dom,total⟩
    refine ⟨⟨hf,?_,?_⟩,fun _ _ h => (pair_mem_prod.mp (dom (at_iff.mp h))).2⟩
    · intro p hp
      obtain ⟨a,ha,b,_,rfl⟩ := mem_prod.mp (dom hp)
      exact ⟨a,b,ha,pair_iff.mpr rfl⟩
    · intro a ha
      obtain ⟨b,hb,h⟩ := total a ha
      exact ⟨b,at_iff.mpr hb,fun _ hy => h _ (at_iff.mp hy)⟩

theorem num_iff {n : ℕ} : Sieve.numeral n x ↔ x = natZ n := by
  induction n generalizing x with
  | zero =>
    simp only [Sieve.numeral,Sieve.empty,natZ,Nat.cast_zero,Ordinal.toZFSet_zero]
    exact ⟨fun h => ZFSet.ext fun z => iff_of_false (h z) (notMem_empty z),
      by rintro rfl; exact notMem_empty⟩
  | succ n ih =>
    simp only [Sieve.numeral,ih,exists_eq_left,natZ_step]
    exact ⟨fun h => ZFSet.ext fun z => (h z).trans mem_insert_iff.symm,
      by rintro rfl; exact fun _ => mem_insert_iff⟩

theorem play_iff (m : ModelsZF W) :
    Sieve.isPlay (Sieve.inside W) X f ↔ f ∈ W ∧ ∃ x : Play (Letter X), playZ x = f := by
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨_,rfl⟩ := omega_iff.mp hn
    exact ⟨h.1.1,isFunc_iff_play.mp ((maps_iff (Y := X)).mp h).2⟩
  · rintro ⟨hf,x,rfl⟩
    exact ⟨omegaZ,omega_iff.mpr ⟨m.omega_mem,rfl⟩,
      maps_iff.mpr ⟨hf,play_isFunc x⟩⟩

theorem seq_iff (m : ModelsZF W) (P : Sieve.Region Z) :
    Sieve.seqOf (Sieve.inside W) f P ↔ f ∈ W ∧
      ∃ s : ℕ → Z, seqZ s = f ∧ ∀ n, P (s n) := by
  constructor
  · rintro ⟨n,hn,⟨hf,d,u⟩,p⟩
    obtain ⟨_,rfl⟩ := omega_iff.mp hn
    let s := fun i => (u _ (natZ_in_omega i)).choose
    have h (i : ℕ) : Sieve.atGraph f (natZ i) (s i) := (u _ (natZ_in_omega i)).choose_spec.1
    refine ⟨hf,s,?_,fun i => p _ _ (h i)⟩
    ext z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact at_iff.mp (h i)
    · intro hz
      obtain ⟨a,b,ha,e⟩ := d z hz
      obtain ⟨i,rfl⟩ := omegaZ_cases ha
      rw [pair_iff.mp e] at hz ⊢
      exact (seqZ_apply s i b).mpr ((u _ (natZ_in_omega i)).choose_spec.2 _ (at_iff.mpr hz)).symm
  · rintro ⟨hf,s,rfl,hs⟩
    refine ⟨omegaZ,omega_iff.mpr ⟨m.omega_mem,rfl⟩,⟨hf,?_,?_⟩,?_⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact ⟨_,_,natZ_in_omega i,pair_iff.mpr rfl⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := omegaZ_cases hz
      simp [Sieve.one,at_iff,seqZ_apply]
    · intro i a ha
      obtain ⟨n,e⟩ := mem_range.mp (at_iff.mp ha)
      exact (pair_inj.mp e).2 ▸ hs n

theorem game_iff (m : ModelsZF W) :
    Sieve.game (Sieve.inside W) X A ↔ X ∈ W ∧ X.Nonempty ∧ IsPayoff W X A := by
  refine ⟨fun ⟨x,n,a,k⟩ => ⟨x,n,a,fun z hz => ((play_iff m).mp (k _ hz)).2⟩,?_⟩
  rintro ⟨x,n,a,k⟩
  exact ⟨x,n,a,fun z hz => (play_iff m).mpr ⟨m.trans _ a hz,k z hz⟩⟩

theorem lists {Ω : Cardinal.{0}} {D K : Z} (r : Integration.Joint Ω D K W) :
    Sieve.listClosure (Sieve.inside W) (Sieve.inside D) := by
  intro s hs
  obtain ⟨h,x,rfl,e⟩ := (seq_iff r.zfc.1 _).mp hs
  exact Unified.lists r x h e

end
end SieveTransport
