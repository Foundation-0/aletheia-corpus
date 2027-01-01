import SieveInventory
import TransportSyntax

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Search.Code.Listing

theorem empty_iff : Sieve.empty x ↔ x = ∅ :=
  ⟨fun h => ZFSet.ext fun z => iff_of_false (h z) (notMem_empty z),
    by rintro rfl; exact notMem_empty⟩

theorem succ_iff : Sieve.suc i j ↔ j = insert i i :=
  ⟨fun h => ZFSet.ext fun z => (h z).trans mem_insert_iff.symm,
    by rintro rfl; exact fun _ => mem_insert_iff⟩

theorem tr_iff : Sieve.closed (Sieve.inside W) ↔ W.IsTransitive :=
  ⟨fun h _ hx _ hy => h _ hx _ hy,fun h _ hx _ hy => h _ hx hy⟩

theorem infinity (m : Sieve.ZF (Sieve.inside W)) : ZFSet.omega ∈ W := by
  rw [←omegaZ_eq]
  by_contra bad
  have tr := tr_iff.mp m.transitive
  obtain ⟨a,ha,⟨e,he,h⟩,s⟩ := m.infinity
  have aω (n : ℕ) : natZ n ∈ a := by
    induction n with
    | zero =>
      rw [empty_iff.mp h] at he
      simpa [natZ] using he
    | succ n ih =>
      obtain ⟨b,hb,h⟩ := s _ ih
      rwa [natZ_step,←succ_iff.mp h]
  have t : Expressible (fun _ (v : Option (Fin 0) → Z) => OrdinalTest (v none)) := by
    unfold OrdinalTest
    firstOrder
  obtain ⟨p,hp⟩ := t
  let v : Fin 0 → Z := Fin.elim0
  have hv : InModel W v := fun i => i.elim0
  have eq : ZFSet.sep (fun x => Holds W p (bindVar x v)) a = omegaZ := by
    ext z
    rw [mem_sep]
    constructor
    · rintro ⟨hz,u⟩
      have zw := tr _ ha hz
      have zo := ordinal_iff.mp ((hp W tr (fun _ => False) _ (hv.cons zw)).mp u)
      have q : z.rank.toZFSet = z := zo.toZFSet_rank_eq
      rw [←q] at zw ⊢
      rcases lt_trichotomy z.rank Ordinal.omega0 with l|l|l
      · exact Ordinal.toZFSet_mem_toZFSet_iff.mpr l
      · rw [l] at zw
        exact (bad zw).elim
      · exact (bad (tr _ zw (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))).elim
    · intro hz
      obtain ⟨n,rfl⟩ := omegaZ_cases hz
      exact ⟨aω n,(hp W tr (fun _ => False) _ (hv.cons (tr _ ha (aω n)))).mpr
        (ordinal_iff.mpr (isOrdinal_toZFSet _))⟩
  exact bad (eq ▸ (sep_iff.mp m.sep 0 p v hv a ha))

theorem power_iff : Sieve.power (Sieve.inside W) X A ↔ A ∈ W ∧ A = TA.powers W X := by
  refine and_congr_right fun _ => ⟨fun h => ZFSet.ext fun z => ?_,?_⟩
  · exact (h z).trans TA.mem_powers.symm
  · rintro rfl
    exact fun _ => TA.mem_powers

theorem zf_iff : Sieve.ZF (Sieve.inside W) ↔ ModelsZF W := by
  constructor
  · intro m
    refine ⟨tr_iff.mp m.transitive,?_,?_,?_,?_,infinity m,sep_iff.mp m.sep,repl_iff.mp m.repl⟩
    · obtain ⟨e,he,h⟩ := m.zero
      exact empty_iff.mp h ▸ he
    · intro x hx y hy
      obtain ⟨a,ha,h⟩ := m.pairSet _ _ hx hy
      have eq : a = {x,y} := ZFSet.ext fun z => (h z).trans mem_pair.symm
      exact eq ▸ ha
    · intro x hx
      obtain ⟨a,ha,h⟩ := m.unionSet _ hx
      have eq : a = ⋃₀ x := ZFSet.ext fun z => (h z).trans mem_sUnion.symm
      exact eq ▸ ha
    · intro x hx
      obtain ⟨a,h⟩ := m.powerset _ hx
      change TA.powers W x ∈ W
      exact (power_iff.mp h).2 ▸ (power_iff.mp h).1
  · intro m
    refine ⟨tr_iff.mpr m.trans,fun _ _ _ _ e => ZFSet.ext e,⟨_,m.empty,notMem_empty⟩,
      fun x y hx hy => ⟨_,m.pair _ hx _ hy,fun _ => mem_pair⟩,
      fun x hx => ⟨_,m.union _ hx,fun _ => mem_sUnion⟩,
      fun x hx => ⟨_,power_iff.mpr ⟨m.power _ hx,rfl⟩⟩,
      ⟨_,m.infinity,⟨_,omega_zero,notMem_empty⟩,
        fun t ht => ⟨_,omega_succ ht,succ_iff.mpr rfl⟩⟩,?_,sep_iff.mpr m.sep,repl_iff.mpr m.repl⟩
    intro x _ ne
    let t : Set Z := {y | y ∈ x}
    have h : t.Nonempty := ne
    exact ⟨ZFSet.mem_wf.min t h,ZFSet.mem_wf.min_mem t h,
      fun z hz => ZFSet.mem_wf.not_lt_min t hz⟩

theorem choice_iff : Sieve.AC (Sieve.inside W) ↔ ChoiceIn W := by
  constructor
  · intro h a ha u
    obtain ⟨f,g,k⟩ := h a ha u
    have i : Sieve.maps (Sieve.inside W) f a (⋃₀ a) := by
      refine ⟨g,fun x y hy => ?_⟩
      obtain ⟨p,hp,e⟩ := hy
      obtain ⟨i,j,hi,ep⟩ := g.2.1 _ hp
      have hix := (pair_inj.mp ((pair_iff.mp ep).symm.trans (pair_iff.mp e))).1
      exact mem_sUnion.mpr ⟨x,hix ▸ hi,k _ _ ⟨p,hp,e⟩⟩
    exact ⟨f,g.1,(maps_iff.mp i).2,fun _ _ _ hx => k _ _ (at_iff.mpr hx)⟩
  · intro h a ha u
    obtain ⟨f,hf,g,k⟩ := h a ha u
    exact ⟨f,((maps_iff (M := Sieve.inside W)).mpr ⟨hf,g⟩).1,
      fun x y hy => k x (pair_mem_prod.mp (g.1 (at_iff.mp hy))).1 y (at_iff.mp hy)⟩

theorem zfc_iff : Sieve.ZFC (Sieve.inside W) ↔ ModelsZFC W := and_congr zf_iff choice_iff

theorem dc_iff (m : ModelsZF W) : Sieve.DC (Sieve.inside W) ↔ Forcing.DC W := by
  simp only [Sieve.DC,at_iff,play_iff m,empty_iff,succ_iff,Sieve.inside]
  constructor
  · intro h X hx R hr u a
    obtain ⟨s,⟨hs,f,rfl⟩,⟨e,rfl,he⟩,k⟩ := h X R hx hr u _ a.property
    have eq (n : ℕ) : pair (natZ n) (f n).val ∈ playZ f := (seqZ_apply _ _ _).mpr rfl
    refine ⟨f,hs,Subtype.ext ?_,fun i => k _ _ _ _ (natZ_step i) (eq i) (eq (i+1))⟩
    apply (seqZ_apply (fun i => (f i).val) 0 _).mp
    simpa [natZ,playZ] using he
  · intro h X R hx hr u a ha
    obtain ⟨f,hf,e,k⟩ := h X hx R hr u ⟨a,ha⟩
    refine ⟨playZ f,⟨hf,f,rfl⟩,⟨∅,rfl,?_⟩,?_⟩
    · have hh := (seqZ_apply (fun i => (f i).val) 0 a).mpr (congrArg Subtype.val e)
      simpa [playZ,natZ] using hh
    · rintro i j x y rfl p q
      obtain ⟨n,rfl⟩ := omegaZ_cases (pair_mem_prod.mp ((play_isFunc f).1 p)).1
      rw [←natZ_step] at q
      rw [←(seqZ_apply (fun i => (f i).val) _ _).mp p,
        ←(seqZ_apply (fun i => (f i).val) _ _).mp q]
      exact k n

end
end SieveTransport
