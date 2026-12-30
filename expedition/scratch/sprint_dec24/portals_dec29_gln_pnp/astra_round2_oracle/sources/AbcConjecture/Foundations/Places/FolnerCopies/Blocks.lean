module

public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus

@[expose] public section

noncomputable section
namespace AbcFoundations.FolnerCopies

private theorem fine_iff {I : Finset Name} {ω ω' : Omega Name} : fine I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem off_iff {I : Finset Name} {ω ω' : Omega Name} : off I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure Carries (g : Equiv.Perm (Omega Name)) (I B : Finset Name) : Prop where
  moves : (fine I).move g = fine B
  moves_off : (off I).move g = off B

namespace Carries
variable {g g' : Equiv.Perm (Omega Name)} {I B B' : Finset Name}

theorem mul (h' : Carries g' B B') (h : Carries g I B) : Carries (g' * g) I B' :=
  ⟨by rw [Var.move_mul, h.moves, h'.moves], by rw [Var.move_mul, h.moves_off, h'.moves_off]⟩

theorem inv (h : Carries g I B) : Carries g⁻¹ B I :=
  ⟨by rw [← h.moves, ← Var.move_mul, inv_mul_cancel, Var.move_one],
    by rw [← h.moves_off, ← Var.move_mul, inv_mul_cancel, Var.move_one]⟩

theorem isOn (h : Carries g I B) {x : LeveledPartitionParty Name} (hx : x.IsOn I) : (x.move g).IsOn B := hx.move h.moves h.moves_off

theorem agree_iff (h : Carries g I B) {ω ω' : Omega Name} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← fine_iff, ← fine_iff, ← h.moves]
  change fine I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end Carries

section Swap
variable {u : Equiv.Perm (Omega Name)} {B B' : Finset Name}

private def swapFun (u : Equiv.Perm (Omega Name)) (B B' : Finset Name) (ω : Omega Name) : Omega Name :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem swapFun_right {n : Name} (hn : n ∈ B') (ω : Omega Name) : swapFun u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem swapFun_left (hd : Disjoint B B') {n : Name} (hn : n ∈ B) (ω : Omega Name) :
    swapFun u B B' ω n = u⁻¹ ω n := by
  rw [swapFun, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem swapFun_off {n : Name} (hn : n ∉ B) (hn' : n ∉ B') (ω : Omega Name) :
    swapFun u B B' ω n = ω n := by
  rw [swapFun, ite_eq_right hn', ite_eq_right hn]

private theorem swapFun_involutive (hu : Carries u B B') (hd : Disjoint B B') :
    Function.Involutive (swapFun u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [swapFun_right hn', hu.agree_iff.2 (fun m hm => swapFun_left hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [swapFun_left hd hn, hu.inv.agree_iff.2 (fun m hm => swapFun_right hm ω) n hn]
    simp
  · rw [swapFun_off hn hn', swapFun_off hn hn']

theorem Carries.exists_renaming (hu : Carries u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : LeveledPartitionParty Name, x.IsOn B → x.move h = x.move u := by
  have inv := swapFun_involutive hu hd
  have on : ∀ Y : Var Name, Y.IsVariableOn B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have near : ∀ ω, Y (swapFun u B B' ω) (u⁻¹ ω) := fun ω => hY (fine_iff.2 fun n hn => swapFun_left hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (near ω)) (Y.trans' e (near ω')),
      fun e => Y.trans' (near ω) (Y.trans' e (Y.symm' (near ω')))⟩
  have away : (off B).move inv.toPerm = off B' := by
    ext ω ω'
    change off B (swapFun u B B' ω) (swapFun u B B' ω') ↔ _
    rw [off_iff, off_iff]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.agree_iff.1 (fun m hm => ?_) n hn
        simpa only [swapFun_right hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [swapFun_off hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [swapFun_right hn', swapFun_right hn']
        exact hu.agree_iff.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [swapFun_off hn hn', swapFun_off hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => off_iff.2 fun n hn => ?_, fun ω ω' e => fine_iff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact swapFun_off hn.1 hn.2 ω
  · rw [fine_iff] at e
    change swapFun u B B' ω n = swapFun u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [swapFun_left hd hn, swapFun_left hd hn]
      exact hu.inv.agree_iff.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [swapFun_right hn, swapFun_right hn]
      exact hu.agree_iff.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [LeveledPartitionParty.move, LeveledPartitionParty.move, hx.neg t ht, Var.move_inf, Var.move_inf, away, hu.moves_off,
        on (x.read B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (Omega Name)} {B B' : A → Finset Name}

private theorem exists_renaming_of_disjoint (hu : ∀ a ∈ s, Carries (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : LeveledPartitionParty Name, x.IsOn (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, ren, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, ren₀, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).exists_renaming (hd a (Finset.mem_insert_self _ _))
    have apart : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (ren₀.mono Finset.subset_union_left).mul (ren.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [LeveledPartitionParty.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.move_of_disjoint ren, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (apart c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).isOn hx).move_of_disjoint ren₀ ((apart b hb').mono_right Finset.subset_union_right)

theorem exists_renaming_blocks (hu : ∀ a ∈ s, Carries (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x : LeveledPartitionParty Name, x.IsOn (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, fresh, fix⟩ := exists_swap (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, ren, -, carry⟩ := exists_renaming_of_perm σ (fun n => congrArg (· + 2) (size n)) _ fix
  have apart : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    fresh.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, renh, e⟩ := exists_renaming_of_disjoint (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => Carries.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => apart a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, apart a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(apart b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, IsRenaming.mul ⟨_, ren.inv⟩ ⟨_, renh⟩, fun a ha x hx => ?_⟩
  rw [LeveledPartitionParty.move_mul, e a ha x hx, ← LeveledPartitionParty.move_mul, inv_mul_cancel_left]

def IsCopy (φ : LeveledPartitionParty Name → LeveledPartitionParty Name) (I B : Finset Name) : Prop :=
  ∃ g, IsRenaming g ∧ Carries g I B ∧ ∀ x : LeveledPartitionParty Name, x.IsOn I → φ x = x.move g

namespace IsCopy
variable {φ φ' : LeveledPartitionParty Name → LeveledPartitionParty Name} {I B B' : Finset Name} {x : LeveledPartitionParty Name}

theorem isOn (h : IsCopy φ I B) (hx : x.IsOn I) : (φ x).IsOn B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.isOn hx

theorem norm (h : IsCopy φ I B) (hx : x.IsOn I) : (φ x).norm = x.norm :=
  let ⟨_, ren, _, e⟩ := h
  e x hx ▸ LeveledPartitionParty.Plus.norm_move ⟨I, hx⟩ ren

theorem comp (h' : IsCopy φ' B B') (h : IsCopy φ I B) : IsCopy (fun x => φ' (φ x)) I B' :=
  let ⟨g, ren, carry, e⟩ := h
  let ⟨g', ren', carry', e'⟩ := h'
  ⟨g' * g, ren'.mul ren, carry'.mul carry, fun x hx => by
    rw [LeveledPartitionParty.move_mul, ← e x hx, ← e' _ (h.isOn hx)]⟩
end IsCopy

theorem isCopy_copy (c : ℕ) (I : Finset Name) : IsCopy (LeveledPartitionParty.copy c) I (I.image (Name.emb c)) :=
  let ⟨g, fine, off, e⟩ := exists_renaming_copy c I
  ⟨g.1, g.2, ⟨fine, off⟩, e⟩

theorem isCopy_move {m : ℕ} (c : Copies m) (j : Fin m) (k : Fin (c.q j)) :
    IsCopy (LeveledPartitionParty.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.moves j k, c.moves_off j k⟩, fun _ _ => rfl⟩

theorem exists_renaming_copies {I : A → Finset Name} {φ φ' : A → LeveledPartitionParty Name → LeveledPartitionParty Name}
    (h : ∀ a ∈ s, IsCopy (φ a) (I a) (B a)) (h' : ∀ a ∈ s, IsCopy (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x : LeveledPartitionParty Name, x.IsOn (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ carry' e' using h'
  obtain ⟨r, ren, hr⟩ := exists_renaming_blocks (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (carry' a ha).mul (carry a ha).inv) hB hB'
  refine ⟨r, ren, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).isOn hx), ← LeveledPartitionParty.move_mul, inv_mul_cancel_right, e' a ha x hx]

end AbcFoundations.FolnerCopies
