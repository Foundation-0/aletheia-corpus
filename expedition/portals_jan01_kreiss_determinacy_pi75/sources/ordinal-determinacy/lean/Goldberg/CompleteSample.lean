import Goldberg.RosterSmall

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

theorem named_doublets (m : ModelsZF D) (h : Hull B Y) (w : omegaZ ∈ B)
    (g : graphOn (Cantor D) (ev G) ∈ B) : HasDoublets (B ∩ Cantor D) := by
  intro i a j b
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  obtain ⟨k,rfl⟩ := omegaZ_cases b
  have e := real_doublets m _ a _ b
  have u := h.trans _ (h.sub g) (pair_graphOn.mpr ⟨e,rfl⟩)
  have p : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v (some 0) ∈ v none ∧ v (some 1) ∈ v none ∧
        ∀ x ∈ v none, x = v (some 0) ∨ x = v (some 1)) := by firstOrder
  refine mem_inter.mpr ⟨h.unique p ![natZ n,natZ k]
    (by intro i; fin_cases i; exact h.nat w n; exact h.nat w k) (fst_in h.trans u) ?_,e⟩
  intro x _
  change (natZ n ∈ x ∧ natZ k ∈ x ∧ ∀ z ∈ x, z = natZ n ∨ z = natZ k) ↔ _
  constructor
  · rintro ⟨i,j,l⟩
    ext y
    rw [mem_pair]
    exact ⟨l _,fun t => t.elim (fun q => q.symm ▸ i) (fun q => q.symm ▸ j)⟩
  rintro rfl
  exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ t => mem_pair.mp t⟩

theorem FullBook.sample_closed (o : FullBook D φ dd key z R M G) (m : ModelsZF D) (dc : DC D)
    (a : A ∈ CountableIn D (Cantor D)) :
    ∃ I H, A ⊆ I ∧ NameClosed D I ∧ HasDoublets I ∧ Sampled D dd key z M G I H := by
  obtain ⟨Y,_,_,_,_,_,⟨B,b,k,h⟩,p⟩ := Language.elementary_stage m dc m.empty
    (o.sample_prepare m dc a)
  obtain ⟨v,u,j,l,t,s,r,w,c,g,d⟩ := p _ b k h
  have i : B ∩ Cantor D ∈ D := by
    have f := (countable_parts b).1
    have e := m.power _ m.omega_mem
    exact (show Fn D (fun x => x ∩ Cantor D) by unfold Cantor; model).val f
  have y : B ∩ Cantor D ⊆ Cantor D := fun _ e => (mem_inter.mp e).2
  have y' : B ∩ Cantor D ⊆ B := fun _ e => (mem_inter.mp e).1
  have q (x) (e : x ∈ Cantor D) : x ∈ M :=
    o.read.first.trans _ o.read.first.seed (o.seed.symm ▸ e)
  refine ⟨B ∩ Cantor D,B ∩ M,fun _ e => mem_inter.mpr ⟨u e,(countable_parts a).2 e⟩,
    hull_closed_names m h c w,named_doublets m h w g,subset_count m b i y' y,v,?_,o.simple _ y (hull_closed_names m h c w),?_⟩
  · refine ⟨mem_inter.mpr ⟨s,o.read.seed⟩,mem_inter.mpr ⟨t,o.read.high⟩,
      mem_inter.mpr ⟨l,o.read.domain⟩,mem_inter.mpr ⟨j,o.read.history⟩,
      mem_inter.mpr ⟨r,q _ o.input⟩,mem_inter.mpr ⟨w,o.read.first.trans _ o.read.first.seed
        o.read.numbers⟩,?_,?_⟩
    · intro x e
      exact mem_inter.mpr ⟨hull_eval h d (y' e) (y e),q _ (o.param (y e))⟩
    intro x e e'
    exact hull_preimage h d (mem_inter.mp e).1 (o.read.onto _ e')
  intro x
  refine ⟨fun e => hull_preimage h g (mem_inter.mp e).1 (o.allValues _ (mem_inter.mp e).2),?_⟩
  rintro ⟨_,e,rfl⟩
  exact mem_inter.mpr ⟨hull_eval h g (y' e) (y e),o.val (y e)⟩

theorem FullBook.examine_sample (o : FullBook D φ (alphabet D) (flagKey D) z R M G)
    (m : ModelsZF D) (dc : DC D) (b : HasDoublets (roster N))
    (c : NameClosed D (roster N)) (s : Sampled D (alphabet D) (flagKey D) z M G (roster N) H)
    (n : N ∈ D) (r : S ∈ D) (q : agreesOn N S R) : examine D φ z N S := by
  obtain ⟨_,k⟩ := countable_parts s.count
  exact account_examine m dc n r c k (o.restrict m s r q) b
end
end VerificationMaster.Goldberg
