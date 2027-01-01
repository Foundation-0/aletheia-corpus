import V3Reflection.Instructions
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


def Output (M w T x t F G H : Z) :=
  ∀ r ∈ M, r ∈ H ↔ ∃ a ∈ w, ∃ b ∈ w, r = pair a b ∧ Row M w T x t F G a b

theorem output_code (w t x i f g h : ι) :
    Expressible (fun M v => Output M (v w) (v t) (v x) (v i) (v f) (v g) (v h)) := by
  unfold Output
  apply Expressible.univ
  apply Expressible.iff (by firstOrder)
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply row_code

theorem output_eq (m : ModelsZF M) (h : H ∈ M) :
    Output M W₀ (numTable M) x t F G H ↔ compute M x t F G = H := by
  constructor
  · intro d
    ext r
    rw [compute,mem_sep]
    constructor
    · rintro ⟨a,b,c,d',e,rfl,k⟩
      exact (d _ (m.trans _ (m.product m.omega_mem m.omega_mem) a)).mpr
        ⟨_,c,_,e,rfl,(row m c e).mpr k⟩
    intro k
    obtain ⟨_,u,_,v,rfl,l⟩ := (d _ (m.trans _ h k)).mp k
    exact ⟨pair_mem_prod.mpr ⟨u,v⟩,_,u,_,v,rfl,(row m u v).mp l⟩
  rintro rfl r _
  rw [compute,mem_sep]
  exact ⟨by rintro ⟨_,_,u,_,v,rfl,l⟩; exact ⟨_,u,_,v,rfl,(row m u v).mpr l⟩,
    by rintro ⟨_,u,_,v,rfl,l⟩; exact ⟨pair_mem_prod.mpr ⟨u,v⟩,_,u,_,v,rfl,(row m u v).mp l⟩⟩

def Complete (M w T x C : Z) :=
  (∃ e ∈ C, ∀ a ∈ e, ¬ a = a) ∧
    ∀ i ∈ w, ∀ F ∈ C, ∀ G ∈ C, ∃ H ∈ C, Output M w T x i F G H

theorem complete_code (w t x c : ι) :
    Expressible (fun M v => Complete M (v w) (v t) (v x) (v c)) := by
  unfold Complete
  apply Expressible.conj (by firstOrder)
  iterate 3 apply Expressible.boundedAll
  apply Expressible.bounded
  apply output_code

def tables (M x : Z) := im W₀ (Machine.decode M x)
theorem tables_mem (m : ModelsZF M) (i : x ∈ M) : tables M x ∈ M :=
  im_mem m m.omega_mem (decode_fn m i)

theorem in_tables :
    F ∈ tables M x ↔ ∃ n : ℕ, Machine.decode M x (natZ n) = F := by
  rw [tables,im,mem_range]
  constructor
  · rintro ⟨⟨v,h⟩,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact ⟨n,rfl⟩
  rintro ⟨n,rfl⟩
  exact ⟨⟨_,natZ_in_omega _⟩,rfl⟩

theorem tables_complete (m : ModelsZF M) (i : x ∈ M) :
    Complete M W₀ (numTable M) x (tables M x) := by
  refine ⟨⟨∅,in_tables.mpr ⟨0,decode_zero m⟩,fun _ h => (notMem_empty _ h).elim⟩,?_⟩
  intro t j F u G v
  obtain ⟨t,rfl⟩ := omegaZ_cases j
  obtain ⟨a,rfl⟩ := in_tables.mp u
  obtain ⟨b,rfl⟩ := in_tables.mp v
  have e : Machine.decode M x (natZ (index t a b)) ∈ tables M x := in_tables.mpr ⟨_,rfl⟩
  exact ⟨_,e,(output_eq m (m.trans _ (tables_mem m i) e)).mpr (decode_eq m i t a b).symm⟩

theorem least_tables (m : ModelsZF M) (i : x ∈ M) (c : C ∈ M)
    (q : Complete M W₀ (numTable M) x C) : tables M x ⊆ C := by
  intro H h
  obtain ⟨n,rfl⟩ := in_tables.mp h
  clear h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      obtain ⟨l,e,f⟩ := q.1
      have a : l = ∅ := by
        ext y
        exact iff_of_false (fun b => f y b rfl) (notMem_empty _)
      rwa [decode_zero m,← a]
    | succ n =>
      obtain ⟨t,a,b,z⟩ := index_cases n
      rw [z] at ih ⊢
      obtain ⟨F,j,k⟩ := q.2 _ (natZ_in_omega t) _ (ih a (below t a b).1) _ (ih b (below t a b).2)
      rw [decode_eq m i,(output_eq m (m.trans _ c j)).mp k]
      exact j

def Reduction (M w T x y : Z) :=
  ∃ r ∈ M, (∀ k ∈ w, k ∈ r ↔ ¬ ∃ i ∈ w, ∃ j ∈ w, pair i j ∈ x ∧ Triple M T i j k) ∧
    (∀ a ∈ r, a ∈ w) ∧ ∀ C ∈ M, Complete M w T r C → ∃ F ∈ C, ∀ z ∈ y, z ∈ F

theorem reduction_code (w t x y : ι) :
    Expressible (fun M v => Reduction M (v w) (v t) (v x) (v y)) := by
  unfold Reduction Triple
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by firstOrder)
  apply Expressible.univ
  apply Expressible.impl (complete_code _ _ _ _) (by firstOrder)

theorem tape_recursive (m : ModelsZF M) (p : Stream) :
    TuringReducible (Boundary.oracle (tape M (playZ p))) (oracle p) := by
  have d : Nat.Primrec (fun i => if i.unpair.1 = i.unpair.2 then 0 else 1) :=
    Primrec.nat_iff.mp (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1))
  have o : Nat.RecursiveIn {oracle p} (oracle p) := .oracle _ rfl
  apply RecursiveIn.iff_nat.mpr
  apply (d.recursiveIn.comp ((o.comp .left).pair .right)).of_eq
  intro n
  obtain ⟨i,j,rfl⟩ : ∃ i j, Nat.pair i j = n := ⟨_,_,Nat.pair_unpair n⟩
  have q := tape_zero m p i j
  simp [Seq.seq,Boundary.oracle,show (Part.some i >>= oracle p) = oracle p i from Part.bind_some _ _,oracle,← q]
  unfold Boundary.bit
  split <;> rfl

theorem reduced (m : ModelsZF M) (i : x ∈ reals M) (j : y ∈ reals M) :
    Reduction M W₀ (numTable M) x y ↔ Computes x y := by
  obtain ⟨p,a,rfl⟩ := as_play i
  obtain ⟨q,b,rfl⟩ := as_play j
  have d := tape_mem m a
  constructor
  · rintro ⟨r,l,u,v,h⟩
    have e : r = tape M (playZ p) := by
      ext z
      rw [tape,mem_sep]
      have t (k : z ∈ W₀) : z ∈ r ↔
          ¬ ∃ i ∈ W₀, ∃ j ∈ W₀, pair i j ∈ playZ p ∧ num M i j = z := by
        rw [u _ k]
        exact not_congr (exists_congr fun _ => and_congr_right fun i => exists_congr fun _ =>
          and_congr_right fun j => and_congr Iff.rfl (triple m i j))
      exact ⟨fun z => ⟨v _ z,(t (v _ z)).mp z⟩,fun z => (t z.1).mpr z.2⟩
    subst r
    obtain ⟨F,g,k⟩ := h _ (tables_mem m d) (tables_complete m d)
    obtain ⟨n,rfl⟩ := in_tables.mp g
    obtain ⟨f,t,b⟩ := sound m d n
    have e : f = oracle q := by
      funext i
      apply Part.eq_some_iff.mpr
      exact (b _ _).mp (k _ ((at_nat q i).mpr (val_spec _).symm))
    exact ⟨_,_,rfl,rfl,e ▸ (show TuringReducible f _ from RecursiveIn.iff_nat.mpr t).trans
      (tape_recursive m p)⟩
  intro h
  refine ⟨_,d,?_,fun _ k => (mem_sep.mp k).1,?_⟩
  · intro k z
    rw [tape,mem_sep,and_iff_right z]
    exact not_congr (exists_congr fun _ => and_congr_right fun i => exists_congr fun _ =>
      and_congr_right fun j => and_congr Iff.rfl (triple m i j).symm)
  intro C c r
  obtain ⟨n,k⟩ := index_of m a h
  refine ⟨_,least_tables m d c r (in_tables.mpr ⟨n,rfl⟩),?_⟩
  intro z u
  obtain ⟨i,rfl⟩ := mem_range.mp u
  change pair (natZ i) (q i).val ∈ _
  rw [← val_spec (q i)]
  exact (k _ _).mpr (Part.mem_some _)

end
end V3Reflection
