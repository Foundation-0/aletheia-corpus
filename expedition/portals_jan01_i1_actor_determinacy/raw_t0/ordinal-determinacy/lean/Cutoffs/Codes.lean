import Cutoffs.Binary
import Cutoffs.Sections

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

local notation "C" => CountableIn

theorem copy_image (m : ModelsZF D) (hx : X ∈ D) : ImageOf D X X :=
  image_fn m hx (f := id) (Tm.var ()) (fun _ a => a) (fun _ a => ⟨_,a,rfl⟩)

theorem subset_codes (m : ModelsZF D) (hx : X ∈ D) (h : Two X) :
    ImageOf D (sequences D X) (C D X) := by
  classical
  have w := m.omega_mem
  have t := sequences_in m hx
  have c := countable_in m hx
  have ab := joint_codes m hx (letters m hx) (copy_image m t)
  obtain ⟨x,a,y,b,ne⟩ := h
  have ha := m.trans _ hx a
  let q (i s : Z) := X.sep fun z => i = x ∧ ∃ j ∈ omegaZ, ev s j = z
  apply total m t c ⟨_,empty_small m⟩
  refine ab.lists.chain ?_ m t (m.product hx t) c
  apply by_pairs m hx t c (f := q) (by unfold q; model)
  intro S r
  obtain ⟨hs,l⟩ := countable_parts r
  by_cases d : S.Nonempty
  · obtain ⟨F,hf,f,s⟩ := total m w hs d (lists_of_count r m)
    have old : F ∈ sequences D X := word_sub l (word.mpr ⟨hf,f⟩)
    refine ⟨_,a,F,old,?_⟩
    ext z
    unfold q
    rw [mem_sep]
    exact ⟨fun ⟨_,_,_,k,e⟩ => e ▸ value f k,fun v => ⟨l v,rfl,s _ v⟩⟩
  refine ⟨_,b,_,constant_word m hx a,?_⟩
  ext z
  exact iff_of_false (fun e => ne.symm (mem_sep.mp e).2.1) (fun e => d ⟨_,e⟩)

theorem ordinal_codes (m : ModelsZF D) (hx : X ∈ D) (h : Two X) (k : OmegaOne D K) :
    ImageOf D (sequences D X) K :=
  ImageOf.comp m (sequences_in m hx) (binary m hx h) (omega_image m k)

theorem position_codes (m : ModelsZF D) (hx : X ∈ D) (h : Two X) (k : OmegaOne D K) :
    ImageOf D (sequences D X) (prod (C D X) K) :=
  joint_codes m hx (subset_codes m hx h) (ordinal_codes m hx h k)

theorem tagged_letters (m : ModelsZF D) (hx : X ∈ D) (h : Two X) :
    ImageOf D (sequences D X) (prod omegaZ X) := by
  have w := m.omega_mem
  have t : ImageOf D (Cantor D) omegaZ :=
    total m (cantor_mem m) w ⟨_,natZ_in_omega 0⟩
      ((Lists.idle m (cantor_mem m)).adjust (fun _ a => a)
        (fun _ a => mem_powers.mpr ⟨m.trans _ w a,(isOrdinal_toZFSet _).subset_of_mem a⟩))
  exact joint_codes m hx (ImageOf.comp m (sequences_in m hx) (binary m hx h) t) (letters m hx)

theorem letters_from_infinite
    (inf : Ordinal.omega0 ≤ β) : Two β.toZFSet := by
  have l : omegaZ ⊆ β.toZFSet := sub inf
  exact ⟨_,l (natZ_in_omega 0),_,l (natZ_in_omega 1),fun e => Nat.zero_ne_one (natZ_inj.mp e)⟩

theorem nextcount (m : ModelsZF D) (c : CardinalIn D β) (big : Ordinal.omega0 < β)
    (n : Next D β ν) (u : FineMeasure D β.toZFSet U)
    (h : Intrinsic.R D (C D β.toZFSet) U ν.toZFSet) :
    ImageOf D (sequences D β.toZFSet) ν.toZFSet := by
  obtain ⟨K,k⟩ := first_uncountable m
  exact ImageOf.comp m (sequences_in m c.1)
    (position_codes m c.1 (letters_from_infinite big.le) k)
    (next_positions m c.1 n u k h)

end
end UniversalDet.Cutoffs
