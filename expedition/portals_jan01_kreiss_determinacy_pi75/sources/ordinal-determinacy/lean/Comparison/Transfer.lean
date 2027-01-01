import Comparison.Ketonen

/-! §4. Two ranks and their substructures stay separate.
Neither a nor b has to be in M. No witness from the small hull is
inserted into the environment for the last reflection. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {G : Z}

def Controlled (I M B b : Z) :=
  ∀ z ∈ B, z.IsOrdinal → ∃ f ∈ M, ∃ R, R.IsOrdinal ∧ IsFunc I R f ∧ pair b z ∈ f

structure Context (D I Y M : Z) : Prop where
  zf : ModelsZF D
  ord : I.IsOrdinal
  sub : Y ⊆ D
  large : Hull M Y
  domain : I ∈ M
  algebra : powers D I ∈ M
  family : measures D I ∈ M

namespace Context
variable (c : Context D I Y M)
include c

theorem old (hx : A ∈ M) : A ∈ D := c.sub (c.large.sub hx)

theorem complement (ha : A ∈ M) : I \ A ∈ M := by
  have t : I \ A ∈ powers D I := mem_powers.mpr
    ⟨c.zf.difference (c.old c.domain) (c.old ha),fun _ h => (mem_sdiff.mp h).1⟩
  exact c.large.diff c.domain ha (c.large.trans _ (c.large.sub c.algebra) t)

theorem realizes (u : IsMeasure D I U) (ha : a ∈ I)
    (hit : ∀ A ∈ M, A ∈ U → a ∈ A) : Realizes I M U a := by
  refine ⟨ha,fun A hA sub => ⟨?_,hit A hA⟩⟩
  intro h
  exact (u.decides A (mem_powers.mpr ⟨c.old hA,sub⟩)).resolve_right
    (fun k => (mem_sdiff.mp (hit _ (c.complement hA) k)).2 h)

theorem captured (small : Hull B X) (alg : powers D I ∈ X)
    (extend : M ∩ X ⊆ B) (hb : b ∈ B) (bi : b ∈ I) (lt : a ∈ b)
    (ra : Realizes I M U a) (rt : Realizes I B T a) :
    b ∈ T ∧ ∀ A ∈ M, A ∈ powers D I → (A ∈ U ↔ A ∩ b ∈ T) := by
  have bs := c.ord.subset_of_mem bi
  refine ⟨(rt.2 _ hb bs).mp lt,?_⟩
  intro A hA k
  have hB := extend (mem_inter.mpr ⟨hA,small.trans _ alg k⟩)
  have t : A ∩ b ∈ powers D I := mem_powers.mpr
    ⟨c.zf.intersection (c.old hA) (c.zf.trans _ (c.old c.domain) bi),
      fun _ h => bs (mem_inter.mp h).2⟩
  have h := small.inter hB hb (small.trans _ alg t)
  rw [← ra.2 A hA (mem_powers.mp k).2,← rt.2 _ h (mem_powers.mp t).2,mem_inter,
    and_iff_left lt]

theorem lift (hu : U ∈ M) (hv : V ∈ M) (v : IsMeasure D I V)
    (rb : Realizes I M V b) (hf : F ∈ M) (fn : IsFunc I (measures D I) F)
    (atb : pair b T ∈ F)
    (agree : ∀ A ∈ M, A ∈ powers D I → (A ∈ U ↔ A ∩ b ∈ T)) :
    Ketonen D I U V := by
  refine ⟨F,c.old hf,fn,c.large.all_tests v c.domain c.family hf hu hv c.algebra ?_⟩
  intro A hA testA
  have oldSet := c.large.test_mem c.zf c.sub c.domain c.family hf hA c.algebra
  exact (agree A hA testA).trans ((test_iff fn atb).symm.trans (rb.2 _ oldSet sep_subset))

theorem compare (hu : U ∈ M) (hv : V ∈ M) (u : IsMeasure D I U) (v : IsMeasure D I V)
    (idx : Index (measures D I) G d) (hd : d ∈ M) (hg : G ∈ M)
    (box : powers D (prod I (measures D I)) ∈ M)
    (ra : Realizes I M U a) (rb : Realizes I M V b) (lt : a ∈ b)
    (small : Hull B X) (alg : powers D I ∈ X) (extend : M ∩ X ⊆ B)
    (hb : b ∈ B) (di : d ∈ B) (ctl : Controlled I M B b)
    (ht : T ∈ B) (tU : IsMeasure D I T) (rt : Realizes I B T a) :
    Ketonen D I U V := by
  obtain ⟨k,hk,p⟩ := (isFunc_iff.mp idx.fn).2.2 _ (measures_iff.mpr tU)
  have hkb := small.entry di ht (isFunc_iff.mp idx.fn).2.1 p
  obtain ⟨f,hf,R,_,fn,q⟩ := ctl k hkb (idx.ord.mem hk)
  have inside := c.large.decode_mem c.zf c.sub c.domain c.family hg hd hf hu box
  have good := idx.decode_fn (I := I) (isFunc_iff.mp fn).2.1 (measures_iff.mpr u)
  have atb := decode_value (U := U) rb.1 (measures_iff.mpr tU) (show Reads G d f b T from ⟨k,hk,q,p⟩)
  exact c.lift hu hv v rb inside good atb
    (c.captured small alg extend hb rb.1 lt ra rt).2

end Context

end
end UniversalDet.TA
