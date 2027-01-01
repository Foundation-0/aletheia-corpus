import Foundations.CopyReflect

/-! The generation condition and the power-set graph are both
inherited by a shift in the sample. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Generated (W Q D J G : Z) := ∀ x ∈ D, ∃ F ∈ Q, UniqueValues F ∧
  ∃ a ∈ J, ∃ B ∈ W, pair F B ∈ G ∧ pair a x ∈ B

theorem generated (t : W.IsTransitive) (g : graphOn Q j ∈ W) :
    Generated W Q D J (graphOn Q j) ↔ Generates Q D J j := by
  constructor
  · intro h x i
    obtain ⟨_,a,u,_,b,_,_,e,l⟩ := h _ i
    obtain rfl := (pair_graphOn.mp e).2
    exact ⟨_,a,u,_,b,l⟩
  intro h x i
  obtain ⟨F,a,u,_,b,l⟩ := h _ i
  have e : pair F (j F) ∈ graphOn Q j := pair_graphOn.mpr ⟨a,rfl⟩
  exact ⟨_,a,u,_,b,_,snd_in t (t _ g e),e,l⟩

theorem unique_code (i : ι) : Expressible (fun _ v => UniqueValues (v i)) :=
  ⟨.uniqueValues i,fun _ t S v h => Form.sat_unique t S v i (h i)⟩

theorem reflect_gen (e : Elementary (fun _ => False) H T ρ)
    (h : H.IsTransitive) (t : T.IsTransitive) (q : Q ∈ H) (d : D ∈ H) (l : J ∈ H)
    (g : graphOn Q k ∈ H) (b : ρ (graphOn Q k) = graphOn (ρ Q) j)
    (a : Generates (ρ Q) (ρ D) (ρ J) j) : Generates Q D J k := by
  have c : Expressible (fun W (v : Fin 4 → Z) => Generated W (v 0) (v 1) (v 2) (v 3)) := by
    unfold Generated
    apply Expressible.boundedAll
    apply Expressible.bounded
    apply Expressible.conj (unique_code _)
    firstOrder
  apply (generated h g).mp
  apply (c.transfer e h t ![Q,D,J,graphOn Q k]
    (by intro i; fin_cases i; exact q; exact d; exact l; exact g)).mpr
  change Generated T (ρ Q) (ρ D) (ρ J) (ρ (graphOn Q k))
  rw [b]
  exact (generated t (b ▸ e.maps g)).mpr a

theorem reflect_shift (e : Elementary (fun _ => False) H T ρ)
    (h : ModelsZF H) (t : T.IsTransitive) (q : Q ∈ H) (r : R ∈ H) (d : D ∈ H)
    (i : I ∈ H) (l : J ∈ H) (g : G ∈ H) (b : ρ G = graphOn (ρ Q) j)
    (s : Shift (ρ Q) (ρ R) (ρ D) (ρ I) (ρ J) j) :
    ∃ k, G = graphOn Q k ∧ Shift Q R D I J k := by
  obtain ⟨k,rfl,v,f⟩ := reflect_graph e h.trans t q d g b s.elem
  have u := down_inner e h.trans t q s.source
  have w := down_inner e h.trans t r s.host
  have a := down_inner e h.trans t d s.target
  have lo := (e.mem i q).mpr s.lo
  have hi := (e.mem l r).mpr s.hi
  have mid := (e.mem i l).mpr s.mid
  have ir := w.1.trans _ hi mid
  have eq := restriction e h.trans t q
  have er := restriction e h.trans t r
  have m : ambient Q I ∈ Q := u.1.power _ lo
  have n : ambient R J ∈ R := w.1.power _ hi
  have z := h.trans _ q m
  have p := power eq u.1 s.source.1 lo
  have y := power er w.1 s.host.1 hi
  have sub : ambient Q I ⊆ Q := fun _ l => (mem_inter.mp l).2
  have rg := h.restrictGraph g z sub
  have x := restrict_image e h t q z sub g b
  rw [p] at x
  have same := Hull.inject e z (h.trans _ r (w.1.power _ ir))
    (p.trans (s.same.trans (power er w.1 s.host.1 ir).symm))
  have act := (encodes_iff e h.trans t z (h.trans _ r n) rg).mpr (by
    rw [p,y,x]
    exact encode s.act)
  obtain ⟨_,c,act'⟩ := decode act
  refine ⟨k,rfl,u,w,a,lo,mid,hi,(level e h t i).mpr s.dom,
    (rich er w.1 s.host.1.trans hi).mpr s.cod,same,v,
    Copy.congr act' ?_,(e.mem rg r).mpr (x.symm ▸ s.graph),?_,
    Hull.inject e (h.trans _ d (v.maps lo)) l ((f _ lo).trans s.support),
    reflect_gen e h.trans t q d l g b s.gen⟩
  · intro x a
    have d : pair x (k x) ∈ graphOn (ambient Q I) k := pair_graphOn.mpr ⟨a,rfl⟩
    rw [c] at d
    exact (pair_graphOn.mp d).2.symm
  intro x j
  have u' := u.1.trans _ lo j
  have t' := h.trans _ q u'
  exact Hull.inject e (h.trans _ d (v.maps u')) t'
    ((f _ u').trans (s.fixed _ ((e.mem t' i).mp j)))

end
end UniversalDet.Foundations.Copy
