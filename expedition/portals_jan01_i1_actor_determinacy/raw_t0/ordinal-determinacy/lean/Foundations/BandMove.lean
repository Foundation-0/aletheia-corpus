import Foundations.BandTrim

/-! Use a small power-set map available inside a rank of the host.
The resulting full shift also meets the generation and agreement
conditions needed to copy its restrictions. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

structure Move (M Q R D I J : Z) (j : Z → Z) : Prop where
  step : Lift.Step M Q R I J D j
  shift : Copy.Shift Q R D I J j

theorem generated {π : Lift.Point Q I J → Z} (d : Lift.Values Q I R J j D π) :
    Copy.Generates Q D J d.shift := by
  intro x h
  obtain ⟨⟨f,_,i⟩,rfl⟩ := (d.range _).mp h
  exact ⟨_,f.member,isFunc_unique f.fn,_,i,d.application f i⟩

theorem build (m : ModelsZFC M) (q : ModelsZFC Q) (r : ModelsZFC R) (u : Q ∈ M)
    (v : R ∈ M) (i : I ∈ Q) (t : J ∈ R) (l : Level omegaZ I) (h : Lift.Rich R J)
    (p : ambient Q I = ambient R I) (s : I ∈ J)
    (g : graphOn (ambient Q I) j ∈ R)
    (e : Elementary (fun _ => False) (ambient Q I) (ambient R J) j)
    (f : ∀ x ∈ I, j x = x) (w : j I = J)
    (c : Lift.Closed M Q) (z : Lift.Closed M R) :
    ∃ D k, Move M Q R D I J k ∧ ∀ A ∈ ambient Q I, k A = j A := by
  have a : Lift.Scale Q I R J j := ⟨q,r.1,i,t,l,h.level,e,w,f⟩
  have b := h.compose t r.1 z
  obtain ⟨D,y,h'⟩ := Lift.build m a u (m.1.trans _ v t) (m.1.trans _ v g) c b
  let o := h'.values
  have eq : ∀ A ∈ ambient Q I, o.shift A = j A := fun _ k => o.agree k
  refine ⟨D,o.shift,⟨⟨h'.target,o.model,h'.closed c b,o.elementary,h'.shift_mem,
    fun _ d => o.fixed_low d,o.support,o.trace_power⟩,?_⟩,eq⟩
  exact ⟨q,r,o.model,i,s,t,l,h,p,o.elementary,Copy.congr e (fun _ x => (eq _ x).symm),
    (Copy.graph_eq eq).symm ▸ g,fun _ d => o.fixed_low d,o.support,generated o⟩

theorem move (m : ModelsZFC M) (q : ModelsZFC Q) (r : ModelsZFC R) (u : Q ∈ M)
    (v : R ∈ M) (i : I ∈ Q) (t : J ∈ K) (a : A ∈ K) (b : B ∈ K)
    (l : Level omegaZ I) (h : Lift.Rich R J) (k : K ∈ R) (d : Deep R K)
    (p : ambient Q I = ambient R I) (x : Stretch.Maps K omegaZ I A J B)
    (c : Lift.Closed M Q) (s : Lift.Closed M R) :
    ∃ D j, Move M Q R D I J j ∧ j A = B := by
  have w := d.model.1
  have y := w.trans _ t x.1
  obtain ⟨_,g,e,f,o,z⟩ := Stretch.full w y a t b l.trans h.level.trans x
  rw [d.power r.1 k y,← p] at g e
  rw [d.power r.1 k t] at e
  obtain ⟨_,_,j,eq⟩ := build m q r u v i (r.1.trans _ k t) l h p x.1
    (r.1.trans _ k g) e f o c s
  have a' : A ∈ ambient Q I := by
    rw [p]
    exact small_mem (r.1.trans _ k a) (fun _ o => x.2.1 _ o)
  exact ⟨_,_,j,(eq _ a').trans z⟩

theorem Move.rich (d : Move M Q R D I J j) : Lift.Rich D J := by
  have h := d.shift.cod
  refine ⟨h.level,?_,?_⟩
  · intro f g t
    have s : seqZ f ⊆ J := by
      intro z a
      obtain ⟨n,rfl⟩ := mem_range.mp a
      exact h.level.2.2 _ (h.level.trans _ h.level.1 (natZ_in_omega n)) _ (t n)
    exact h.closed _ (mem_inter.mp (d.step.capture (small_mem g s))).2 t
  intro x i y g s
  have l : y ⊆ J := fun _ t => h.level.trans _ i (s t)
  exact h.subsets _ i _ (mem_inter.mp (d.step.capture (small_mem g l))).2 s

end
end UniversalDet.Foundations.Band
