import Foundations.RaceStream

/-! Uniform choice and uniform shifts over a family of valid inputs. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary
variable {Λ Γ : Type 1}
variable {d : Stream M P Λ} {f g h : Λ → Z}

theorem query [Fintype ι] {q : Λ → Z} {v : Λ → ι → Z} {T : Batch ι n}
    (k : Can d q) (r : ∀ i, Can d (fun l => v l i)) (c : Block.Code T)
    (t : ∀ l, (q l).IsTransitive) (a : ∀ l, InModel (q l) (v l))
    (e : ∀ l, ∃ w, InModel (q l) w ∧ T (q l) (v l) w) :
    ∃ w : Λ → Fin n → Z, (∀ i, Can d (fun l => w l i)) ∧
      ∀ l, InModel (q l) (w l) ∧ T (q l) (v l) (w l) := by
  obtain ⟨o,s⟩ := k
  choose u y using r
  obtain ⟨b,j⟩ := ask d.base o u c
  refine ⟨fun l => inputs b (d.key l),fun i => ⟨b i,fun _ => rfl⟩,?_⟩
  intro l
  have p := j _ (d.mem l)
  rw [s,show inputs u (d.key l) = v l from funext fun i => y i l] at p
  exact p (t l) (a l) (e l)

theorem compute {q r k i a j b : Λ → Z}
    (cq : Can d q) (ck : Can d k) (ci : Can d i) (ca : Can d a) (cj : Can d j)
    (cb : Can d b) (e : ∀ l, Demand M P (q l) (r l) (k l) (i l) (a l) (j l) (b l)) :
    ∃ (y : Λ → Z) (f : Λ → Z → Z), Can d y ∧ Can d (fun l => graphOn (q l) (f l)) ∧
      ∀ l, World M P (y l) ∧ Band.Move M (q l) (r l) (y l) (i l) (j l) (f l) ∧
        f l (a l) = b l := by
  obtain ⟨u,x⟩ := cq
  obtain ⟨v,z⟩ := ck
  obtain ⟨w,t⟩ := ci
  obtain ⟨p,s⟩ := ca
  obtain ⟨h,n⟩ := cj
  obtain ⟨m,g⟩ := cb
  obtain ⟨o,F,c⟩ := call d.base u v w p h m
  have result (l) : Result M P (q l) (r l) (i l) (a l) (j l) (b l)
      (o (d.key l)) (F (d.key l)) := by
    have y := c _ (d.mem l) (r l)
    rw [x,z,t,s,n,g] at y
    exact y (e l)
  choose f v' u' w' using fun l => (result l).action
  exact ⟨_,f,⟨o,fun _ => rfl⟩,⟨F,v'⟩,fun l => ⟨(result l).world,u' l,w' l⟩⟩

def Insert : Copy.One (Fin 2) := fun _ v z =>
  v 0 ∈ z ∧ (∀ y ∈ v 1, y ∈ z) ∧ (∀ y ∈ z, y = v 0 ∨ y ∈ v 1)

theorem insert_code : Copy.Coded Insert := by intro β f z; unfold Insert; firstOrder

theorem Can.add (x : Can d f) (y : Can d g) : Can d (fun l => insert (f l) (g l)) := by
  obtain ⟨a,t⟩ := x
  obtain ⟨b,s⟩ := y
  obtain ⟨r,i⟩ := single d.base ![a,b] insert_code
  refine ⟨r,?_⟩
  intro l
  change _ = insert (f l) (g l)
  rw [← t,← s]
  obtain ⟨h,u,p⟩ := i _ (d.mem l) ⟨_,d.base.inner.1.adjoin (a.maps _ (d.mem l))
    (b.maps _ (d.mem l)),mem_insert_iff.mpr (.inl rfl),
    fun _ j => mem_insert_iff.mpr (.inr j),fun _ j => mem_insert_iff.mp j⟩
  ext z
  rw [mem_insert_iff]
  exact ⟨p _,fun j => j.elim (fun v => v.symm ▸ h) (u _)⟩

def Previous : Copy.One (Fin 1) := fun _ v z => Succ z (v 0)
theorem previous_code : Copy.Coded Previous := by intro β f z; unfold Previous Succ; firstOrder

theorem Can.prev {i : Λ → ℕ} (x : Can d (fun l => natZ (i l+1))) :
    Can d (fun l => natZ (i l)) := by
  obtain ⟨a,t⟩ := x
  obtain ⟨r,g⟩ := single d.base (fun _ => a) previous_code
  refine ⟨r,?_⟩
  intro l
  have h : Succ (r (d.key l)) (a (d.key l)) :=
    g _ (d.mem l) ⟨_,natZ_mem d.base.inner.1 (i l),(succ_iff _ _).mpr (t l).symm⟩
  rw [t] at h
  have u := h.1
  obtain ⟨n,_,e⟩ := natZ_cases u
  rw [← e] at h ⊢
  exact congrArg natZ (Nat.succ.inj (natZ_inj.mp ((succ_iff _ _).mp h)))

end
end UniversalDet.Foundations.Race
