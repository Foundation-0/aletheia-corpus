import Goldberg.Promote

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

def Scan (D L : Z) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ sequences D L, f x ∈ Cantor D) ∧
    ∀ {x} {s : ℕ → Z}, DataLim s x → RealLim (fun j => f (s j)) (f x)

def ports (D L A E : Z) (f : Z → Z) (x _ t : Z) :=
  SuslinSelect.fst D t ∈ sequences D L ∧ x = f (SuslinSelect.fst D t) ∧
    Clusters A E (SuslinSelect.fst D t) (SuslinSelect.snd D t)

theorem port_test (m : ModelsZF D) (a : A ∈ D) (l : L ∈ D) (e : F ∈ D) (b : Fn D f) :
    Explicit D (ports D L A F f) := by
  have s := sequences_in m l
  have w := m.omega_mem
  have v := extract_fn m 0
  have u := extract_fn m 1
  have h : Fn D left := by unfold left; model
  have g : Fn D right := by unfold right; model
  unfold Explicit Pred ports Clusters SameTo SuslinSelect.fst SuslinSelect.snd
  generalize extract D (natZ 0) = i at v ⊢
  generalize extract D (natZ 1) = j at u ⊢
  repeat' first | apply b.use | apply v.use | apply u.use | modelStep

theorem observed_set (d : Bound D L) (dc : DC D) (ad : AD D) (r : R ∈ D)
    (c : ClosedEdges D L R) (p : Scan D L f) :
    Positive D (fun x => ∃ y ∈ survives D L R, x = f y) := by
  let A := survives D L R
  have m := d.zf
  have a := survives_old m d.label r
  obtain ⟨K,k,o,E,e,b,t⟩ := conservation m dc ad d.label d.ord r c
  obtain ⟨J,j,v,w⟩ := next_bound d k o
  refine ⟨J,represented j (port_test m a d.label e p.1) ?_ ?_⟩
  · intro x y z X Y Z' h _ q l _ f' g
    have h' := f'.one m
    have y' := data_mem (j.one q) h' (g.map fun _ a => a.2.2.2.1)
    exact ⟨y',RealLim.eq h (p.2.1 _ y') l (p.2.2 h') (g.map fun _ a => a.2.2.2.2.1),
      clusters_lim m h' (f'.two m) (g.map fun _ a => a.2.2.2.2.2)⟩
  intro x _ y _
  constructor
  · rintro ⟨u,h,rfl⟩
    have l := (mem_sep.mp h).1
    obtain ⟨z,s,i,g⟩ := bundled m j.label (SuslinSelect.enlarge v l)
      (SuslinSelect.enlarge w (b _ h))
    refine ⟨_,s,?_⟩
    rw [ports,i,g]
    exact ⟨l,rfl,fun _ _ => ⟨_,h,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  rintro ⟨_,z,i,g,h⟩
  exact ⟨_,t _ i _ (stream.mp (j.two z)).1 h,g⟩

end
end VerificationMaster.Goldberg
