import Literature.Columns
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game

variable {r t : Seat}

theorem matrix (m : ModelsZF D) (k : OmegaOne D K) (hx : X ∈ D) (r t : Seat) :
    Fn D (fun p => cuts D K X r t (left p) (right p)) := by
  have hk := k.old
  have w := m.omega_mem
  have s := side_fn m r
  have u := side_fn m t
  have tab := table_mem m
  have zero := m.empty
  have l : Fn D left := by unfold left; model
  have v : Fn D right := by unfold right; model
  unfold cuts Bounds Before Valid Codes out col Presents Boundary.Injects num
  repeat' first | apply s.use | apply u.use | apply l.use | apply v.use | modelStep | uniform

theorem cutoff_fn (m : ModelsZF D) (k : OmegaOne D K) (hx : X ∈ D) (r t : Seat) :
    Fn D (cutoff D K X r t) := by
  have f := matrix m k hx r t
  have w := m.omega_mem
  let g := fun p => cuts D K X r t (left p) (right p)
  change Fn D g at f
  have eq : cutoff D K X r t = fun a => ⋃₀ (im omegaZ fun i => firstIn (g (pair a i))) := by
    funext i
    simp only [g,left_pair,right_pair,cutoff]
  rw [eq]
  apply Tm.union m
  apply Tm.image (q := fun v i => firstIn (g (pair (v ()) i))) m (Tm.const w)
  unfold firstIn
  repeat' first | apply f.use | modelStep

theorem cutoff_spec (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (ha : A ∈ K)
    (hx : X ∈ D) (c : Complete D X) (seq : X ⊆ sequences D omegaZ)
    (g : ∀ x ∈ X, Good D K r t x) :
    cutoff D K X r t A ∈ K ∧ ∀ i ∈ omegaZ, Bounds D K X r t A i (cutoff D K X r t A) := by
  have f := matrix m k hx r t
  have a := m.trans _ k.old ha
  have d (i : Z) : cuts D K X r t A i =
      (fun p => cuts D K X r t (left p) (right p)) (pair A i) := by simp only [left_pair,right_pair]
  have u : Fn D (cuts D K X r t A) := by
    rw [funext d]
    apply f.use
    model
  have e : Fn D (fun i => firstIn (cuts D K X r t A i)) := by
    unfold firstIn
    repeat' first | apply u.use | modelStep
  have l (i : Z) (hi : i ∈ omegaZ) : firstIn (cuts D K X r t A i) ∈ cuts D K X r t A i :=
    RankBound.least_in m k (u.val (m.trans _ m.omega_mem hi)) sep_subset
      (cuts_nonempty m ad k ha hx c seq g hi)
  refine ⟨bounded_image m ad k (omega_small m (X := omegaZ) fun _ z => z)
    e (fun _ h => (mem_sep.mp (l _ h)).1),?_⟩
  intro i hi x y z b q p
  exact mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,hi,rfl⟩,(mem_sep.mp (l _ hi)).2 x y z b q p⟩

end Game

end
end UniversalDet.Literature
