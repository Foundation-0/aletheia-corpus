import Foundations.RaceWindow

/-! Transfer the tree rules as one board. An answer supplies a domain
with enough closure to lift a future request from that domain. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary

structure Board (Q K T E D R : Z) : Prop where
  model : ModelsZF Q
  top : K ∈ Q
  deep : Band.Deep Q K
  tree : T ∈ Q
  edges : E ∈ Q
  rows : D ∈ Q
  moves : R ∈ Q
  read : Access K R
  play : Live Q omegaZ K T E D R

namespace Board
variable (d : Board Q K T E D R)
include d

theorem cut : ModelsZF K := d.deep.model.1

theorem image (q : ModelsZF W) (e : Elementary (fun _ => False) Q W j) :
    Board W (j K) (j T) (j E) (j D) (j R) := by
  have m := d.model
  have l := d.deep.up m q.trans e d.top
  refine ⟨q,e.maps d.top,l,e.maps d.tree,e.maps d.edges,e.maps d.rows,e.maps d.moves,
    d.read.image m q e d.top d.moves d.cut l.model.1,?_⟩
  have a : Live W (j omegaZ) (j K) (j T) (j E) (j D) (j R) :=
    ((live_code (0 : Fin 6) 1 2 3 4 5).transfer e m.trans q.trans ![omegaZ,K,T,E,D,R]
      (by intro n; fin_cases n; exact m.omega_mem; exact d.top; exact d.tree
          exact d.edges; exact d.rows; exact d.moves)).mp d.play
  rwa [Copy.omega e m q.trans] at a

theorem rich (c : Codes Q omegaZ K (pair I A) B) (b : B ∈ Q) : Lift.Rich Q I := by
  obtain ⟨_,i,_,a,h,l,t⟩ := c
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  exact (d.deep.down d.model (d.model.trans _ d.top i) d.top l
    (d.model.trans _ d.top a) b t).rich

theorem node_rich (c : AtNode Q omegaZ K D t (pair I A)) : Lift.Rich Q I := by
  obtain ⟨_,b,_,h⟩ := c
  exact d.rich h b

theorem answer_rich (r : Reply Q omegaZ K T E D R t u H I A w) :
    Lift.Rich Q I := by
  obtain ⟨_,_,_,rfl,_,_,⟨_,b,c⟩,_⟩ := r
  exact d.rich c b

theorem next (q : ModelsZF W) (e : Elementary (fun _ => False) Q W j)
    (i : t ∈ T) (a : A ∈ K) (h : Decodes Q omegaZ K T E D t A) :
    Decodes W omegaZ (j K) (j T) (j E) (j D) (j t) (j A) := by
  have m := d.model
  have z : Decodes W (j omegaZ) (j K) (j T) (j E) (j D) (j t) (j A) :=
    ((decodes_code (0 : Fin 7) 1 2 3 4 5 6).transfer e m.trans q.trans ![omegaZ,K,T,E,D,t,A]
      (by intro n; fin_cases n; exact m.omega_mem; exact d.top; exact d.tree
          exact d.edges; exact d.rows; exact m.trans _ d.tree i; exact m.trans _ d.top a)).mp h
  rwa [Copy.omega e m q.trans] at z

end Board

theorem common (q : ModelsZF Q) (r : ModelsZF R) (u : H ∈ Q) (v : H ∈ R)
    (s : Lift.Rich Q H) (t : Lift.Rich R H) (i : I ∈ H) :
    ambient Q I = ambient R I := by
  ext z
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨a,r.trans _ v (s.subsets _ i _ b (mem_powerset.mp a))⟩
  intro h
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨a,q.trans _ u (t.subsets _ i _ b (mem_powerset.mp a))⟩

theorem target_rich (r : ModelsZF R) (u : K ∈ R) (d : Band.Deep R K)
    (p : ambient Q I = ambient R I) (l : Lift.Rich Q I) (a : J ∈ K) (b : B ∈ K)
    (h : Level omegaZ J) (c : Codes K omegaZ J (pair I A) B) : Lift.Rich R J := by
  obtain ⟨_,s,_,v,y,_,m⟩ := c
  obtain ⟨rfl,rfl⟩ := pair_inj.mp y
  have g := d.model.1
  have i := g.trans _ a s
  have z := (Lift.rich_iff l.level).mp l
  rw [p,← d.power r u i] at z
  have f := (Lift.rich_maps g i (g.trans _ a v) a b l.level h m).mp
    ((Lift.rich_iff l.level).mpr z)
  rw [Lift.rich_iff h,← d.power r u a]
  exact (Lift.rich_iff h).mp f

end
end UniversalDet.Foundations.Race
