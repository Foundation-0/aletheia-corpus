import V3Reflection.Perfect
import Continuum.ParameterReals
import Continuum.IgnoreReferee
import Continuum.ObstructionFormula
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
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

open CanonicalContinuum.Obstruction CanonicalContinuum.Parameters
local notation "I₀" => hereditary M T
local notation "V₀" => extension (hereditary M T) G
local notation "Λ₀" => κ.toZFSet
local notation "Δ₀" => η.toZFSet

/-- Bounding an arbitrary ordinal sequence in its own universe. -/
theorem sequence_alphabet (m : ModelsZF M) (x : ℕ → Z)
    (v : seqZ x ∈ M) (o : ∀ n, (x n).IsOrdinal) :
    ∃ η : UniversalDet.Ord, η.toZFSet ∈ M ∧ ∃ y : Play (Letter η.toZFSet), playZ y = seqZ x := by
  have h (n : ℕ) : x n ∈ (seqZ x).rank.toZFSet := by
    have l := rank_lt_of_mem ((seqZ_apply x n _).mpr rfl)
    have k := rank_lt_of_mem (show ({natZ n,x n} : Z) ∈ pair (natZ n) (x n) by simp [pair])
    have j := rank_lt_of_mem (show x n ∈ ({natZ n,x n} : Z) by simp)
    exact (o n).toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (j.trans (k.trans l))
  exact ⟨_,m.rankOrdinal v,fun n => ⟨_,h n⟩,rfl⟩

open CanonicalContinuum.Validation UniversalDet.ClubGame

/-- The actual intersection tested by the payoff. Invalid indices impose no restriction. -/
theorem core_is_intersection (m : ModelsZF V) (i : J ∈ V) :
    x ∈ Obstruction.core V J ↔ x ∈ V ∧
      ∀ p ∈ J, Geology.Ground (candidate V p) V → x ∈ candidate V p := by
  rw [core_iff]
  exact and_congr Iff.rfl (forall_congr' fun p => forall_congr' fun j =>
    imp_congr (pass_iff m (m.trans _ i j)) Iff.rfl)

/-- One formula across all universes. The fixed index rank depends only on the ground.
The threshold can depend on the missing sequence. -/
theorem obstruction_formula :
    ∃ φ : Form (Fin 3), ∀ V M, Geology.Ground M V →
    ∃ β : UniversalDet.Ord, β.toZFSet ∈ V ∧
    (∃ p ∈ rankIn V β, candidate V p = M) ∧
    Obstruction.core V (rankIn V β) ⊆ M ∧
    ∀ x : ℕ → Z, seqZ x ∈ V → (∀ n, (x n).IsOrdinal) → seqZ x ∉ M →
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧
    ∀ κ > α, Omega.Big V κ →
    ∃ A, IsPayoff V κ.toZFSet A ∧ OD V A ∧ ¬ WinnerIn V κ.toZFSet A ∧
      (∀ F ∈ V, Holds V φ ![β.toZFSet,κ.toZFSet,F] ↔ F ∈ A) ∧
      ∀ y : Play (Letter κ.toZFSet), playZ y ∈ V →
        (playZ y ∈ A ↔
        (∃ n, turn n = .second ∧ ¬ Obstruction.Good y n ∧ ∀ j < n, Obstruction.Good y j) ∨
        Increasing y ∧ ∃ z : Play (Letter κ.toZFSet), playZ z ∈ Obstruction.core V (rankIn V β) ∧
          ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, z j = y (f j)) := by
  obtain ⟨φ,t⟩ := uniform_game
  refine ⟨φ,?_⟩
  intro V M g
  have v := g.zfc
  obtain ⟨p,i,a⟩ := Gap.present g
  have eq : candidate V p = M := by
    ext z
    rw [candidate,mem_sep,a]
    exact ⟨And.right,fun j => ⟨g.sub j,j⟩⟩
  have ok := (pass_iff v.1 i).mpr (eq.symm ▸ g)
  let β := Order.succ p.rank
  have b := Gap.up v.1 (v.1.rankOrdinal i)
  have j : p ∈ rankIn V β := rankIn_iff.mpr ⟨i,Order.lt_succ _⟩
  have sub : Obstruction.core V (rankIn V β) ⊆ M := by
    intro z h
    rw [← eq]
    exact (core_iff.mp h).2 p j ok
  refine ⟨β,b,⟨_,j,eq⟩,sub,?_⟩
  intro x u o d
  obtain ⟨η,l,y,e⟩ := sequence_alphabet v.1 x u o
  rw [← e] at u d
  obtain ⟨μ,h⟩ := Obstruction.pool v (v.1.rank_mem b) ⟨p,j⟩
  have m := g.ordinal l
  obtain ⟨σ,s⟩ := Collapse.size_exists g.1 (positions_in g.1.1 m) ⟨_,position g.1.1 m []⟩
  refine ⟨_,Width.max_mem h.big.card.1 (g.sub s.mem),?_⟩
  intro κ w k
  obtain ⟨r,f⟩ := game_def v.1 k.card.1 b
  refine ⟨_,r,f,?_,t V v.1 _ b κ k.card.1,fun _ z => game_iff v.1 z⟩
  obtain ⟨p₁,p₂⟩ := max_lt_iff.mp w
  rw [← eq] at d s
  exact fun win => win.elim (h.no_first k p₁ j ok l s p₂ u d) (h.no_second k p₁)

/-- Ordinal lists are counted without a preassigned bound. -/
def OrdinalLists (V M : Z) := ∀ x : ℕ → Z, seqZ x ∈ V →
    (∀ n, (x n).IsOrdinal) → seqZ x ∈ M

theorem every_ground (u : Obstruction.Often V) :
    OrdinalLists V (mantle V) ∧ Collapse.reals V = Collapse.reals (mantle V) ∧
      ∀ M, Geology.Ground M V → OrdinalLists V M ∧ OldPlays M V ∧
      Collapse.reals V = Collapse.reals M ∧ reals V = reals M := by
  refine ⟨mantle_lists u,mantle_reals u,?_⟩
  intro M g
  exact ⟨fun x i o => (mem_sep.mp (mantle_lists u x i o)).2 _ g,
    all_plays g u,same_reals g u,(equal_lists g u g.zfc.1.omega_mem).symm⟩

theorem of_new_real (g : Geology.Ground M V) (a : x ∈ V) (p : x ⊆ W₀) (n : x ∉ M) :
    ¬ Obstruction.Often V ∧ ¬ UniversalOD V := by
  have h := fails_of_new_real g a p n
  exact ⟨h,fun e => h (often g.zfc e)⟩

open Classical UniversalDet.Boundary

/-- Characteristic functions convert either presentation of the reals. -/
theorem characteristic (m : ModelsZF M) (h : x ∈ Collapse.reals M) :
    ∃ y ∈ reals M, support y = x := by
  obtain ⟨s,i⟩ := in_space.mp h
  let g := fun j => if j ∈ x then natZ 1 else natZ 0
  have z := natZ_mem m 0
  have o := natZ_mem m 1
  have v : Fn M g := by unfold g; model
  refine ⟨_,word.mpr ⟨graph_mem m m.omega_mem v,isFunc_iff.mpr ⟨?_,?_,?_⟩⟩,?_⟩
  · intro r j
    obtain ⟨j,c,rfl⟩ := mem_graphOn.mp j
    exact pair_mem_prod.mpr ⟨c,by unfold g; split <;> exact natZ_in_omega _⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  · exact fun j c => ⟨g j,by unfold g; split <;> exact natZ_in_omega _,pair_graphOn.mpr ⟨c,rfl⟩⟩
  ext j
  rw [support,mem_sep,pair_graphOn]
  by_cases h : j ∈ x
  · exact iff_of_true ⟨s h,s h,(ite_eq_left h).symm⟩ h
  simp [g,h,natZ_inj]

theorem bit_inclusion (m : ModelsZF M) (d : ModelsZF D)
    (h : ∀ y ∈ reals M, y ∈ D) : ∀ x ∈ Collapse.reals M, x ∈ D := by
  intro x i
  obtain ⟨y,j,rfl⟩ := characteristic m i
  exact support_mem d (h _ j)

/-- This also covers the restored W. The real missing from HOD belongs to every ground. -/
theorem rank_escape (m : ModelsZFC M) (u : UniversalOD M) :
    (∀ T ∈ M, ∃ x ∈ M, ¬ Def M (Long.Params T) x) ∧
    (∀ α : UniversalDet.Ord, α.toZFSet ∈ M →
      ∃ x ∈ M, ¬ Def M (Long.Params (rankIn M α)) x) ∧
    (∃ r ∈ mantle M, r ⊆ W₀ ∧ r ∉ HOD M) ∧ ¬ Geology.Ground (HOD M) M := by
  obtain ⟨x,h,p,n⟩ := TailGame.universal m.1 u
  have i : x ∈ Collapse.reals (mantle M) :=
    (mantle_reals (often m u)) ▸ (show x ∈ Collapse.reals M from in_space.mpr ⟨p,h⟩)
  exact ⟨fun _ t => escapes m u t,fun _ t => ranks317 m u t,
    ⟨x,(in_space.mp i).2,p,n⟩,fun g => (of_new_real g h p n).2 u⟩

theorem restored_grounds {Ω : Cardinal.{0}} (w : Integration.Joint Ω D K W) :
    OrdinalLists W (mantle W) ∧
    (∀ M, Geology.Ground M W → OrdinalLists W M ∧ OldPlays M W ∧
      Collapse.reals W = Collapse.reals M ∧ reals W = reals M) ∧
    (∃ r ∈ mantle W, r ⊆ W₀ ∧ r ∉ HOD W) ∧ ¬ Geology.Ground (HOD W) W := by
  have h := every_ground (often w.zfc w.determinate)
  exact ⟨h.1,h.2.2,(rank_escape w.zfc w.determinate).2.2⟩

/-- Hereditary definability uses a separate finite parameter list for every constituent.
Here the two types of parameters can be interleaved in any order. -/
theorem hereditary_parameters (m : ModelsZF M) :
    x ∈ I₀ ↔ ∃ B ∈ M, B.IsTransitive ∧ x ∈ B ∧ ∀ y ∈ B, y ∈ M ∧
      ∃ (ι : Type) (_ : Fintype ι) (v : Env ι) (φ : Form (Unit ⊕ ι)), InModel M v ∧
        (∀ i, (v i).IsOrdinal ∨ v i ∈ T) ∧
        ∀ w, InModel M w → (Holds M φ (Sum.elim w v) ↔ w () = y) :=
  hereditary_iff m

/-- No choice in M or the hereditary model, no top, no constraint on the generic.
The construction permits an empty parameter set and proves inner ZF itself. -/
theorem parameter_reduction (m : ModelsZF M) (a : OD M T) (k : T ∈ I₀) :
    ModelsZF I₀ ∧ HOD M ⊆ I₀ ∧ I₀ ⊆ M ∧
    (∀ x ∈ M, x.IsOrdinal → x ∈ I₀) ∧
    ∀ P R G, Base I₀ P R → Generic I₀ P R G → ModelsZFC (extension I₀ G) →
      Geology.Ground (HOD M) (extension I₀ G) := by
  have c := Parameters.core m a
  exact ⟨c.inner,c.contains,c.inside,fun _ i j => ord_mem m i j,fun _ _ _ => ground317 m a k⟩

/-- The omission comes from AD in M, before considering any generic extension. -/
theorem ad_omits (m : ModelsZF M) (a : Star.AD M) :
    ∃ x ∈ Collapse.reals M, ¬ OD M x ∧ x ∉ HOD M := by
  obtain ⟨r,i,h,z⟩ := TailGame.new_real m (a _ (TailGame.defined m).1)
  exact ⟨_,in_space.mpr ⟨h,i⟩,z,fun q => z (HOD.od q)⟩

def Blocked (M T : Z) :=
  ∀ P R G, Base (hereditary M T) P R → Generic (hereditary M T) P R G →
    ModelsZFC (extension (hereditary M T) G) →
      Geology.Ground (HOD M) (extension (hereditary M T) G) ∧
      (∃ r ∈ extension (hereditary M T) G, r ⊆ W₀ ∧ r ∉ HOD M) ∧
      ¬ Obstruction.Often (extension (hereditary M T) G) ∧
      ¬ UniversalOD (extension (hereditary M T) G)

theorem ad_parameters (m : ModelsZF M) (d : Star.AD M) (a : OD M T) (k : T ∈ I₀)
    (s : (∀ x ∈ Collapse.reals M, x ∈ I₀) ∨ ∀ x ∈ reals M, x ∈ I₀) :
    Blocked M T := by
  obtain ⟨x,i,_,n⟩ := ad_omits m d
  have j := s.elim id (bit_inclusion m (Parameters.core m a).inner) x i
  have p := (in_space.mp i).1
  intro P R G b g e
  exact ⟨ground317 m a k b g e,⟨_,b.ground g j,p,n⟩,missing317 m a k b g e j p n⟩

/-- The same specialization for sets of Baire reals. A singleton supplies the
individual parameter, and an omega-by-omega graph is hereditarily eligible. -/
theorem baire_parameters (m : ModelsZF M) :
    let T := space M (reals M)
    OD M T ∧ T ∈ hereditary M T ∧ ModelsZF (hereditary M T) ∧
    reals (hereditary M T) = reals M ∧
    (Star.AD M → Blocked M T) := by
  let T := space M (reals M)
  have a : OD M T := od_iff.mpr ((sequences_def m m.omega_mem).power m)
  have d := (Parameters.core m a).inner
  have all (x : Z) (j : x ∈ reals M) : x ∈ hereditary M T := by
    obtain ⟨b,h⟩ := word.mp j
    have l : ({x} : Z) ∈ T :=
      in_space.mpr ⟨fun _ t => (mem_singleton.mp t).symm ▸ j,m.sing b⟩
    have s : Def M (Long.Params T) ({x} : Z) := parameter (m.sing b) (.inr l)
    have f := Parameters.union_def m s
    rw [sUnion_singleton] at f
    exact introduce m a.1 f (fun _ i => d.trans _ (d.product d.omega_mem d.omega_mem) (h.1 i))
  have k : T ∈ hereditary M T := by
    refine introduce m a.1 ((od_iff.mp a).enlarge (fun _ j => .inl j)) ?_
    intro X i
    obtain ⟨s,h⟩ := in_space.mp i
    exact introduce m a.1 (parameter h (.inr i)) (fun _ b => all _ (s b))
  refine ⟨a,k,d,?_,fun u => ad_parameters m u a k (.inr all)⟩
  ext x
  exact ⟨fun h => word.mpr ⟨Parameters.sub (word.mp h).1,(word.mp h).2⟩,
    fun h => word.mpr ⟨all _ h,(word.mp h).2⟩⟩

theorem cantor_parameters (m : ModelsZF M) :
    let T := realSets M
    OD M T ∧ T ∈ hereditary M T ∧ ModelsZF (hereditary M T) ∧
    Collapse.reals (hereditary M T) = Collapse.reals M ∧
    (Star.AD M → Blocked M T) :=
  ⟨real_sets_od m,real_sets_in m,(real_model m).1,(real_model m).2,
    fun d _ _ _ => real_sets317 m d⟩

theorem referee_winner (m : ModelsZFC M) (a : X ∈ M) (b : Seat) :
    Weak.Can M X A b ↔ Wins M X A b :=
  ⟨fun h => h.wins m (fun _ i => i) (fun _ _ _ i => i) a,Referee.ignore_referee m.1 a⟩

theorem baire_omits (m : ModelsZF M) (h : Star.AD M ∨ UniversalOD M) :
    ∃ y ∈ reals M, y ∉ HOD M := by
  have t : ∃ x ∈ Collapse.reals M, x ∉ HOD M := by
    rcases h with a|u
    · obtain ⟨x,i,_,j⟩ := ad_omits m a
      exact ⟨x,i,j⟩
    obtain ⟨x,i,j,l⟩ := TailGame.universal m u
    exact ⟨x,in_space.mpr ⟨j,i⟩,l⟩
  obtain ⟨x,i,j⟩ := t
  obtain ⟨y,u,e⟩ := characteristic m i
  exact ⟨y,u,fun k => j (e ▸ support_mem (Parameters.hod_zf m) k)⟩

theorem modified_comparisons (m : ModelsZF M) (i : x ∈ M) (j : y ∈ M) :
    OwnMoves.comparison x y ∈ M ∧ W₀ \ OwnMoves.comparison x y ∈ M ∧
      ∀ a, a ⊆ W₀ → (Branches.SameTail a (OwnMoves.comparison x y) ∨
        Branches.SameTail a (W₀ \ OwnMoves.comparison x y)) → a ∈ M := by
  have v := OwnMoves.comparison_in m i j
  exact ⟨v,m.difference m.omega_mem v,fun _ h s => Branches.Reads.inside s m h i j⟩

end
end V3Reflection
