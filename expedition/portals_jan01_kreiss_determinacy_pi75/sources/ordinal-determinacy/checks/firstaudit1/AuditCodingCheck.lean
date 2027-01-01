import Coding.Result
import Coding.Regular
import Coding.Inner
import Coding.Definable
import Coding.Parameters
import Lean.Elab.Command

open ZFSet UniversalDet Boundary TA Measure Search.Code Search.Code.Small VerificationMaster.Coding

example {D K : Z} (m : ModelsZF D) (a : ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A)
    (k : K ∈ D) (o : K.IsOrdinal) (n : K.Nonempty)
    (no : ¬ ImageOf D (powers D omegaZ) K)
    (small : ∀ i ∈ K, i.Nonempty → ImageOf D (powers D omegaZ) i) :
    ∀ X ∈ D, (∀ y ∈ X, y ∈ D ∧ y ⊆ powers D omegaZ) →
      (∃ L ∈ D, L.IsOrdinal ∧ ∃ G ∈ D, IsFunc L X G ∧ ∀ x ∈ X, ∃ i ∈ L, ev G i = x) →
      ∃ F ∈ D, IsFunc X K F ∧ ∀ x ∈ X, ∀ y ∈ X, ev F x = ev F y → x = y := by
  intro X h s u
  obtain ⟨F,g,p,t⟩ := bound m a (K := K) ⟨k,o,n,no,small⟩ h (fun _ l => mem_powers.mpr (s _ l)) u
  refine ⟨_,graph_mem m h (q := ev F) (by model),graph_fn p,?_⟩
  intro x b y c e
  rw [ev_graph b,ev_graph c] at e
  exact t _ b _ c e

set_option pp.all true in
#check @VerificationMaster.Coding.bound

section
variable {D K H : Z} (m : ModelsZF D) (t : Theta D K)
  (c : ∀ X ∈ D, ∃ I ∈ D, I.IsOrdinal ∧ ∃ F ∈ D,
     ∀ x ∈ X, ∃ i ∈ I, ∃ y ∈ powers D omegaZ, ev (ev F i) y = x)

include m t c in
example :
    ∃ κ : Ord, K = κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧ CardinalIn D κ ∧
      ∀ α < κ, ∀ F ∈ D, IsFunc α.toZFSet κ.toZFSet F →
        ∃ β < κ, ∀ i ∈ α.toZFSet, ∀ y, pair i y ∈ F → y ⊆ β.toZFSet :=
  VerificationMaster.Coding.regular m t c

include m t c in
example (s : H ⊆ D) (k : K ∈ H) :
    ∃ κ : Ord, K = κ.toZFSet ∧ Ordinal.omega0 ≤ κ ∧ CardinalIn H κ ∧
      ∀ α < κ, ∀ F ∈ H, IsFunc α.toZFSet κ.toZFSet F →
        ∃ β < κ, ∀ i ∈ α.toZFSet, ∀ y, pair i y ∈ F → y ⊆ β.toZFSet :=
  VerificationMaster.Coding.downward m t c s k
end

set_option pp.all true in
#check @VerificationMaster.Coding.regular
set_option pp.all true in
#check @VerificationMaster.Coding.downward

section
open Foundations.Construct
variable {D H K I U A : Z}

example (h : ModelsZF H) (s : H ⊆ D) (i : I ∈ H) (u : IsMeasure D I U) :
    IsMeasure H I (U ∩ H) ↔ U ∩ H ∈ H :=
  VerificationMaster.Coding.trace_iff h s i u

example (m : ModelsZF D) (t : Theta D K) (s : H ⊆ D) (u : IsMeasure D I U)
    (r : ∃ X ∈ U ∩ H, ∃ b ∈ K, ∃ f ∈ H,
      (∀ ⦃i y z : Z⦄, pair i y ∈ f → pair i z ∈ f → y = z) ∧ ∀ x ∈ X, ∃ j ∈ b, pair j x ∈ f) :
    ∃ X ∈ U, ∃ F ∈ D, IsFunc (powers D omegaZ) X F ∧
      ∀ x ∈ X, ∃ y ∈ powers D omegaZ, ev F y = x :=
  VerificationMaster.Coding.carried m t s u r

example (m : ModelsZF D) (a : A ∈ D) (k : K ∈ D) (o : K.IsOrdinal) (r : A ⊆ K) :
    sectionL D ∅ A ⊆ D ∧ ModelsZF (sectionL D ∅ A) ∧
      (∀ i, i.IsOrdinal → (i ∈ sectionL D ∅ A ↔ i ∈ D)) ∧ A ∈ sectionL D ∅ A ∧
      sectionL D ∅ A = sectionL (sectionL D ∅ A) ∅ A :=
  VerificationMaster.Coding.inner m a k o r
end

set_option pp.all true in
#check @VerificationMaster.Coding.trace_iff
set_option pp.all true in
#check @VerificationMaster.Coding.carried
set_option pp.all true in
#check @VerificationMaster.Coding.inner

section
open Foundations.Construct
variable {D H K X P R T : Z}

example : OrdinalDefinition.Code VerificationMaster.Coding.pairOp := pair_code
example : OrdinalDefinition.Code VerificationMaster.Coding.encodeOp := encode_code
example : OrdinalDefinition.Code VerificationMaster.Coding.tupleOp := tuple_code
example : OrdinalDefinition.Code VerificationMaster.Coding.packOp := pack_code

example (m : ModelsZF D) (t : Theta D K) :
    ∃ F ∈ D, (∀ Y ∈ D, pairOp D K K K K Y ↔ Y = F) ∧ IsFunc (prod K K) K F ∧
      (∀ x ∈ prod K K, ∀ y ∈ prod K K, ev F x = ev F y → x = y) ∧
      ∀ H, ModelsZF H → H ⊆ D → K ∈ H → F ∈ H ∧ ∀ Y ∈ H, pairOp H K K K K Y ↔ Y = F := by
  obtain ⟨F,h,f,p,i,b⟩ := VerificationMaster.Coding.pairing m t
  refine ⟨_,h,fun _ k => ⟨f.2 _ k,fun e => e.symm ▸ f.1⟩,p,i.2,?_⟩
  intro H a g s
  obtain ⟨r,u⟩ := b _ a g s
  exact ⟨r,fun _ k => ⟨u.2 _ k,fun e => e.symm ▸ u.1⟩⟩

example (m : ModelsZF D) (ad : ∀ A, IsPayoff D omegaZ A → WinnerIn D omegaZ A)
    (t : Theta D K) (hx : X ∈ D) (s : X ⊆ powers D (powers D omegaZ)) (w : Selection D X) :
    ∃ F ∈ D, (∀ Y ∈ D, encodeOp D K X w.graph omegaZ Y ↔ Y = F) ∧
      IsFunc X K F ∧ ∀ x ∈ X, ∀ y ∈ X, ev F x = ev F y → x = y := by
  obtain ⟨F,h,f,p,i⟩ := VerificationMaster.Coding.definable m ad t hx s w
  exact ⟨_,h,fun _ k => ⟨f.2 _ k,fun e => e.symm ▸ f.1⟩,p,i.2⟩

example (m : ModelsZF D) (t : Theta D K)
    (hx : X ∈ D) (hp : P ∈ D) (hr : R ∈ D) (ht : T ∈ D)
    (sx : X ⊆ K) (sp : P ⊆ K) (sr : R ⊆ prod K K) (st : T ⊆ prod (prod K K) K) :
    ∃ A ∈ D, A ⊆ K ∧ (∀ Y ∈ D, packOp D K (pair X P) R T Y ↔ Y = A) ∧
      X ∈ sectionL D ∅ A ∧ P ∈ sectionL D ∅ A ∧ R ∈ sectionL D ∅ A ∧ T ∈ sectionL D ∅ A := by
  obtain ⟨A,a,s,r,v⟩ := VerificationMaster.Coding.parcel m t hx hp hr ht sx sp sr st
  exact ⟨_,a,s,fun _ k => ⟨r.2 _ k,fun e => e.symm ▸ r.1⟩,v⟩

example {n : ℕ} (m : ModelsZF D) (t : Theta D K) {v : Fin n → Z}
    (h : ∀ i, v i ∈ D) (r : ∀ i, (v i).IsOrdinal ∨ v i ∈ powers D omegaZ) :
    ∃ b ∈ D, b ⊆ K ∧ ∀ i, v i ∈ sectionL D ∅ b :=
  VerificationMaster.Coding.parameters m t h r
end

set_option pp.all true in
#check @VerificationMaster.Coding.pairOp
set_option pp.all true in
#check @VerificationMaster.Coding.pair_code
set_option pp.all true in
#check @VerificationMaster.Coding.pairing
set_option pp.all true in
#check @VerificationMaster.Coding.encodeOp
set_option pp.all true in
#check @VerificationMaster.Coding.encode_code
set_option pp.all true in
#check @VerificationMaster.Coding.definable
set_option pp.all true in
#check @VerificationMaster.Coding.tuple_code
set_option pp.all true in
#check @VerificationMaster.Coding.tuple_only
set_option pp.all true in
#check @VerificationMaster.Coding.packOp
set_option pp.all true in
#check @VerificationMaster.Coding.pack_code
set_option pp.all true in
#check @VerificationMaster.Coding.package
set_option pp.all true in
#check @VerificationMaster.Coding.parcel
set_option pp.all true in
#check @VerificationMaster.Coding.parameter_pack
set_option pp.all true in
#check @VerificationMaster.Coding.parameters

open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut current := #[]
  let mut thm := #[]
  for mod in env.header.moduleNames, ds in env.header.moduleData do
    if (`Coding).isPrefixOf mod then
      current := current ++ ds.constNames
      for n in ds.constNames do
        let some c := env.checked.get.find? n | throwError "missing {n}"
        if let .thmInfo k := c then
          if !n.isInternal && !(isPrivateName n) then
            thm := thm.push n
            logInfo m!"TARGET {n} {k.type.getForallArity}"
  for key in #[``VerificationMaster.Coding.bound,``VerificationMaster.Coding.regular,
      ``VerificationMaster.Coding.downward,``VerificationMaster.Coding.trace_iff,
      ``VerificationMaster.Coding.carried,``VerificationMaster.Coding.inner,
      ``VerificationMaster.Coding.pair_code,
      ``VerificationMaster.Coding.pairing,
      ``VerificationMaster.Coding.encode_code,
      ``VerificationMaster.Coding.definable,
      ``VerificationMaster.Coding.tuple_code,
      ``VerificationMaster.Coding.tuple_only,
      ``VerificationMaster.Coding.pack_code,
      ``VerificationMaster.Coding.package,
      ``VerificationMaster.Coding.parcel,
      ``VerificationMaster.Coding.parameter_pack,
      ``VerificationMaster.Coding.parameters] do
    unless thm.contains key do throwError "missing target {key}"
  for (label,rs) in (thm.map fun n => (n,#[n])).push (`Group,current) do
    let mut todo := rs
    let mut seen : NameSet := {}
    let mut ax : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.checked.get.find? n | throwError "missing {n}"
      todo := todo ++ c.type.getUsedConstants
      match c with
      | .defnInfo k => todo := todo ++ k.value.getUsedConstants
      | .thmInfo k => todo := todo ++ k.value.getUsedConstants
      | .opaqueInfo k => todo := todo ++ k.value.getUsedConstants
      | .inductInfo k => todo := todo ++ k.ctors.toArray
      | .recInfo k => for r in k.rules do todo := todo ++ r.rhs.getUsedConstants
      | .axiomInfo _ =>
        unless #[``propext,``Classical.choice,``Quot.sound].contains n do throwError "axiom {n}"
        ax := ax.insert n
      | _ => pure ()
    logInfo m!"PASS {label} {rs.size} roots {seen.size} declarations {ax.toArray}"
    if label == ``VerificationMaster.Coding.bound then
      for dep in #[``VerificationMaster.Coding.compare,``Literature.Game.determines,
        ``Literature.CodesAD.responses_eq,``Literature.Game.against_one,``Literature.Game.against_two,
        ``short_fiber,``Literature.Propagation.pairing,``VerificationMaster.Coding.cover,
        ``VerificationMaster.Coding.fibers] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
    if label == ``VerificationMaster.Coding.regular then
      for dep in #[``VerificationMaster.Coding.simultaneous,``VerificationMaster.Coding.bounded,
        ``VerificationMaster.Coding.cardinal,``Literature.CodesAD.find_cols] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
      if seen.contains ``Boundary.AD then throwError "unexpected AD in regular"

    if label == ``VerificationMaster.Coding.trace_iff then
      for dep in #[``VerificationMaster.Coding.trace_measure,``Measure.meet_mem] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
    if label == ``VerificationMaster.Coding.carried then
      for dep in #[``Columns.total,``Boundary.ImageOf.comp] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
    if label == ``VerificationMaster.Coding.inner then
      for dep in #[``Foundations.Construct.amenable,``Foundations.Construct.model,
        ``Foundations.Construct.mem_section] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"

    if label == ``VerificationMaster.Coding.pairing then
      for dep in #[``VerificationMaster.Coding.pair_exists,
        ``VerificationMaster.Coding.place_bound,
        ``UniversalDet.Literature.Propagation.pairing,
        ``UniversalDet.Literature.Propagation.prioritize,
        ``VerificationMaster.Coding.pair_unique,
        ``VerificationMaster.Coding.Place.lift] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
      if seen.contains ``Boundary.AD then throwError "unexpected AD in pairing"

    if label == ``VerificationMaster.Coding.encode_code then
      for dep in #[``VerificationMaster.Coding.pair_code,
        ``VerificationMaster.Coding.packed_code,
        ``VerificationMaster.Coding.assigned_code,
        ``VerificationMaster.Coding.first_code,
        ``VerificationMaster.Coding.signed_code,
        ``VerificationMaster.Coding.win_code] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"

    if label == ``VerificationMaster.Coding.definable then
      for dep in #[``VerificationMaster.Coding.pairing,
        ``VerificationMaster.Coding.assigned,
        ``VerificationMaster.Coding.packed,
        ``VerificationMaster.Coding.Packed.injects,
        ``VerificationMaster.Coding.encode_unique,
        ``VerificationMaster.Coding.signed_compare,
        ``VerificationMaster.Coding.signed_trace,
        ``VerificationMaster.Coding.run_iff,
        ``VerificationMaster.Coding.reads_iff,
        ``VerificationMaster.Coding.cell_small,
        ``VerificationMaster.Coding.no_cover,
        ``UniversalDet.Search.Code.Listing.max_portion,
        ``UniversalDet.Boundary.short_fiber] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"

    if label == ``VerificationMaster.Coding.parcel then
      for dep in #[``VerificationMaster.Coding.package,
        ``VerificationMaster.Coding.recover,
        ``VerificationMaster.Coding.inner,
        ``VerificationMaster.Coding.pack_iff,
        ``VerificationMaster.Coding.tag_zero,
        ``VerificationMaster.Coding.tag_one,
        ``VerificationMaster.Coding.tag_two,
        ``VerificationMaster.Coding.tag_three] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
      if seen.contains ``Boundary.AD then throwError "unexpected AD in parcel"

    if label == ``VerificationMaster.Coding.parameters then
      for dep in #[``VerificationMaster.Coding.parameter_pack,
        ``VerificationMaster.Coding.package,
        ``VerificationMaster.Coding.inner] do
        unless seen.contains dep do throwError "missing dependency {dep}"
        logInfo m!"USES {dep}"
      if seen.contains ``Boundary.AD then throwError "unexpected AD in parameters"
