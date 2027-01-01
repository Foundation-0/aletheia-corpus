import TuringZip.Compiled
/-
The definitions that the statement of Theorem 1 needs, besides the formats (`Spec`), the machines
(`Machine`), and the compiled file (`Compiled`).
-/
namespace TuringZip

/-! ## The files (Sections 5.1 and 5.3) -/

/-- `c` is a cell of state `x`: `J` bytes of any content, then the rest of `C(x)`. -/
def IsCell (D : Compiled) (r : Round) (x : State) (c : Bytes) : Prop :=
  ∃ junk : Bytes, junk.length = D.junk ∧ c = junk ++ D.body r x

/-- `z` is an end: `J` bytes of any content, then what follows the first `J` bytes in `Z`. -/
def IsEnd (D : Compiled) (z : Bytes) : Prop :=
  ∃ junk : Bytes, junk.length = D.junk ∧ z = junk ++ D.last.drop D.junk

/-- `b` consists of a cell and a header for each of the states, `c₁ H(x₁) c₂ H(x₂) ⋯ cₙ H(xₙ)`, and
an end. -/
inductive Cells (D : Compiled) (r : Round) : List State → Bytes → Prop
  | nil : IsEnd D z → Cells D r [] z
  | cons : IsCell D r x c → Cells D r xs b → Cells D r (x :: xs) (c ++ (D.header r x ++ b))

/-- A file before an ACT round, for the edge `e` and the cells `xs`. It may contain, behind its name,
the header *skip* and the cell that has dropped out in the round before. -/
def ActFile (D : Compiled) (e : State) (xs : List State) (file : Bytes) : Prop :=
  ∃ dropped b, (dropped = [] ∨ ∃ c, IsCell D .act e c ∧ dropped = D.skip ++ c) ∧ Cells D .act xs b ∧
    file = nameMember "tock.gz" ++ (dropped ++ (D.header .act e ++ b))

/-- A file before a SHIFT round, for the edge that carries `a` and the cells `ys`. The stored name is
`a`, or `tick.gz` if the edge carries nothing. -/
def ShiftFile (D : Compiled) (a : Option String) (ys : List State) (file : Bytes) : Prop :=
  ∃ b, Cells D .shift ys b ∧
    file = nameMember (a.getD "tick.gz") ++ (D.header .shift (.edge a) ++ b)

/-! ## The chain -/

/-- A valid `.gz` file. -/
def Valid (file : Bytes) : Prop := (extract file).isSome

/-- `file` encodes the configuration `c` (Section 5.4). -/
def Encodes (D : Compiled) (c : Conf) (file : Bytes) : Prop := ActFile D c.edge c.cells file

/-- The name stored for file number `i + 1` of the chain, that is, the name stored in file `i`. -/
def nameFor (file : Bytes) (i : Nat) : Option Bytes := (chain file i).bind storedName

/-- The two names that are used in turn. -/
def turn (i : Nat) : Bytes := text (if i % 2 = 0 then "tock.gz" else "tick.gz")

/-- The number of the cell on which the head is; 0 if the machine has halted. -/
def Conf.position : Conf → Nat
  | .running left _ _ _ => left.length + 1
  | .halted _ _ => 0

/-- How many cells the head has visited, up to and including its position after step `s`. The head
starts on cell 1 and moves by one cell in each step, so this is the largest number of a cell. -/
def Machine.visited (M : Machine) (t : List Char) : Nat → Nat
  | 0 => 1
  | s + 1 => max (M.visited t s) (((M.after t (s + 1)).map Conf.position).getD 0)

namespace Compiled
variable (D : Compiled)

/-- `|C(x)|`, the size of a cell. -/
def cellSize : Nat := D.junk + D.common.length + 9 + D.program.length

/-- `|C(x) H(x)|`, the size of a cell with its header. -/
def unit : Nat := D.cellSize + 20

/-- The size of a file with `n` cells, if the names are `tick.gz` and `tock.gz` and no cell has been
dropped. -/
def size (n : Nat) : Nat := 48 + n * D.unit + D.last.length

/-- The constant in the linear bound for the file sizes. -/
def factor : Nat := 48 + D.last.length + D.unit + D.unit

end Compiled

/-- The input: not empty, over the alphabet of the machine, and the machine does not get stuck. -/
structure Admissible (M : Machine) (t : List Char) : Prop where
  ne : t ≠ []
  symbols : ∀ s ∈ t, s ∈ M.symbols
  neverStuck : M.NeverStuck t

end TuringZip
