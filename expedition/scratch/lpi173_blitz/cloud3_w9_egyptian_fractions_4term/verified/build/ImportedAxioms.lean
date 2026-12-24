import FourTermEgyptian5n
import Lean.Elab.Print
open Lean Elab Command in
run_cmd do
  let namespacePrefix := Name.str .anonymous "Four"
  let privatePrefix := Name.num (Name.str (Name.str .anonymous "_private") "FourTermEgyptian5n") 0
  let privateNamespace := Name.str privatePrefix "Four"
  for name in ["via", "squares", "sq", "chord", "pos4", "floorSum", "sumCap", "touch", "threeCap", "isolate", "step", "extra"] do
    let decl := Name.str privateNamespace name
    elabCommand (← `(command| #print axioms $(mkCIdent decl)))
  for name in ["witness", "rigidity", "threshold", "boundary"] do
    let decl := Name.str namespacePrefix name
    elabCommand (← `(command| #print axioms $(mkCIdent decl)))
