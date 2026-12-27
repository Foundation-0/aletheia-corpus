#!/bin/sh
# mk.sh NAME IMPORT : compile A-file NAME on top of olean IMPORT, producing D<NAME>.olean
n=$1; i=$2
{ printf 'import %s\nopen Lean.Grind Std\nset_option autoImplicit false\nset_option linter.unusedSectionVars false\nnamespace UniversalCertUnification\n' "$i"; cat "$n.lean"; echo "end UniversalCertUnification"; } > "D$n.lean"
LEAN_PATH=. timeout 110 lean -j2 -o "D$n.olean" "D$n.lean" 2>&1 | head -${3:-70}
