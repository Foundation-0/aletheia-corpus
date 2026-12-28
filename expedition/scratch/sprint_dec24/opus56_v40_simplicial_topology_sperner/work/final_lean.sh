cd "$1"; W="$2"
rm -rf .lake; S=$SECONDS
lake build --wfail > $W/build.txt 2>&1; echo "build exit $? in $((SECONDS-S)) s, warnings $(grep -ci warning $W/build.txt)"
lake env lean $W/gen_audit.lean
{ echo "import SimplicialTopology"; echo; echo "/-! Prints the axioms behind every public theorem of the package. -/"; echo; sed 's/^/#print axioms /' $W/names.txt; echo; } > PrintAxioms.lean
( lake env lean PrintAxioms.lean > ../data/lean_axioms_receipt.txt; echo "axioms exit $?" ) &
( lake env lean PrintVerdicts.lean > ../data/lean_verdicts.txt; echo "verdicts exit $?" ) &
wait
python3 -I -B ../src/generate.py > /dev/null
echo "receipts ready"
S=$SECONDS; lake env "$HOME/.local/bin/leanchecker" --fresh -v SimplicialTopology < /dev/null > $W/leanchecker.txt 2>&1; echo "leanchecker exit $? in $((SECONDS-S)) s"
echo DONE
