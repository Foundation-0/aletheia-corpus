set -e
cd wt_1337/lean
lake build Conjectures.FreimanSparse Conjectures.Erdos361OddTarget >../../target.log 2>&1
echo "lake build RC=$?"
for m in Conjectures.FreimanSparse Conjectures.Erdos361OddTarget; do
 lake env "$HOME/.local/bin/leanchecker" --fresh "$m" >"../../$m.log" 2>&1
 echo "$m --fresh RC=$?"
done
lake env lean ../../Axioms.lean >../../axioms.log
echo "axioms RC=$?"
cat ../../axioms.log
