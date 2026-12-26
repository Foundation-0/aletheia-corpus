set -eu
export V=4.34.1
fc=../_sources/formal-conjectures
cp "$fc"/FormalConjecturesForMathlib/Data/Nat/Full.lean .check/Full.lean
.check/lean -R .check -o .check/4.34.1/Full.olean .check/Full.lean
{
echo 'import Full'
sed '/-- BEGIN FC definitions/,$d' Erdos936FromAbc.lean
sed -n '30,35p' "$fc"/FormalConjectures/ErdosProblems/936.lean
echo 'end Erdos936'
sed '1,/-- END FC definitions/d' Erdos936FromAbc.lean
for f in two_pow_add_one two_pow_sub_one factorial_add_one factorial_sub_one; do
echo "#print axioms erdos_936_${f}_of_abc"
echo "#print axioms Erdos936.erdos_936.variants.${f}_of_abc"
done
} > .check/FCcheck.lean
.check/lean -DautoImplicit=false -DrelaxedAutoImplicit=false .check/FCcheck.lean
