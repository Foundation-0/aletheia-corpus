ulimit -v 149000
E="$HOME/Projects/expedition"
for pair in 'Moissanite-Labs/transverse-interp|Interpretability of adapter edits and intervention order in affine routing' 'Moissanite-Labs/siliquant|SiliQuant quantization and low rank residual singular energy' 'Moissanite-Labs/hone|Hone iterative refinement stability and Jury controls' 'Foundation-0/math0|Pure math of signed permutations and exact rational affine composition' 'Foundation-0/silic0n|Fixed point arithmetic substrate for integer saturation in RTL';do
 python3 -I -B "$E/tools/org_repo_router_gate.py" --repo "${pair%|*}" --kind study --topic "${pair#*|}" --json
done
