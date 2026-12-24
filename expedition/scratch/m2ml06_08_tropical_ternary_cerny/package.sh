set -eu
d="$c/studies/tropical-ternary-cerny-ml-bounds"
mkdir -p "$d"
cp "$s/workflow.yml" "$c/.github/workflows/verify-tropical-ternary-cerny.yml"
sed 's/M2ML06_08_CERT/BOUNDS_CERT/g' "$s/verify_m2ml06_08.py" > "$d/verify_bounds.py"
sed 's/verify_m2ml06_08/verify_bounds/g' "$s/test_mutants.py" > "$d/test_mutants.py"
sed -e 's/verify_m2ml06_08/verify_bounds/g' -e 's/M2ML06_08_CERT/BOUNDS_CERT/g' "$s/README.md" > "$d/README.md"
cp "$s/M2ML06_08_CERT.json" "$d/BOUNDS_CERT.json"
cp "$s/"{PLAN,PROOFS}.md "$d/"
sed -i "s/[[:blank:]]*$//" "$d/PLAN.md"
cd "$d"
sha256sum BOUNDS_CERT.json PLAN.md PROOFS.md README.md test_mutants.py verify_bounds.py > SHA256SUMS
sha256sum -c SHA256SUMS
