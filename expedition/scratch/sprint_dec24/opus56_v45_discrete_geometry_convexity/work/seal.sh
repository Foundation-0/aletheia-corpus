set -e
cd ~/Projects/expedition/scratch/sprint_dec24/opus56_v45_discrete_geometry_convexity/deliverable
sums(){ find . -type f -not -path './.lake/*' -not -name SHA256SUMS | sed 's|^\./||' | LC_ALL=C sort | tr '\n' '\0' | xargs -0 sha256sum > SHA256SUMS; }
touch verifier_receipt.txt; sums
python3 -I -B src/verify_package.py > ../work/receipt.txt; cp ../work/receipt.txt verifier_receipt.txt; sums
python3 -I -B src/verify_package.py | diff - verifier_receipt.txt && sha256sum -c --quiet SHA256SUMS && echo sealed $(wc -l < SHA256SUMS)
