set -eu
cd deliverable/lean
lean --version
echo 'lake build --wfail'
python3 -I -B ../../measure.py lake build --wfail
for mod in Records.Base Records.Hamming Records.Johnson Records.Parity Records.Dual Records; do
 echo "fresh replay $mod"
 python3 -I -B ../../measure.py lake env "$HOME/.local/bin/leanchecker" --fresh -v "$mod"
done
