set -euo pipefail
C=checks_gpu_v1_1
bash "$C/inventory.sh" after >> "$C/inventory.log"
cmp "$C/before.nul" "$C/after.nul"
test -z "$(find . -type f \( -name '*.pt' -o -name '*.pth' -o -name '*.safetensors' -o -name '*.bin' \) -print -quit)"
echo "PASS WEIGHTS=0 new across Expedition, 0 in Blueprint C" >> "$C/inventory.log"
cat "$C/inventory.log"
