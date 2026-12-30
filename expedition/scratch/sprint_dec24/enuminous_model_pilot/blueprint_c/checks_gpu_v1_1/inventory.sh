set -euo pipefail
find [REDACTED_SECRET:unix_home_path]/Projects/expedition/ -type f \( -name '*.pt' -o -name '*.pth' -o -name '*.safetensors' -o -name '*.bin' \) -print0 | LC_ALL=C sort -z > "checks_gpu_v1_1/$1.nul"
tr -cd '\0' < "checks_gpu_v1_1/$1.nul" | wc -c
sha256sum "checks_gpu_v1_1/$1.nul"
