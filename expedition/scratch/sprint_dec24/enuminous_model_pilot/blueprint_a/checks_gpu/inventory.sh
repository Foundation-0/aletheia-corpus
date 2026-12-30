set -euo pipefail
export LC_ALL=C
find [REDACTED_SECRET:unix_home_path]/Projects/expedition/ \( -type f -o -type l \) \( -iname '*.pt' -o -iname '*.pth' -o -iname '*.safetensors' -o -iname '*.bin' \) -printf '%p\t%s\t%T@\t%i\n' | sort
