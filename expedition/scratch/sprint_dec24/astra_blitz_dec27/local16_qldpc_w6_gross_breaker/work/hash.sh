set -euo pipefail
cd deliverable
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | while IFS= read -r path;do sha256sum "$path";done > SHA256SUMS
sha256sum -c SHA256SUMS >../work/sums.log
wc -l SHA256SUMS
