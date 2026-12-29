set -eo pipefail
source env.sh
for stage in "$@"; do
 bash deliverable/guard.sh "$stage" 2>&1 | tee "$stage.log"
done
