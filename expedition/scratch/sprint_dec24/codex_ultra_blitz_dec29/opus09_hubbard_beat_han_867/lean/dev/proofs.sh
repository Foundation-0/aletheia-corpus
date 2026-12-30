#!/bin/bash
# proofs.sh: type-check the hand-written modules in dependency order, stopping at the first failure (run under guard.sh)
cd "$(dirname "$0")/.."
for m in ${@:-State Check Walk Pack Gram Sound Bound Reach}; do
  r=$(./c.sh $m 100 40); echo "$r"; case "$(tail -1 <<<"$r")" in *" rc 0 "*) ;; *) exit 1;; esac
done
