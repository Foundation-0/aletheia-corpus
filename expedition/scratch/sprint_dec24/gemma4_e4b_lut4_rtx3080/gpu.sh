#!/bin/bash
set -eu
if [[ "$1-$2" == quality-B ]]; then
    ./guarded.sh ordered A || echo "Check A reference"
    ./guarded.sh ordered B || echo "Check B reference"
    ./guarded.sh replay check || echo "Use staged path for all tokens"
fi
exec ./guarded.sh "$@"
