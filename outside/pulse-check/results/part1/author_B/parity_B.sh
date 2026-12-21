#!/bin/zsh
# usage: parity_B.sh script mode_tag "flags" args...
W=<work>/recompute_B
s=$1; tag=$2; fl=$3; shift 3
PYFLAGS="$fl" $W/sb_B.sh $W/$s "$@" > $W/parity/${s%.py}__$tag.out 2> $W/parity/${s%.py}__$tag.err
echo "$s $tag rc=$? $(shasum -a 256 $W/parity/${s%.py}__$tag.out | cut -c1-20)"
