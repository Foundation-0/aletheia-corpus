#!/bin/bash
# fresh kernel replay of every module, four at a time; run under the host guard
cd "$(dirname "$0")/../../deliverable/lean"; O="$PWD/../../work/fresh"; mkdir -p $O; rm -f $O/*
ls Eim1Cert/*.lean | sed 's#/#.#;s#\.lean$##' | cat - <(echo Eim1Cert) | xargs -P5 -I{} bash -c 's=$SECONDS; lake env '"$HOME"'/.local/bin/leanchecker --fresh {} </dev/null > '$O'/{}.log 2>&1; echo "{} rc=$? $((SECONDS-s))s" >> '$O'/summary.txt'
sort $O/summary.txt; echo "bad: $(grep -vc 'rc=0' $O/summary.txt)"
