#!/bin/bash
# clean build, then a fresh kernel replay of every module; run under the host guard
. "$(dirname "$0")/../env.sh"; cd $R/work/final || exit 9
lake build --wfail > $R/work/final_build.log 2>&1; echo "build rc=$?"; tail -1 $R/work/final_build.log
O=$R/work/fresh; mkdir -p $O; rm -f $O/*
(ls Eim1Cert/*.lean | sed 's#/#.#;s#\.lean$##'; echo Eim1Cert) | xargs -P6 -I{} bash -c 's=$SECONDS; lake env $HOME/.local/bin/leanchecker --fresh {} </dev/null > '$O'/{}.log 2>&1; echo "{} rc=$?" >> '$O'/summary.txt'
echo "targets $(wc -l < $O/summary.txt) nonzero $(grep -vc ' rc=0$' $O/summary.txt)"
