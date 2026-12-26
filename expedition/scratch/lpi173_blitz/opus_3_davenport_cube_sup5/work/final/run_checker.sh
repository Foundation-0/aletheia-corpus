#!/bin/bash
cd "$(dirname "$0")"
for mode in -v --fresh; do
  for m in DavenportSupport4And3DBox Box3DDavenportSpectrum Box3DSupport5Collapse Box3DSecondOrderGap Box3DSupport5GapClosure Box3DCubeLaw CheckAxioms; do
    s=$(date +%s)
    LEAN_PATH=build ~/.local/bin/leanchecker $mode $m < /dev/null > build/checker_${mode#--}_$m.log 2>&1
    e=$?
    echo "leanchecker $mode $m exit=$e $(( $(date +%s)-s ))s"
  done
done
echo DONE
