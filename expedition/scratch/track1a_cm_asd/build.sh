#!/bin/bash
set -eu
exec flock /tmp/lean_build.lock bash -ec '
  lean --version
  lake build
  lake env "$HOME/.local/bin/leanchecker" --fresh CmAsdCore
  echo "leanchecker --fresh RC=0"
'
