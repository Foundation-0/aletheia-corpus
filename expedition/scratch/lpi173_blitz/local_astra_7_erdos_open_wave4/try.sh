#!/usr/bin/env bash
set -e
source "$W/env.sh"
export LEAN_PATH="$W/check2:$(cat "$W/path")"
lean -j2 -DwarningAsError=true "$@"
