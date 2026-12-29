#!/bin/bash
cd "$(dirname "$0")/../deliverable"; ../work/g.sh lake build --wfail > ../work/build.out 2>&1; echo "RC=$?" >> ../work/build.out
