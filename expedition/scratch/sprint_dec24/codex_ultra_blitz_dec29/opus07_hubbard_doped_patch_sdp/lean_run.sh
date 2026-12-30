#!/bin/bash
# one lock acquisition: build, leanchecker --fresh, axioms
cd "$(dirname "$0")"; echo "lock acquired $(date +%T)"
s=$SECONDS; timeout 240 lake build 2>&1 | tail -n 25; b=${PIPESTATUS[0]}; echo "lake build rc=$b seconds=$((SECONDS-s)) $(date +%T)"
[ $b -eq 0 ] || exit 1
mkdir -p lean_dev
printf 'import HubbardDopedLowerBound\nopen HubbardDoped\n#print axioms cert_sound\n#print axioms star_relaxation_bound\n#print axioms thermodynamic_bound\n#print axioms torus_split\n#print axioms moment_nonneg\n' > lean_dev/Ax.lean
lake env lean lean_dev/Ax.lean 2>&1
s=$SECONDS; timeout 600 lake env leanchecker --fresh HubbardDopedLowerBound 2>&1 | tail -n 5; r=${PIPESTATUS[0]}; echo "leanchecker --fresh HubbardDopedLowerBound rc=$r seconds=$((SECONDS-s)) $(date +%T)"
