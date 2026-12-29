cd "$1" || exit 1
SECONDS=0; lake build --wfail > build.log 2>&1; b=$?; echo "build rc $b in ${SECONDS}s"; tail -1 build.log
( lake env "$HOME/.local/bin/leanchecker" --fresh A380592Congruence </dev/null > c1.log 2>&1; echo "leanchecker A380592Congruence rc $? at ${SECONDS}s"; tail -3 c1.log ) &
( lake env "$HOME/.local/bin/leanchecker" --fresh AxiomAudit </dev/null > c2.log 2>&1; echo "leanchecker AxiomAudit rc $? at ${SECONDS}s"; tail -3 c2.log ) &
wait
lake env lean AxiomAudit.lean > audit.txt; echo "audit rc $?"; sed "s/^'[^']*' //" audit.txt | sort | uniq -c
