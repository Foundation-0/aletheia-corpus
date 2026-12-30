g=$V/gates; F="--satisfiable-hypotheses lean"; T=$g/pr101/EntropicMadelung; L=$g/pr101/CLAIMS_LOCK.json; cli() { python3 -I -B $V/cli.py "$@"; }
run() { local n=$1; shift; "$@" > $g/$n.log 2>&1; echo "$n rc $? at ${SECONDS}s"; }
run pr101_verify cli $R claims-lock verify $T --lock $L --axioms $F --json &
run pr101_generate cli $R claims-lock generate $T --out $g/pr101_new_lock.json --force --axioms $F --json &
run pr101_audit_check cli $R audit-check $T --claims-lock $L $F &
wait
cmp $g/pr101_new_lock.json $L && echo "new lock is byte-identical to CLAIMS_LOCK.json"
