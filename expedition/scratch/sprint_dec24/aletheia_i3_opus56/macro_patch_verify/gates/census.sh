g=$V/gates; cd $V/explore; run() { local n=$1; shift; "$@" > $g/$n.log 2>&1; echo "$n rc $? at ${SECONDS}s"; }
(cd $V/limit && lake build > $g/limit_build.log 2>&1; run limit python3 -I -B $V/cli.py $R claims-lock generate Audited --out l.json --force --satisfiable-hypotheses lean) &
export LEAN_PATH=$(ls -d ~/sgbuild.zfRyEk/*/.lake/build/lib/lean | tr '\n' ':')
UNRANGED=1 run census_m0 python3 -B ask.py $g/m0.txt 1 $(cat mm_00) &
UNRANGED=1 run census_m1 python3 -B ask.py $g/m1.txt 1 $(cat mm_01) &
UNRANGED=1 run census_m2 python3 -B ask.py $g/m2.txt 1 $(cat mm_02) &
UNRANGED=1 run census_core python3 -B ask.py $g/core.txt 1 $(cat mods_core2.txt) &
wait
