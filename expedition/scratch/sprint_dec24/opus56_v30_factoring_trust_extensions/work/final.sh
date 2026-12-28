cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v30_factoring_trust_extensions/deliverable/lean
rm -rf .lake
W=../../work
$W/lk.sh bash -c 'lake build --wfail > ../../work/raw_build.log 2>&1; echo "exit code $?" >> ../../work/raw_build.log
lake env lean PrintAxioms.lean > ../../work/raw_axioms.log 2>&1; echo "exit code $?" >> ../../work/raw_axioms.log
lake env "$HOME/.local/bin/leanchecker" --fresh -v FactoringTrustExt </dev/null > ../../work/raw_checker.log 2>&1; echo "exit code $?" >> ../../work/raw_checker.log'
echo done
