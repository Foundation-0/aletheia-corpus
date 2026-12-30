#!/usr/bin/env bash
# Reproduce the blinded audit. Never writes into the read-only snapshot.
set -uo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
HERE="$(cd "$(dirname "$0")" && pwd)"
SNAP="${1:-[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1}"
W="$HERE/work"
mkdir -p "$W/logs" "$W/tmp" "$W/r4"
export TMPDIR="$W/tmp"
PY="${PYTHON:-python3}"
echo "python: $($PY --version)"

echo "== 1. snapshot integrity"
(cd "$SNAP" && sha256sum -c SHA256SUMS | awk '{print $NF}' | sort | uniq -c)

echo "== 2. candidate suite on a writable copy (snapshot is read-only)"
rm -rf "$W/candidate_run"; cp -a "$SNAP" "$W/candidate_run"; chmod -R u+w "$W/candidate_run"
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  tag=$(echo "$mode" | tr -d ' -')
  rm -rf "$W/r4/cand_$tag"; cp -a "$W/candidate_run" "$W/r4/cand_$tag"
done
pids=()
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  tag=$(echo "$mode" | tr -d ' -')
  for s in verify_classical_terwilliger.py independent_recheck.py mutate_classical_terwilliger.py; do
    ( cd "$W/r4/cand_$tag" && $PY $mode "$s" > "$W/logs/cand_${tag}_$s.out" 2> "$W/logs/cand_${tag}_$s.err"; echo $? > "$W/logs/cand_${tag}_$s.rc" ) &
    pids+=($!)
  done
done
wait "${pids[@]}"
for s in verify_classical_terwilliger.py independent_recheck.py mutate_classical_terwilliger.py; do
  for mode in IB IOB IBWerror; do
    printf '%-34s %-8s exit=%s stderr=%s stdout_sha=%s\n' "$s" "$mode" "$(cat "$W/logs/cand_${mode}_$s.rc")" \
      "$(wc -c < "$W/logs/cand_${mode}_$s.err")" "$(sha256sum < "$W/logs/cand_${mode}_$s.out" | cut -c1-16)"
  done
done
for f in verification_report.json independent_recheck_report.json mutation_report.json; do
  sha256sum "$W"/r4/cand_*/"$f" "$SNAP/$f" | awk '{print $1}' | sort -u | wc -l | xargs -I{} echo "$f distinct digests across 3 modes + snapshot: {}"
done
(cd "$W/candidate_run" && $PY -I -B run_r4.py > "$W/logs/run_r4.out" 2> "$W/logs/run_r4.err"; echo "run_r4 exit=$? stderr=$(wc -c < "$W/logs/run_r4.err")"; cat "$W/logs/run_r4.out")

echo "== 3. blinded zero-shared-code recheck, R4 parity"
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  tag=$(echo "$mode" | tr -d ' -')
  $PY $mode "$HERE/blinded_recheck_classical_terwilliger.py" "$SNAP" "$W/r4/blinded_$tag.json" \
    > "$W/logs/blinded_$tag.out" 2> "$W/logs/blinded_$tag.err"
  echo "blinded $mode exit=$? stderr=$(wc -c < "$W/logs/blinded_$tag.err") stdout_sha=$(sha256sum < "$W/logs/blinded_$tag.out" | cut -c1-16) report_sha=$(sha256sum < "$W/r4/blinded_$tag.json" | cut -c1-16)"
done
cmp "$W/logs/blinded_IB.out" "$W/logs/blinded_IOB.out" && cmp "$W/logs/blinded_IB.out" "$W/logs/blinded_IBWerror.out" && echo "blinded stdout byte-identical in all 3 modes"
cmp "$W/r4/blinded_IB.json" "$W/r4/blinded_IOB.json" && cmp "$W/r4/blinded_IB.json" "$W/r4/blinded_IBWerror.json" && echo "blinded report byte-identical in all 3 modes"
cp "$W/r4/blinded_IB.json" "$HERE/blinded_recheck_report.json"
cat "$W/logs/blinded_IB.out"

echo "== 4. adversarial probes (original candidate checkers)"
$PY -B "$HERE/blinded_adversarial_probes.py" "$SNAP" > "$W/logs/probes_orig.out" 2> "$W/logs/probes_orig.err"
grep -v '^ ' "$W/logs/probes_orig.out" || true

echo "== 5. hardening patch: apply to fresh copy, re-verify, re-probe"
rm -rf "$W/patched_release"; cp -a "$SNAP" "$W/patched_release"; chmod -R u+w "$W/patched_release"
(cd "$W/patched_release" && patch -p1 --no-backup-if-mismatch < "$HERE/candidate_hardening.patch" && sha256sum -c SHA256SUMS | awk '{print $NF}' | sort | uniq -c)
(cd "$W/patched_release" && for s in verify_classical_terwilliger.py independent_recheck.py mutate_classical_terwilliger.py run_r4.py; do
   $PY -I -B "$s" > "$W/logs/patched_$s.out" 2> "$W/logs/patched_$s.err"; echo "patched $s exit=$? stderr=$(wc -c < "$W/logs/patched_$s.err") :: $(cat "$W/logs/patched_$s.out")"; done)
$PY -I -B "$HERE/blinded_recheck_classical_terwilliger.py" "$W/patched_release" "$W/r4/blinded_patched.json" > "$W/logs/blinded_patched.out" 2>&1
echo "blinded recheck on patched tree: $(tail -1 "$W/logs/blinded_patched.out")"
rm -rf "$W/patched_probe_copy"; cp -a "$W/patched_release" "$W/patched_probe_copy"
$PY -B "$HERE/blinded_adversarial_probes.py" "$SNAP" "$W/patched_probe_copy" "$HERE/blinded_adversarial_probes_results_patched.json" \
  > "$W/logs/probes_patched.out" 2> "$W/logs/probes_patched.err"
grep -v '^ ' "$W/logs/probes_patched.out" || true
echo "== done"
