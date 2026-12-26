#!/usr/bin/env bash
# R4 parity: Python oracle B and the certificate verifier under three
# interpreter modes, plus oracle A under four C builds.  No bytecode is written.
set -uo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
log=parity.log
: > "$log"
modes=("-I" "-I -O" "-I -W error")
ok=0
# 1. oracle B at Y=10^7 in three modes
ref=""
for m in "${modes[@]}"; do
  out=$(timeout -k 5 1800 python3 $m oracle/direct.py 10000000 8 | sha256sum | cut -d' ' -f1)
  echo "oracleB python3 $m sha=$out" >> "$log"
  if [ -z "$ref" ]; then ref=$out; elif [ "$out" != "$ref" ]; then echo "MISMATCH oracleB" >> "$log"; ok=1; fi
done
# 2. verifier on the 10^11 certificate (with oracle-B reference below 10^8) in three modes
for m in "${modes[@]}"; do
  r=$(timeout -k 5 3600 python3 $m controls/verify_cert.py census/c1e11.list census/c1e11.counts 100000000000 16 oracle/direct_1e8.list 100000000)
  echo "verify python3 $m -> $r" >> "$log"
  case "$r" in ACCEPT*) ;; *) ok=1 ;; esac
done
# 3. oracle A under four builds at X=10^9 (sorted output; thread order varies)
cref=""
for flags in "-O0" "-O2" "-O3 -march=native" "-O2 -fsanitize=undefined -fno-sanitize-recover"; do
  gcc $flags -fopenmp -Wall -Wextra -o /tmp/hits_parity census/hits.c || { ok=1; continue; }
  s=$(timeout -k 5 1800 /tmp/hits_parity 1000000000 | sort -k2,2n -k1,1n | sha256sum | cut -d' ' -f1)
  echo "oracleA gcc $flags sha=$s" >> "$log"
  if [ -z "$cref" ]; then cref=$s; elif [ "$s" != "$cref" ]; then echo "MISMATCH oracleA" >> "$log"; ok=1; fi
done
rm -f /tmp/hits_parity
echo "R4_PARITY $([ $ok -eq 0 ] && echo 3/3 || echo FAIL)" >> "$log"
cat "$log"
exit $ok
