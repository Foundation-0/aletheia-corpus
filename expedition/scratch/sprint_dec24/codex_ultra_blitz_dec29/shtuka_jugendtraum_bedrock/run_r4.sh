#!/usr/bin/env bash
# R4 parity: three interpreter modes, byte-identical stdout, zero stderr bytes.
set -u
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
V=verify_shtuka_bedrock.py
{
echo "R4 parity receipt | $(date -u +%Y-%m-%dT%H:%M:%SZ) | $(python3 --version 2>&1)"
echo "AST lint: bare assert statements = $(python3 -I -B -c 'import ast,sys;t=ast.parse(open(sys.argv[1]).read());print(sum(isinstance(n,ast.Assert) for n in ast.walk(t)))' $V)"
echo "AST lint: float literals = $(python3 -I -B -c 'import ast,sys;t=ast.parse(open(sys.argv[1]).read());print(sum(isinstance(n,ast.Constant) and isinstance(n.value,(float,complex)) for n in ast.walk(t)))' $V)"
echo "AST lint: imports = $(python3 -I -B -c 'import ast,sys;t=ast.parse(open(sys.argv[1]).read());print(sorted({a.name for n in ast.walk(t) if isinstance(n,ast.Import) for a in n.names}|{n.module for n in ast.walk(t) if isinstance(n,ast.ImportFrom)}))' $V)"
i=0
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  i=$((i+1))
  python3 $flags $V > r4_out_$i.txt 2> r4_err_$i.txt; rc=$?
  echo "python3 $flags $V | exit $rc | stdout $(wc -c < r4_out_$i.txt) B | stderr $(wc -c < r4_err_$i.txt) B | sha256 $(sha256sum r4_out_$i.txt | cut -d' ' -f1)"
done
cmp -s r4_out_1.txt r4_out_2.txt && cmp -s r4_out_1.txt r4_out_3.txt && echo "R4 3/3 byte-identical: YES" || echo "R4 3/3 byte-identical: NO"
tail -1 r4_out_1.txt
} > R4.txt
cp r4_out_1.txt verify_stdout.txt
rm -f r4_out_2.txt r4_out_3.txt r4_out_1.txt r4_err_1.txt r4_err_2.txt r4_err_3.txt
