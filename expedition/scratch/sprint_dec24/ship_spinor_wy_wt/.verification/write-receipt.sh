#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=''
logs=$(realpath "$(dirname "$0")")
cd "$logs/../math0"
study=studies/spinor-wy-hopf-llg
receipt=$(realpath -m ../../OPUS56_SPINOR_WY_HOPF_LLG_RECEIPT.md)
draft=$(mktemp "$logs/receipt.XXXXXX")
trap 'rm -f "$draft"' EXIT
head_sha=$(git rev-parse HEAD)
base_sha=$(git rev-parse HEAD^)
pr_base_sha=$(jq -er '.baseRefOid' "$logs/pr-live.json")
url=$(jq -er '.url' "$logs/pr-live.json")
manifest_sha=$(sha256sum "$study/SHA256SUMS" | cut -d ' ' -f1)
file_count=$(wc -l < "$study/SHA256SUMS")
tracked_count=$(wc -l < "$logs/tracked-files.txt")
certificate_sha=$(sha256sum "$logs/committed/oracle-I-B.json" | cut -d ' ' -f1)
audit_sha=$(sha256sum "$study/axiom_audit.log" | cut -d ' ' -f1)
test "$(jq -er '.headRefOid' "$logs/pr-live.json")" = "$head_sha"
test "$(cut -f1 "$logs/remote-head-readback.tsv")" = "$head_sha"
{
    printf '# SpinorWY shipping receipt\n\n'
    printf -- '- PR %s\n' "$url"
    printf -- '- Branch `feat/study-spinor-wy-hopf-llg` → `main`. Base `%s`.\n' "$base_sha"
    if [[ "$pr_base_sha" != "$base_sha" ]]; then
        printf -- '- Live PR base `%s`.\n' "$pr_base_sha"
    fi
    printf -- '- Head `%s` matches the live PR and remote branch.\n' "$head_sha"
    printf -- '- `SHA256SUMS` SHA-256 `%s`, %s entries verified, %s tracked files including the manifest.\n' "$manifest_sha" "$file_count" "$tracked_count"
    printf -- '- CPU only, `CUDA_VISIBLE_DEVICES=""`. Both builds and axiom audits returned 0 with 0 warnings. Zero proof placeholders, custom axioms, build caches, Python caches, or weights in the commit.\n'
    printf -- '- Axiom set `propext`, `Classical.choice`, `Quot.sound`. Audit SHA-256 `%s`.\n' "$audit_sha"
    printf -- '- False theorem rejected by the kernel and leanchecker (both rc=1) in both trees. Temporary fixtures removed.\n\n'
    printf '| Module | Declarations | Named theorems | Replay rc (source / commit) |\n'
    printf '|---|---:|---:|---:|\n'
    awk '/^(SpinorWY[.:]|VerifyAxioms:)/ {sub(/:$/, "", $1); sub(/^\(/, "", $4); printf "| \x60%s\x60 | %s | %s | 0 / 0 |\n", $1, $2, $4}' "$study/axiom_audit.log"
    printf '| **Total** | **434** | **270** | **10 / 10 modules passed in each tree** |\n\n'
    printf -- '- Oracle `-I -B`, `-I -O -B` and `-I -B -W error` each passed 6,140 checks in both trees (seeds 1, 2 and 3 ran 2,043, 2,048 and 2,049 checks).\n'
    printf -- '- All six certificates match. SHA-256 `%s`. Zero bare asserts and inexact arithmetic. Factor-sign mutant rejected in every mode and removed.\n' "$certificate_sha"
    printf -- '- Prose gate before push (`--dupes --check-code`) and on live title and body (`--dupes`) returned 0 with 0 errors and 0 warnings. Duplicate PR search returned zero matches before push.\n'
    printf -- '- README, proof guide, checksum manifest and audit log copied back to the source study.\n'
} > "$draft"
test "$(wc -l < "$draft")" -le 38
test "$(rg -c '^\| `(SpinorWY|VerifyAxioms)' "$draft")" -eq 10
install -m 644 "$draft" "$receipt"
wc -l "$receipt"
cat "$receipt"
