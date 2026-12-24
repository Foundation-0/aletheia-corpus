set -euo pipefail
d=/tmp/wt_strike15_alpha_lru_gpu/tools/alpha-lru-layer2
cd "$d"
sha256sum *.md *.py *.sh STAGE1_VERDICT.json *.csv > SHA256SUMS
sha256sum -c SHA256SUMS
git add *.md *.py *.sh STAGE1_VERDICT.json *.csv SHA256SUMS
git diff --cached --stat
git diff --cached --check
test "$(git ls-files . | wc -l)" -eq 13
if git grep --cached -inE '—|&mdash;|[[:space:]]–[[:space:]]|LPI-|SOP-|KG-|Strike[ -]?[0-9]|Round[ -]?[0-9]|DCG-|Neon|Astra|Opus|/home/|gh[pousr]_[a-zA-Z0-9]{20,}|github_pat_|sk-[a-zA-Z0-9]{20,}|BEGIN .*PRIVATE KEY|AKIA[A-Z0-9]{16}|password[[:space:]]*=|secret[[:space:]]*=' -- .; then exit 1; fi
test -z "$(git ls-files . | grep -Ei '\.(pt|pth|safetensors|bin|npz|ckpt|gguf|onnx|pkl|h5)$')"
echo WEIGHTS=0
git ls-files -z . | xargs -0 file
cd "$OLDPWD"
bash hygiene.sh "$d"/*.md "$d"/STAGE1_VERDICT.json title.txt pr.md
bash check_final.sh
