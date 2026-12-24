set -euo pipefail
td=/tmp/wt_strike14_lhsq_gpu/tools/deep-coarse-graining
bash hygiene.sh pr.md title.txt "$td"/*.md "$td"/STAGE1_VERDICT.json
if grep -inE '—|&mdash;|[[:space:]]–[[:space:]]|LPI-|SOP-|KG-|Strike[ -]?[0-9]|Round[ -]?[0-9]|DCG[-0-9]|Neon|Astra|Opus|/home/|gh[pousr]_[a-zA-Z0-9]{20,}|github_pat_|sk-[a-zA-Z0-9]{20,}|BEGIN .*PRIVATE KEY|AKIA[A-Z0-9]{16}|password[[:space:]]*=|secret[[:space:]]*=' "$td"/*; then exit 1; fi
cd "$td"
git ls-files -z . | xargs -0 file
test -z "$(git ls-files . | grep -Ei '\.(pt|pth|safetensors|bin|npz|ckpt|gguf|onnx|pkl|h5)$')"
echo WEIGHTS=0
