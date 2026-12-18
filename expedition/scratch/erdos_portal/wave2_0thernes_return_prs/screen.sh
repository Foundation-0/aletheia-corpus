set -euo pipefail
key=$1
dir=$(dirname "$(realpath "$0")")
bin="${GITLEAKS_BIN:-gitleaks}"
git diff --check origin/main HEAD
git diff --binary origin/main HEAD > "$dir/$key.patch"
git show -s --format='%an <%ae>%n%cn <%ce>%n%B' HEAD > "$dir/$key.commit"
test "$(git rev-list --count origin/main..HEAD)" = 1
test "$(git show -s --format='%an <%ae>' HEAD)" = 'Ahraz Arifuddin <shahid@askaconsult.com>'
file=$(mktemp)
trap 'rm -f "$file"' EXIT
cat "$dir/$key."{patch,title,body,commit} > "$file"
if grep -inE 'LPI-|SOP-|STRIKE-|EXP-|CS-|P698|P702|O08|O10|Probe |AUDIT-|Wave |K-(0[6-9]|1[0-5])|/home/|/Users/|\.gemini/|expedition/|Astra|Codex|Gemini|Neon|Claude|GPT|OpenAI|Aletheia|Co-Authored-By|__pycache__|\.pyc\b|\.safetensors|\.(gguf|pt|pth|ckpt|onnx)\b|gh[pousr]_|github_pat_|sk-[[:alnum:]]{18}|AKIA[A-Z0-9]{16}|PRIVATE KEY' "$file"; then exit 1; fi
test -z "$(find . -name __pycache__ -o -name '*.pyc' -o -name '*.safetensors' -o -name '*.gguf')"
"$bin" stdin --no-banner --redact < "$file"
echo "PASS $key"
sha256sum "$dir/$key.patch" | cut -d' ' -f1
