set -euo pipefail
for mode in plain opt warnings; do
    case "$mode" in
      plain) args=(-I -B) ;;
      opt) args=(-I -O -B) ;;
      warnings) args=(-I -B -W error) ;;
    esac
    python3 "${args[@]}" verify.py > "$P/$mode.json" 2> "$P/$mode.err"
    test ! -s "$P/$mode.err"
    cmp "$P/$mode.json" ERDOS_634_CERT.json
    python3 "${args[@]}" census.py "$P/open6" "$P/v8.tsv" | cmp - census.tsv
    sha256sum "$P/$mode.json"
done
cp ERDOS_634_CERT.json "$P"
