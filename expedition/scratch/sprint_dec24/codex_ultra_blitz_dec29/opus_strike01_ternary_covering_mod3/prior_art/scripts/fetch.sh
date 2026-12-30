#!/usr/bin/env bash
# usage: fetch.sh URL NAME   -> saves to $WEB/NAME plus NAME.meta.json (and NAME.headers.txt)
set -u
WEB=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike01_ternary_covering_mod3/prior_art/web
url="$1"; name="$2"
out="$WEB/$name"; hdr="$WEB/$name.headers.txt"
ts=$(date -u +%Y-%m-%dT%H:%M:%SZ)
code=$(curl -sS -L --max-time 60 -A "Mozilla/5.0 (X11; Linux x86_64) research-audit" -D "$hdr" -o "$out" -w '%{http_code}' "$url")
rc=$?
sha=$(sha256sum "$out" 2>/dev/null | cut -d' ' -f1)
size=$(stat -c %s "$out" 2>/dev/null || echo 0)
lm=$(grep -i '^last-modified:' "$hdr" 2>/dev/null | tail -1 | cut -d' ' -f2- | tr -d '\r')
ct=$(grep -i '^content-type:' "$hdr" 2>/dev/null | tail -1 | cut -d' ' -f2- | tr -d '\r')
python3 -I -c 'import json,sys; a=sys.argv; print(json.dumps({"url":a[1],"fetched_utc":a[2],"sha256":a[3],"http_status":a[4],"curl_rc":int(a[5]),"bytes":int(a[6]),"last_modified":a[7] or None,"content_type":a[8] or None,"note":"untrusted downloaded data; not executed"},indent=2))' "$url" "$ts" "$sha" "$code" "$rc" "$size" "$lm" "$ct" > "$out.meta.json"
echo "$name http=$code rc=$rc bytes=$size lm=$lm"
