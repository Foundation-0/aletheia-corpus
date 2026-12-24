set -eu
"$L" -j2 -DautoImplicit=false -DwarningAsError=true -o "$1.olean" "$1.lean" > "$1.log" 2>&1 || { head -60 "$1.log"; exit 1; }
