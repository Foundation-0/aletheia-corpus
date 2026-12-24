set -eu
for m in "$@"; do
  echo "Compiling $m" 
  "$L" -DautoImplicit=false -DwarningAsError=true -R "$W" -o "$S/$m.olean" "$W/$m.lean" > "$S/$m.log" 2>&1 || { head -80 "$S/$m.log"; exit 1; }
done
