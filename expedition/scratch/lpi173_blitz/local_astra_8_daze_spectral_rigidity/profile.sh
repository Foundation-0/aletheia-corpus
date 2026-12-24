for line in 41 59 77 94 104; do
  head -n "$line" PrimeBands.lean > "$OUT/Pr$line.lean"
  timeout 10 lean -DwarningAsError=true "$OUT/Pr$line.lean" > "$OUT/pr$line.log"
  echo "$line $?"
done
