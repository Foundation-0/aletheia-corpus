#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
cd "$build"
s203=c1d7e747bc3a060f6fd4c15bfb66a62ece87208c:studies/hilbert-book-signed-inertia/lean
for f in CatZeroCone BookPath BookMetric BookSupport Book; do
  git -C "$M" show "$s203/$f.lean" > "$f.lean"
  if [ "$f" = Book ]; then printf '\n#print axioms HilbertBook.Book.cone\n' >> "$f.lean"; fi
  lean -j3 -o "$f.olean" "$f.lean" > "$f.log" 2>&1 || { head -30 "$f.log"; exit 1; }
  echo "$f RC=0"
done
