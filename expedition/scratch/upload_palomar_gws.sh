#!/usr/bin/env bash
set -euo pipefail

SRC_DIR="${1:-$HOME/Projects/expedition/palomar-submissions}"
PARENT_ID="${2:-}"
FOLDER_NAME="${3:-palomar-submissions}"

if ! command -v gws >/dev/null 2>&1; then
  echo "ERROR: gws not found on PATH" >&2
  exit 1
fi

if [[ ! -d "$SRC_DIR" ]]; then
  echo "ERROR: source directory not found: $SRC_DIR" >&2
  exit 1
fi

if [[ -z "$PARENT_ID" ]]; then
  echo "Creating Google Drive folder: $FOLDER_NAME"
  PARENT_ID="$(gws drive files create --json "{\"name\":\"${FOLDER_NAME}\",\"mimeType\":\"application/vnd.google-apps.folder\"}" --format json | jq -r '.id')"
  if [[ -z "$PARENT_ID" || "$PARENT_ID" == "null" ]]; then
    echo "ERROR: failed to create Drive folder" >&2
    exit 1
  fi
  echo "Created Drive folder id=$PARENT_ID"
fi

for f in "$SRC_DIR"/*.md; do
  [[ -e "$f" ]] || continue
  base="$(basename "$f")"
  echo "Uploading $base -> folder $PARENT_ID ..."
  gws drive +upload "$f" --parent "$PARENT_ID" --name "$base" --format json | jq -c '{id, name, mimeType}'
done

echo "DONE: folder_id=$PARENT_ID url=https://drive.google.com/drive/folders/${PARENT_ID}"
