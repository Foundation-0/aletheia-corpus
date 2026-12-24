import glob
import os
import shutil
import sqlite3
import tempfile


def main() -> None:
    patterns = [
        os.path.expanduser("~/.config/google-chrome*/Default/History"),
        os.path.expanduser("~/.config/google-chrome*/Profile */History"),
        os.path.expanduser("~/.config/chromium*/Default/History"),
    ]
    paths = []
    for pat in patterns:
        paths.extend(glob.glob(pat))
    if not paths:
        print("NO_CHROME_HISTORY_FOUND")
        return
    for p in sorted(set(paths))[:3]:
        td = tempfile.mkdtemp(prefix="chrome_hist_")
        try:
            dst = os.path.join(td, "History")
            shutil.copy2(p, dst)
            con = sqlite3.connect(dst)
            try:
                rows = con.execute(
                    "SELECT url, title FROM urls ORDER BY last_visit_time DESC LIMIT 10"
                ).fetchall()
            finally:
                con.close()
            print(f"PROFILE: {os.path.basename(os.path.dirname(p))}")
            for url, title in rows:
                print(f"  {url[:150]} | {(title or '')[:80]}")
        finally:
            shutil.rmtree(td, ignore_errors=True)


if __name__ == "__main__":
    main()
