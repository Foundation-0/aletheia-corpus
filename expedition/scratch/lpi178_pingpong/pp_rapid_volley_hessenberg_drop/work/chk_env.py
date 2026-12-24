import shutil, subprocess
print("numpy:", end=" ")
try:
    import numpy as np
    print(np.__version__)
except Exception as e:
    print("MISSING", e)
print("gcc:", shutil.which("gcc"))
if shutil.which("gcc"):
    print(subprocess.run(["gcc","--version"],capture_output=True,text=True).stdout.splitlines()[0])
