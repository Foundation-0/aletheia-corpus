import os
import select
import subprocess
import time


class Gtp:
    def __init__(self, command, cwd=None):
        self.process = subprocess.Popen(
            command,
            cwd=cwd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
        self.pending = b""

    def ask(self, command):
        self.process.stdin.write((command + "\n").encode())
        self.process.stdin.flush()
        deadline = time.monotonic() + 600
        while b"\n\n" not in self.pending:
            if not select.select(
                [self.process.stdout], [], [], max(0, deadline - time.monotonic())
            )[0]:
                raise TimeoutError(command)
            chunk = os.read(self.process.stdout.fileno(), 65536)
            if not chunk:
                raise RuntimeError("GTP process closed during " + command)
            self.pending += chunk.replace(b"\r", b"")
        response, self.pending = self.pending.split(b"\n\n", 1)
        text = response.decode().strip()
        if not text.startswith("="):
            raise RuntimeError(text)
        return text[1:].strip()

    def close(self):
        if self.process.poll() is None:
            self.process.kill()
        self.process.communicate()
