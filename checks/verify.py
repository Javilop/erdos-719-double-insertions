"""Rebuild both exhaustive checks and compare with the published record."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys


def main():
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or later")
    here = Path(__file__).resolve().parent
    blocks = []
    with TemporaryDirectory() as work:
        exe = Path(work) / "enumerate"
        cxx = os.environ.get("CXX", "c++")
        flags = ["-O3", "-Wall", "-Wextra", "-std=c++20"]
        if sys.platform == "darwin" and "CXX" not in os.environ:
            sdk = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
            flags += ["-isysroot", sdk, "-isystem", sdk + "/usr/include/c++/v1"]
        subprocess.run([cxx, *flags, "enumerate.cpp", "-o", str(exe)], cwd=here, check=True)
        for cmd in ([str(exe)], [sys.executable, "-EB", "cores.py"],
                    [sys.executable, "-EB", "controls.py"]):
            result = subprocess.run(cmd, cwd=here, text=True, capture_output=True)
            if result.returncode or result.stderr:
                raise SystemExit(result.stderr or f"{cmd} exited with {result.returncode}")
            blocks.append(result.stdout)
    record = "".join(blocks)
    print(record, end="")
    if record != (here / "counts.txt").read_text(encoding="utf-8"):
        raise SystemExit("The record differs from counts.txt")
    print("PASS. Matched the archived results.")


if __name__ == "__main__":
    main()
