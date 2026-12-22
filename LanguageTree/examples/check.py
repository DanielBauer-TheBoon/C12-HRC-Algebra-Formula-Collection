"""Reproduce the examples. Add --cross for C11 and JavaScript, or --lean after lake build."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

from returns import ORDER_DIGEST

HERE = Path(__file__).resolve().parent


def run(*command, capture=False):
    return subprocess.run(command, cwd=HERE, check=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def check_c():
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d) / ("order15.exe" if sys.platform == "win32" else "order15")
        run("cc", "-std=c11", "-O2", "Anwendung/order15.c", "-o", str(binary))
        out = run(str(binary), "stream", capture=True).replace(b"\r\n", b"\n")
        assert out.count(b"\n") == 356138 + 3
        assert sha256(out).hexdigest() == ORDER_DIGEST
        assert run(str(binary), "encode", "0330", "000F", capture=True).strip() == b"HRCQ-015.1 order 033F 01"
        assert run(str(binary), "decode", "033F", "01", capture=True).strip() == b"0330 000F"
        print("C11 passed 356,138 order records and rejected 177,344 unused ranks.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument("--cross", action="store_true", help="require cc and Node.js")
    options.add_argument("--lean", action="store_true", help="compare compiled Lean functions")
    args = options.parse_args()
    run(sys.executable, "-B", "Example.py", "--check")
    run(sys.executable, "-B", "scan.py", *(["--lean"] if args.lean else []))
    run(sys.executable, "-B", "returns.py")
    if args.cross:
        run("node", "check.js")
        check_c()
    print("All requested example checks passed.")
