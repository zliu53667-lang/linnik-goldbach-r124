"""Independently rerun the external R124 numerical checks (Python 3.9+)."""
import argparse
import difflib
import hashlib
from pathlib import Path
import subprocess
import sys


def run(*args, capture=False):
    return subprocess.run(
        [sys.executable, "-B", *args], cwd=CERT, check=True,
        stdout=subprocess.PIPE if capture else None,
    ).stdout


ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true",
                        help="enable C++ undefined-behaviour checks")
    args = parser.parse_args()
    if not __debug__ or sys.version_info < (3, 9):
        raise SystemExit("Use Python 3.9 or newer with assertions enabled.")
    for path in ("pressure.txt", "check.txt", "local.txt", "witness.json"):
        if not (CERT / path).is_file():
            raise SystemExit("Missing certificate input " + path)
    expected = (CERT / "check.txt").read_bytes()
    print("Checking all 81 directions, local factors and 150 bands ...", flush=True)
    fresh = run("verify.py", "--all", *(["--audit"] if args.audit else []), capture=True)
    if fresh != expected:
        diff = difflib.unified_diff(expected.decode().splitlines(True),
                                    fresh.decode().splitlines(True),
                                    fromfile="check.txt", tofile="fresh")
        sys.stderr.writelines(diff)
        raise SystemExit("The regenerated table differs from the committed table.")
    print("Ledger SHA-256", hashlib.sha256(fresh).hexdigest(), flush=True)
    print(fresh.splitlines()[-1].decode(), flush=True)
    for script in ("export_lean.py", "export_rates.py"):
        run(script, "--check")
    run("extra.py")
    print("External checks passed. Run lake build separately for the Lean theorems.")


if __name__ == "__main__":
    main()
