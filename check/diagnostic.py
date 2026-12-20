"""Require named type errors on the fixed mutation. Run from the project root."""
from hashlib import file_digest
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from export import inspect

THEOREM = "Boundary.Board.sharp_constant"
# The other two replay binaries panic on this input. A crash cannot pass here.
CHECKS = {
    "leanchecker": ["--from-export"],
    "leanchecker-paranoid": ["--from-export"],
    "con-leche": [],
    "con-ron": [],
}


def digest(path):
    with open(path, "rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def require_mismatch(name, status, diagnostic):
    if status != 1 or not any(
        "type mismatch" in line and THEOREM in line for line in diagnostic.splitlines()
    ):
        raise SystemExit(f"{name} failed the negative control (status {status})\n{diagnostic}")


def main():
    binaries = json.loads(Path("audit/instruments.json").read_text())["binaries"]
    expected = json.loads(Path("audit/negative.json").read_text())["sha256"]
    with TemporaryDirectory() as tmp:
        bad = Path(tmp) / "invalid.ndjson"
        original = inspect("exports/sharp.ndjson.gz", bad)
        if original != json.loads(Path("audit/export.json").read_text()):
            raise SystemExit("Unexpected source export")
        if digest(bad) != expected:
            raise SystemExit("Unexpected mutation")
        for name, flags in CHECKS.items():
            exe = shutil.which(name)
            if not exe or digest(exe) != binaries[name]:
                raise SystemExit(f"Missing or unpinned checker: {name}")
            result = subprocess.run(
                [exe, *flags, str(bad)], stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT, text=True, timeout=600,
            )
            require_mismatch(name, result.returncode, result.stdout)
            print(f"PASS. {name} reported a type mismatch in {THEOREM}.", flush=True)
        if digest(bad) != expected:
            raise SystemExit("The damaged input changed during replay")


if __name__ == "__main__":
    main()
