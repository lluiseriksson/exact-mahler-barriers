#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
export PYTEST_ADDOPTS="-p no:cacheprovider"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

python scripts/verify_zero_float.py
pytest -v -W error
(
    cd lean
    lean --version
    lake clean && lake build --wfail
) | tee "$scratch/lake.txt"
python - "$scratch/lake.txt" <<'PY'
import re
import sys
from pathlib import Path
src = Path("lean/Barriers.lean").read_text()
require = re.findall(r"^theorem (\w+)",src,re.M)
reports = re.findall(r"'Barriers\.(\w+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
if not require or sorted(require) != sorted(r[0] for r in reports):
    raise SystemExit("Missing or repeated audit report")
for name, items in reports:
    if items and not set(items.split(", ")) <= {"propext","Quot.sound","Classical.choice"}:
        raise SystemExit(name+" failed the dependency audit")
if Path("lean/lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
    raise SystemExit("Wrong toolchain")
if re.findall(r"^import (.*)", src, re.M) != ["Init"]:
    raise SystemExit("Non-Init import")
print(len(reports), "symbolic theorems audited")
PY
(
    cd paper
    for pass in 1 2 3; do
        pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -output-directory="$scratch" main.tex > "$scratch/pass$pass.txt" || {
            tail -40 "$scratch/pass$pass.txt"
            exit 1
        }
        if grep -Ei 'warning|Overfull|Underfull|Missing character' "$scratch/main.log"; then exit 1; fi
        echo "LaTeX pass $pass clean"
    done
    pdfinfo "$scratch/main.pdf" > "$scratch/info"
    pdftotext -layout "$scratch/main.pdf" "$scratch/text"
    grep -E '^Author: +Lluis Eriksson$' "$scratch/info"
    grep -E '^Pages: +1[2-8]$' "$scratch/info"
    grep -E '^Page size: .+\(A4\)' "$scratch/info"
    if grep -nE '–|—|--|~|/srv/' main.tex "$scratch/text"; then exit 1; fi
    if grep -aq '/srv/' "$scratch/main.pdf"; then exit 1; fi
    cp "$scratch/main.pdf" main.pdf
)
