#!/bin/sh
set -eu
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; assert __debug__ and sys.version_info >= (3,10); print(sys.version.split()[0])'
(
cd proofs
export LEAN_PATH=.
lean --version
for f in Core Cycle Guards Windows Layout Route; do
  lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
)
for name in verify earliest boundary intervals audit; do
  python3 "python/$name.py"
done
