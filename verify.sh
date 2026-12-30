#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
echo 'lake env lean -j2 -DwarningAsError=true Key.lean'
lake env lean -j2 -DwarningAsError=true Key.lean
echo 'Lean: exit 0'
echo 'python3 check.py'
python3 check.py
echo 'Python: exit 0'
