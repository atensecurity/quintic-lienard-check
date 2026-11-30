#!/bin/sh
# Consistency checks that keep the verification setup honest. Run from the repo root (make lean-sync).
#  1. Makefile TARGETS  ==  requiredTargets in lean/scripts/AxiomAudit.lean  (same set of theorem names)
#  2. every lean/Lie5/*.lean module is imported by lean/Lie5.lean (no orphan files that escape the build/audit)
#  3. lean/lean-toolchain, the Mathlib tag in lean/lakefile.toml and inputRev in lean/lake-manifest.json agree
# Pure text checks: no Lean build needed. Exits non-zero on any mismatch.
set -u
fail=0

mk=$(awk '/^TARGETS/{f=1} f{print} f&&!/\\$/{exit}' Makefile | grep -o 'Lie5\.[A-Za-z0-9_.'"'"']*' | sort -u)
au=$(awk '/^def requiredTargets/{f=1} f{print} f&&/\]$/{exit}' lean/scripts/AxiomAudit.lean | grep -o '`Lie5\.[A-Za-z0-9_.'"'"']*' | tr -d '`' | sort -u)
if [ -z "$mk" ] || [ -z "$au" ]; then echo "sync: could not parse target lists"; fail=1
elif [ "$mk" != "$au" ]; then
  echo "sync: Makefile TARGETS and AxiomAudit requiredTargets differ:"
  t1=$(mktemp); t2=$(mktemp)
  printf '%s\n' "$mk" > "$t1"; printf '%s\n' "$au" > "$t2"
  echo "  (< only in Makefile, > only in AxiomAudit.lean)"
  diff "$t1" "$t2" | grep '^[<>]' | sed 's/^/    /'
  rm -f "$t1" "$t2"
  fail=1
else
  echo "sync: targets ok ($(printf '%s\n' "$mk" | wc -l | tr -d ' ') theorems in both lists)"
fi

for f in lean/Lie5/*.lean; do
  m=$(basename "$f" .lean)
  grep -q "^import Lie5\.$m\$" lean/Lie5.lean || { echo "sync: lean/Lie5.lean does not import Lie5.$m"; fail=1; }
done
[ $fail -eq 0 ] && echo "sync: all modules imported"

tc=$(sed 's/.*://' lean/lean-toolchain | tr -d ' \n')
rev=$(grep -A3 'name = "mathlib"' lean/lakefile.toml | sed -n 's/^rev = "\(.*\)"/\1/p')
inp=$(grep '"inputRev"' lean/lake-manifest.json | head -1 | sed 's/.*"inputRev": "\(.*\)".*/\1/')
if [ "$tc" = "$rev" ] && [ "$rev" = "$inp" ]; then echo "sync: toolchain, lakefile and manifest agree ($tc)"
else echo "sync: version mismatch: lean-toolchain=$tc lakefile rev=$rev manifest inputRev=$inp"; fail=1; fi

[ $fail -eq 0 ] || { echo "check_sync: FAILED"; exit 1; }
echo "check_sync: ok"
