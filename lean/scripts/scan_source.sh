#!/bin/sh
# Paranoid source scan: reject constructs that can smuggle unproven or untrusted facts past the kernel.
# Usage: scan_source.sh <dir-or-files...>   (run from lean/)
# Comments are stripped before matching (line comments and block comments).
set -u
fail=0
BANNED='\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bdecide\s*\+native\b|\bunsafe\b|\bpartial\b|\bimplemented_by\b|@\[extern|@\[csimp|\bopaque\b|\bLean\.ofReduceBool\b|\bofReduceBool\b|\btrustCompiler\b|\bsyntax\b|\bmacro\b|\bmacro_rules\b|\belab\b|\belab_rules\b|\brun_cmd\b|\brun_elab\b|\brun_meta\b|\binitialize\b|\bbuiltin_initialize\b|\battribute \[(local )?(simp|instance|default_instance|reducible)|\bset_option (maxHeartbeats|maxRecDepth|debug\.|trace\.|compiler|pp\.)|\bimport Lean\b|\bimport Lake\b'
for f in $(find "$@" -name '*.lean' -not -path '*/.lake/*' -not -path '*/scripts/*'); do
  # strip /- ... -/ blocks (non-nested approx) and -- line comments
  stripped=$(perl -0777 -pe 's{/-.*?-/}{ my $s=$&; $s =~ s/[^\n]//g; $s }gse; s{--[^\n]*}{}g' "$f")
  hits=$(printf '%s\n' "$stripped" | grep -n -E "$BANNED" || true)
  if [ -n "$hits" ]; then
    echo "BANNED construct in $f:"; printf '%s\n' "$hits" | sed 's/^/    /'; fail=1
  fi
done
if [ $fail -ne 0 ]; then echo "scan_source: FAILED"; exit 1; fi
echo "scan_source: ok"
