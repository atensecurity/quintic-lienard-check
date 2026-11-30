#!/bin/sh
# Fetch OpenAI's Lean proof of the quintic Lienard theorem into ./OAI and verify it.
# Source: https://github.com/openai/math, directory lean/OAI/Analysis/LienardCycles, at the pinned commit below.
# The files are OpenAI's (Apache-2.0). They are not stored in this repository; this script downloads them unmodified
# and checks every file against the SHA-256 list in OAI.sha256, which was recorded from the same commit.
set -eu
SHA=3344da59991ed94f9ba711217b29c1d760badfa6
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git clone -q --filter=blob:none --no-checkout https://github.com/openai/math "$tmp/src"
git -C "$tmp/src" sparse-checkout init --cone
git -C "$tmp/src" sparse-checkout set lean/OAI/Analysis/LienardCycles
git -C "$tmp/src" checkout -q "$SHA"
rm -rf OAI
mkdir -p OAI/Analysis
cp -R "$tmp/src/lean/OAI/Analysis/LienardCycles" OAI/Analysis/LienardCycles
cp "$tmp/src/lean/LICENSE" OAI/LICENSE
if command -v sha256sum >/dev/null 2>&1; then sha256sum -c --quiet OAI.sha256; else shasum -a 256 -c --quiet OAI.sha256; fi
n=$(ls OAI/Analysis/LienardCycles | wc -l | tr -d ' ')
test "$n" -eq 146 || { echo "expected 146 files, found $n"; exit 1; }
echo "fetched openai/math at $SHA: $n files, all checksums match"
