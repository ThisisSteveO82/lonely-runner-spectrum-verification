#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | tee /dev/stderr | grep -q 'version 4.19.0'
sha256sum -c p19_data/SHA256SUMS.txt
(cd p17_data && sha256sum -c SHA256SUMS.txt)
mkdir -p verification_replay
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [[ "${1:-}" == "--regenerate" ]]; then
  g++ -std=c++17 -O3 -march=native -fopenmp p17_certificate.cpp -o "$tmp/p17_certificate"
  mkdir -p "$tmp/p17_data"
  (cd "$tmp"; ./p17_certificate 17 16 1 800000 >generator.out 2>generator.log)
  for f in p17_data/cert_*.txt; do cmp "$f" "$tmp/$f"; done
  cp "$tmp/generator.log" verification_replay/generator_p17.log
fi
python3 check_terminals.py | tee verification_replay/terminal_p19_python.log
cp p17_directions.json "$tmp/p17_directions_original.json"
python3 check_p17_terminals.py | tee verification_replay/terminal_p17_python.log
cmp p17_directions.json "$tmp/p17_directions_original.json"
python3 generate_p17.py "$tmp/lean"
cmp LonelyRunner/P17Directions.lean "$tmp/lean/P17Directions.lean"
cmp LonelyRunner/P17Native.lean "$tmp/lean/P17Native.lean"
python3 generate_stage7_audit.py
lake build LonelyRunner LonelyRunner.P19Consequence LonelyRunner.PlaneClassificationNative 2>&1 | tee verification_replay/build.log
lake env lean AuditStage7.lean >verification_replay/core_axioms.log
lake env lean AuditStage7Native.lean >verification_replay/native_axioms.log
python3 generate_stage7_audit.py verification_replay/core_axioms.log verification_replay/native_axioms.log | tee verification_replay/axiom_summary.txt
