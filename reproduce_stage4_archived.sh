#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | tee /dev/stderr | grep -q 'version 4.19.0'
sha256sum -c p19_data/SHA256SUMS.txt
if [[ "${1:-}" == "--regenerate" ]]; then
  mkdir -p lr_lean_p19_work
  g++ -std=c++17 -O3 -march=native -fopenmp p19_certificate.cpp -o lr_lean_p19_work/p19_certificate
  lr_lean_p19_work/p19_certificate 19 14 1 800000 >lr_lean_p19_work/generator.out 2>lr_lean_p19_work/generator.log
  for f in p19_data/cert_*.txt; do cmp "$f" "lr_lean_p19_work/${f##*/}"; done
fi
mkdir -p verification_replay
python3 check_terminals.py | tee verification_replay/terminal_python.log
python3 generate_stage4_audit.py
lake build LonelyRunner LonelyRunner.P19Consequence LonelyRunner.P19SpectrumNative 2>&1 | tee verification_replay/build.log
lake env lean AuditStage4.lean >verification_replay/core_axioms.log
lake env lean AuditP19Stage4Native.lean >verification_replay/native_axioms.log
python3 generate_stage4_audit.py verification_replay/core_axioms.log verification_replay/native_axioms.log | tee verification_replay/summary.txt
