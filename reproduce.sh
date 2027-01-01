#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | tee /dev/stderr | grep -q 'version 4.19.0'
mkdir -p verification_replay
python3 verification_stage9/direct/check_direct_gap.py | tee verification_replay/direct_check.log
python3 verification_stage9/direct/gen_p19.py | tee verification_replay/p19_generator.log
for f in low9_p19_data/cert_*.txt; do cmp "$f" "verification_stage9/direct/p19_cert/$(basename "$f")"; done
python3 generate_stage9_audit.py
lake build LonelyRunner LonelyRunner.LowNineP19Native 2>&1 | tee verification_replay/build_stage9.log
lake env lean AuditStage9.lean >verification_replay/core_axioms_stage9.log
lake env lean AuditStage9Native.lean >verification_replay/native_axioms_stage9.log
python3 generate_stage9_audit.py verification_replay/core_axioms_stage9.log verification_replay/native_axioms_stage9.log | tee verification_replay/axiom_summary_stage9.txt
if [[ "${1:-}" == "--rerun-direct" ]]; then
    cd verification_stage9/direct
    g++ -std=c++17 -O3 -march=native -fopenmp low_nine_search.cpp -o /tmp/lr_low_nine_search
    g++ -std=c++17 -O3 -march=native -fopenmp low_nine_audit.cpp -o /tmp/lr_low_nine_audit
    for p in $(cat cover.txt); do /tmp/lr_low_nine_search "$p" 16 0 3000000 >"p$p.out" 2>"p$p.log"; done
    for p in 13 17 19 23 29 211; do /tmp/lr_low_nine_audit "$p" 16 1 3000000 >"audit/p$p.out" 2>"audit/p$p.log"; done
    python3 check_direct_gap.py
fi
