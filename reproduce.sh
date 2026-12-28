#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.19.0'
mkdir -p verification_replay
generated=(LonelyRunner/Sporadic.lean LonelyRunner/Arithmetic.lean LonelyRunner/Census9.lean LonelyRunner/Census10.lean LonelyRunner/Families.lean LonelyRunner/RootPilot.lean Audit.lean)
sha256sum "${generated[@]}" > verification_replay/generated_before.sha256
python3 generate.py
python3 generate_census.py
python3 generate_families.py
python3 generate_roots.py
python3 generate_audit.py
sha256sum -c verification_replay/generated_before.sha256
lake build LonelyRunner 2>&1 | tee verification_replay/build.log
lake env lean Audit.lean > verification_replay/axioms.log
python3 generate_audit.py verification_replay/axioms.log | tee verification_replay/axioms_summary.txt
