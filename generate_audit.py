#!/usr/bin/env python3
"""Generate and validate the transitive Lean axiom audit for each owned theorem."""
import re, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
names=[]
for src in sorted((ROOT/'LonelyRunner').glob('*.lean')):
    names.extend(re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',src.read_text(),re.M))
assert len(names)==len(set(names)), 'duplicate theorem names'
(ROOT/'Audit.lean').write_text('import LonelyRunner\n\n'+'\n'.join('#print axioms LonelyRunner.'+n for n in names)+'\n')
if len(sys.argv)>1:
    report=Path(sys.argv[1]).read_text()
    known={'propext','Classical.choice','Quot.sound'}
    seen={}
    for match in re.finditer(r"'LonelyRunner\.([A-Za-z0-9_]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",report,re.S):
        n, axioms=match.groups()
        assert n not in seen, n
        deps=set(a.strip() for a in (axioms or '').split(',') if a.strip())
        assert deps <= known, (n,deps-known)
        seen[n]=deps
    assert set(seen)==set(names), (len(seen),len(names),sorted(set(names)-set(seen)))
    print(f'PASS: {len(seen)} owned theorem declarations, all audited transitively.')
    print('Allowed axiom names only: '+', '.join(sorted(known)))
    print(f'No axioms: {sum(not a for a in seen.values())}; standard axioms only: {sum(bool(a) for a in seen.values())}.')
    print('No sorryAx or compiler/native-evaluation axiom in any audited theorem.')
else:
    print(f'Generated Audit.lean for {len(names)} owned theorems.')
