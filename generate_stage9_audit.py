#!/usr/bin/env python3
"""Audit new Stage 9 theorem declarations. Prior Stage 8 full audit is preserved."""
import re,sys
from pathlib import Path
root=Path(__file__).resolve().parent
def getnames(p): return re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',p.read_text(),re.M)
core=[]; native=[]
for src in sorted((root/'LonelyRunner').glob('LowNine*.lean')):
    (native if src.stem.endswith('Native') else core).extend(getnames(src))
def write(path,mod,names):
    (root/path).write_text('import '+mod+'\n\n'+'\n'.join('#print axioms LonelyRunner.'+n for n in names)+'\n')
write('AuditStage9.lean','LonelyRunner.LowNineTree',core)
write('AuditStage9Native.lean','LonelyRunner.LowNineP19Native',native)
def audit(path,names,extra):
    seen={}
    known={'Classical.choice','Quot.sound','propext'} | extra
    for m in re.finditer(r"'LonelyRunner\.([A-Za-z0-9_]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(path).read_text(),re.S):
        n,ax=m.groups(); deps=set(a.strip() for a in (ax or '').split(',') if a.strip())
        assert deps <= known,(n,deps-known)
        assert n not in seen,n
        seen[n]=deps
    assert set(seen)==set(names),(len(seen),len(names))
    print(f'PASS: {len(seen)} new declarations; allowed: {", ".join(sorted(known))}')
    print(f'No axioms: {sum(not a for a in seen.values())}; native dependency: {sum("Lean.ofReduceBool" in a for a in seen.values())}; no sorryAx.')
if len(sys.argv)>1:audit(sys.argv[1],core,set())
if len(sys.argv)>2:audit(sys.argv[2],native,{'Lean.ofReduceBool'})
