#!/usr/bin/env python3
"""Separate kernel-only and explicitly native audits; never allow sorryAx."""
import re,sys
from pathlib import Path
root=Path(__file__).resolve().parent
def getnames(p): return re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',p.read_text(),re.M)
core=[]; native=[]
for src in sorted((root/'LonelyRunner').glob('*.lean')):
    (native if src.stem in ('P19Native','P19Consequence','P19TerminalNative','P19SpectrumNative','P17Native','P17SpectrumNative','P17GapNative','NearGapNative','PlaneClassificationNative') else core).extend(getnames(src))
assert len(set(core+native))==len(core+native)
def write(path,mod,names):
    (root/path).write_text('import '+mod+'\n\n'+'\n'.join('#print axioms LonelyRunner.'+n for n in names)+'\n')
write('AuditStage7.lean','LonelyRunner',core)
write('AuditStage7Native.lean','LonelyRunner.P19Consequence\nimport LonelyRunner.PlaneClassificationNative',native)
def audit(path,names,extra):
    seen={}
    known={'Classical.choice','Quot.sound','propext'} | extra
    for m in re.finditer(r"'LonelyRunner\.([A-Za-z0-9_]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(path).read_text(),re.S):
        n,ax=m.groups(); deps=set(a.strip() for a in (ax or '').split(',') if a.strip())
        assert deps <= known,(n,deps-known)
        assert n not in seen,n
        seen[n]=deps
    assert set(seen)==set(names),(len(seen),len(names),sorted(set(names)-set(seen)))
    print(f'PASS: {len(seen)} declarations; allowed: {", ".join(sorted(known))}')
    print(f'No axioms: {sum(not a for a in seen.values())}; native dependency: {sum("Lean.ofReduceBool" in a for a in seen.values())}; no sorryAx.')
if len(sys.argv)>1:
    audit(sys.argv[1],core,set())
if len(sys.argv)>2:
    audit(sys.argv[2],native,{'Lean.ofReduceBool'})
