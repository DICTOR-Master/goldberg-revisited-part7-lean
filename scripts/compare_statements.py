# Goldberg Revisited Part VII (DICTO, with Claude Code): adapted from Part IV's compare_statements.py. Check that every theorem
# stated in Challenge.lean is stated word for word in Solution.lean, and that the definitions block of Challenge.lean (from
# `namespace GoldbergRevisited` to `-- END DEFINITIONS`) is the Parts I-II block of GoldbergRevisited/Statement.lean (verbatim,
# first in that module) followed by the namespace Dodecahedra of GoldbergRevisited/Statement7.lean (verbatim). The Dodecahedra
# definitions write points `pt ![x, y, z]` and real numerals of two or more `nr k`, so they elaborate no numeral of `ℝ≥0∞`
# or `ℝ`; their one auxiliary proof term (`NeZero 3`, first needed by `goldberg12VIII`) is needed by no Parts I-II
# definition, so it gets the same name on both sides. Definitions of the Parts I-II block must not be defined again elsewhere;
# no other library file may open the namespace Dodecahedra. The comparator is the final judge.
# Usage: python3 compare_statements.py <Challenge.lean> <Solution.lean> <dir containing GoldbergRevisited/>
import re, sys, os
ch, so, root = sys.argv[1], sys.argv[2], sys.argv[3]
norm = lambda t: ' '.join(t.split())
def theorems(text):
    return {m.group(1): norm(m.group(0)) for m in re.finditer(r'^theorem (\S+)(.*?):=', text, re.S | re.M)}
def defs(text):
    return {m.group(2): norm(m.group(1)) for m in re.finditer(r'^((?:noncomputable )?def (\S+).*?)(?=\n\n|\n/-|\n--|\Z)', text, re.S | re.M)}
C, S = open(ch).read(), open(so).read()
tc, ts = theorems(C), theorems(S)
bad = 0
for n, t in tc.items():
    if ts.get(n) != t:
        bad += 1; print('THEOREM DIFFERS OR MISSING:', n)
if C.count('sorry') != len(tc): bad += 1; print('Challenge: sorry count differs from theorem count')
if 'sorry' in S: bad += 1; print('Solution contains sorry')
lib = os.path.join(root, 'GoldbergRevisited')
stmt = open(os.path.join(lib, 'Statement.lean')).read()
s7 = open(os.path.join(lib, 'Statement7.lean')).read()
sblock = stmt[stmt.index('namespace GoldbergRevisited'):stmt.index('namespace Octahedra')].rstrip()
dblock = s7[s7.index('namespace Dodecahedra'):s7.index('end Dodecahedra') + len('end Dodecahedra')]
if re.search(r':= by|\bmatch\b|\bfun\s*\||!₂|\binner\b', dblock):
    bad += 1; print('Statement7.lean: a Dodecahedra definition contains a proof, a match, a !₂ point or an inner product')
cblock = C[C.index('namespace GoldbergRevisited'):C.index('-- END DEFINITIONS') + len('-- END DEFINITIONS')]
if cblock != sblock + '\n\n' + dblock + '\n\n-- END DEFINITIONS':
    bad += 1; print('DEFINITIONS BLOCK OF Challenge.lean IS NOT Statement.lean (Parts I-II), then Statement7.lean (Dodecahedra), verbatim')
d1 = defs(sblock)
for f in sorted(os.listdir(lib)):
    if not f.endswith('.lean') or f in ('Statement.lean',):
        continue
    src = open(os.path.join(lib, f)).read()
    if f != 'Statement7.lean' and re.search(r'^namespace (GoldbergRevisited\.)?Dodecahedra\b', src, re.M):
        bad += 1; print('namespace Dodecahedra ALSO OPENED IN', f)
    for n in d1:
        if re.search(r'^(?:noncomputable )?(?:def|abbrev) ' + re.escape(n) + r'\b', src, re.M):
            bad += 1; print('DEFINITION ALSO IN', f + ':', n)
print('theorems', len(tc), 'Parts I-II definitions', len(d1), 'Part VII definitions', len(defs(dblock)))
print('FINAL ok' if bad == 0 else 'FINAL FAIL (%d)' % bad)
