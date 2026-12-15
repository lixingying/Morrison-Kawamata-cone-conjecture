"""Optional replay of the six independent Lean files. Requires prebuilt mathlib."""
from pathlib import Path
import argparse, hashlib, os, re, subprocess, tempfile
here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--review', type=Path, default=here.parents[2])
parser.add_argument('--lean', default='lean')
parser.add_argument('--packages', type=Path, help='Lake packages directory. Defaults to the current LEAN_PATH.')
parser.add_argument('--save', action='store_true', help='Regenerate Checks.tsv')
args = parser.parse_args()
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
env = dict(os.environ)
if args.packages:
    paths = sorted(args.packages.resolve().glob('*/.lake/build/lib/lean'))
    assert any((p / 'Mathlib.olean').is_file() for p in paths)
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
version = subprocess.check_output([args.lean,'--version'], env=env, text=True).strip()
print(version, flush=True)
assert 'version 4.32.2' in version
allowed = {'propext','Classical.choice','Quot.sound'}
rows = ['Source\tDeclaration\tReported axioms']
signatures = ['Source\tDeclaration\tElaborated type with parameters']
for row in (here / 'Sources.sha256').read_text().splitlines():
    h, name = row.split('  ',1)
    assert Path(name).name == name
    content = (args.review / name).read_bytes()
    assert hashlib.sha256(content).hexdigest() == h, name
    expected = re.findall(r'^#print axioms (\S+)',content.decode(),flags=re.M)
    assert expected and len(set(expected)) == len(expected)
    with tempfile.TemporaryDirectory() as tmp:
        # Only the temporary copy gets extra read-only diagnostics.
        diagnostic = '\n' + ''.join(
            '#check @' + ident + '\n' for ident in expected)
        (Path(tmp)/name).write_bytes(content+diagnostic.encode())
        result = subprocess.run([args.lean, '-DwarningAsError=true', name],
                                env=env, cwd=tmp, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = result.stdout
    if result.returncode:
        raise RuntimeError(out[:1510])
    seen = []
    for ident, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", out):
        traits = [s.strip() for s in axioms.split(',') if s.strip()]
        assert set(traits) <= allowed, (ident, traits)
        rows.append('\t'.join([name, ident, ', '.join(sorted(traits))]))
        seen.append(ident)
    assert sorted(seen) == sorted(expected), (name, expected, out)
    lines = out.splitlines()
    starts = [i for i,line in enumerate(lines) if line.lstrip('@').startswith(tuple(expected))]
    if len(starts)!=len(expected):
        raise RuntimeError((name,len(starts),out[-1350:]))
    for ident,i,j in zip(expected,starts,starts[1:]+[len(lines)]):
        assert lines[i].lstrip('@').startswith(ident),(ident,lines[i])
        typ = ' '.join(' '.join(lines[i:j]).split())
        assert ':' in typ and '...' not in typ and 'depends on axioms' not in typ, typ
        signatures.append('\t'.join([name,ident,typ]))
    print(name, len(seen), 'checked', flush=True)
data = '\n'.join(rows)+'\n'
target = here / 'Checks.tsv'
if args.save:
    target.write_text(data)
else:
    assert target.read_text() == data
typefile = here/'Types.tsv'
data = '\n'.join(signatures)+'\n'
if args.save:
    typefile.write_text(data)
else:
    assert typefile.read_text()==data
print(len(rows)-1, 'printed declarations across all six files. No statement outside these files is checked here.')
