# SPDX-License-Identifier: Apache-2.0
"""Validate owner data before exposing any records to a consumer."""
import atexit
import hashlib
import os
from pathlib import Path
import re
import shutil
import tempfile

HEX = re.compile('[a-f0-9]{64}')
PART = re.compile(r'[a-zA-Z0-9_][a-zA-Z0-9_.+-]*')
HEADERS = {
    'claim-deploy.tsv': 'claim stamp profile extends osw_release lock_sha requirements_sha',
    'claims.tsv': 'theorem statement program premises note status witness unexercised wkind',
    'deploy-params.tsv': 'profile constraint arg value',
    'deploy-programs.tsv': 'profile program extends osw_release lock_sha',
    'deployment.tsv': 'program profile runtime instance constraint bridge guard',
    'evidence/pins.tsv': 'file value image anchor why',
    'fidelity/stamps.tsv': 'id model chip image_sha replay_sha slices_sha coverage result signed date verdict',
    'fidelity/verdicts.tsv': 'id sha256 from checked_by date',
    'images.tsv': 'elf_sha256 path',
    'ladder.tsv': 'claim image_sha model chip stamp audit note',
    'program-gates.tsv': 'id kind generic grades instances row status tier satisfier',
    'program-profiles.tsv': 'profile constraint note',
    'programs.tsv': 'program elf_sha256 symbol_prefix',
}
REQUIRED = set(HEADERS)
SCHEMAS = {'program-profiles.tsv': 2, 'deploy-params.tsv': 3, 'evidence/pins.tsv': 2}
def _default_store():
    if os.environ.get('CF_CAPTURES_DIR'):
        return Path(os.environ['CF_CAPTURES_DIR'])
    base = Path(os.environ.get('CF_INPUTS_DIR', str(Path.home() / '.cache' / 'certiffi-inputs')))
    cand = base / 'captures'
    if cand.is_dir():
        return cand
    gb10 = Path('/home/doug/fleet/tools/enforce/cf-boundary/captures')
    return gb10 if gb10.is_dir() else cand


STORE = _default_store()


def check(ok, why):
    if not ok:
        raise ValueError(why)


def read(base, name):
    p = base
    for part in name.split('/'):
        check(PART.fullmatch(part), f'invalid record path {name}')
        p /= part
        check(not p.is_symlink(), f'linked record {p}')
    check(p.is_file() and not p.stat().st_mode & 0o111, f'missing or executable record {p} (if capture blob, run: python3 tools/fetch-inputs.py)')
    return p.read_bytes()


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse(data, name, header=None):
    lines = data.decode().splitlines()
    check(lines and (header is None or lines[0] == header), f'bad header {name}')
    fields = lines[0].split('\t')
    seen = set()
    result = []
    for line in lines[1:]:
        row = line.split('\t')
        check(len(row) == len(fields) and all(x.strip() for x in row[:SCHEMAS.get(name, 1)]), f'malformed {name}')
        key = tuple(row[:SCHEMAS.get(name, 1)])
        if name == 'evidence/pins.tsv':
            key = (key[0], int(key[1], 16))
        check(key not in seen, f'duplicate {name} key {key}')
        seen.add(key)
        result.append(row)
    check(result, f'empty {name}')
    return result


def ledger_rows(owner, kind, path, blob):
    check(kind == 'data' and path == f'ledgers/{owner}.tsv', 'invalid ledger owner')
    rows = parse(blob, path, 'clause\tkernel\tmechanism\tevidence\tverdict\tjustification')
    for row in rows:
        check(all(x.strip() for x in row), 'empty ledger field')
        check(row[0].startswith(f'CertiFFI.Programs.{owner}.'), 'cross-owner ledger row')
    return rows


def records(root):
    root = Path(root).resolve()
    lock = read(root, 'tools/lock.tsv').decode().splitlines()
    index = read(root, 'tools/owner-index.tsv')
    check([l for l in lock if l.split('\t')[1:2] == ['tools/owner-index.tsv']] ==
          ['file\ttools/owner-index.tsv\t'+sha(index)], 'unlocked owner index')
    expected = {r[0] for r in parse(index, 'index', 'sha256')}
    for name in ('ledger.tsv', 'ledgers'):
        p = root / 'tools' / name
        check(not p.exists() and not p.is_symlink(), 'global ledger shadow')
    owners = root / 'CertiFFI/Programs'
    check(not owners.is_symlink() and not owners.parent.is_symlink(), 'linked package')
    files = {}
    for d in sorted(owners.iterdir()):
        check(not d.is_symlink(), 'linked owner')
        ev = d / 'Evidence'
        if not ev.exists() and not ev.is_symlink():
            continue
        check(PART.fullmatch(d.name), 'invalid owner')
        manifest = read(d, 'Evidence/records.tsv')
        key = sha(d.name.encode() + b'\0' + manifest)
        check(key in expected, f'unregistered owner {d.name}')
        expected.remove(key)
        listed = {'records.tsv'}
        lines = manifest.decode().splitlines()
        check(len(lines) > 1 and lines[0] == 'kind\tpath\tsha256', 'bad inventory schema')
        for entry in lines[1:]:
            kind, path, digest = entry.split('\t')
            check(kind in ('artifact','check','data') and HEX.fullmatch(digest), 'invalid inventory')
            check(all(PART.fullmatch(p) for p in path.split('/')), f'bad schema {path}')
            check(path not in files and path != 'lock.tsv', f'duplicate record {path}')
            if kind == 'data':
                check(path.endswith(('.tsv','.txt')), 'non-data record')
                listed.add(path)
                blob = read(d, 'Evidence/'+path)
            elif kind == 'check':
                check(path.endswith('.py'), 'bad check')
                blob = read(d, 'Checks/'+path)
            else:
                check(not path.startswith(('evidence/check/', 'program-gates/')), 'external check')
                blob = read(STORE, digest)
            check(sha(blob) == digest, f'wrong digest {path}')
            check(path != 'ledger.tsv', 'global ledger record')
            if path.split('/')[0] == 'ledgers':
                ledger_rows(d.name, kind, path, blob)
            if path in HEADERS:
                expected_kind = 'artifact' if path == 'evidence/pins.tsv' else 'data'
                check(kind == expected_kind, f'wrong kind {path}')
                parsed = parse(blob, path, HEADERS[path].replace(' ', '\t'))
                if path == 'deployment.tsv':
                    for row in parsed:
                        check(row[2].startswith(f'CertiFFI.Programs.{d.name}.') and
                              all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", x)
                                  for x in (row[2],row[3],row[5],row[6])), 'invalid instance')
            if path.startswith('programs/') and path.endswith('/premises.tsv'):
                parse(blob, path, 'id kind constant statement owner evidence verdict level tie relation'.replace(' ', '\t'))
            files[path] = blob
        for p in ev.rglob('*'):
            check(not p.is_symlink() and (p.is_dir() or str(p.relative_to(ev)) in listed),
                  f'unlisted evidence {p}')
    check(not expected and REQUIRED <= files.keys(), 'missing owner or required records')
    programs = dict((r[0],r[1]) for r in parse(files['programs.tsv'], 'programs.tsv'))
    images = {r[0] for r in parse(files['images.tsv'], 'images.tsv')}
    check(set(programs.values()) <= images and all(HEX.fullmatch(i) for i in images), 'missing image')
    for program, profile, *_ in parse(files['deployment.tsv'], 'deployment.tsv'):
        check(program in programs and f'programs/{program}/premises.tsv' in files,
              'missing program or premises')
        check((profile, program) in {(r[0], r[1]) for r in parse(files['deploy-programs.tsv'], 'deploy-programs.tsv')},
              'missing profile')
    return files


def table(root, schema):
    path = schema + '.tsv'
    files = records(root)
    check(path in files, f'unknown schema {schema}')
    for d in (Path(root).resolve()/'CertiFFI/Programs').iterdir():
        p = d/'Evidence'/path
        if p.is_file() and p.read_bytes() == files[path]:
            return p
    return view(root)/'tools'/path


def rows(root, schema):
    return parse(records(root)[schema+'.tsv'], schema+'.tsv')


# The deployment package consumes flat tables and a file lock. Project verified
# logical names without writing to the checkout or changing its admission lock.


def view(root):
    root = Path(root).resolve()
    files = records(root)
    temp = tempfile.TemporaryDirectory(prefix='cf-records-')
    atexit.register(temp.cleanup)
    base = Path(temp.name)
    t = base / 'tools'
    check(not any(p.is_symlink() for p in (root/'tools').rglob('*')), 'linked tools')
    shutil.copytree(root/'tools', t, ignore=shutil.ignore_patterns('__pycache__'))
    locked = (t/'lock.tsv').read_text().splitlines()
    for key, data in files.items():
        dst = t/key
        if key.startswith('facts/') and dst.is_file():
            check(dst.read_bytes() == data, f'generated facts mismatch {key}')
            dst.unlink()
        check(not dst.exists() and not dst.is_symlink() and dst.resolve().is_relative_to(t), f'shadow {key}')
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
        locked.append(f'file\ttools/{key}\t{sha(data)}')
    (t/'lock.tsv').write_text('\n'.join(locked)+'\n')
    for f in ("lake-manifest.json", "lakefile.toml", "lean-toolchain"):
        shutil.copyfile(root / f, base / f)
    if (root / ".lake/packages").exists():
        (base / ".lake").mkdir()
        (base / ".lake/packages").symlink_to(root / ".lake/packages")
    return base


def replay(root, base):
    """Mirror the non-tool sources for the address scan. The verified records
    already have logical paths in the projection. Do not scan them twice."""
    root = Path(root).resolve()
    mapped = set()
    for manifest in root.glob("CertiFFI/Programs/*/Evidence/records.tsv"):
        mapped.add(manifest)
        for row in manifest.read_text().splitlines()[1:]:
            kind, rel, _ = row.split("\t")
            if kind == 'artifact' and rel.startswith('facts/'):
                # A6 already excludes the generated facts in tools/facts.
                # Suppress only the identical, verified input at its owner path.
                owner = manifest.parents[1]
                name = 'Inputs/' + rel
                if (owner/name).exists() or (owner/name).is_symlink():
                    check(read(owner, name) == read(base, 'tools/'+rel),
                          f'generated facts mismatch {rel}')
                    mapped.add(owner/name)
            if kind != 'artifact':
                mapped.add(manifest.parents[1]/('Checks' if kind == 'check' else 'Evidence')/rel)
    for src in root.iterdir():
        if src.name.startswith('.') or src.name == 'tools':
            continue
        check(not src.is_symlink(), f'linked source {src}')
        if src.is_dir():
            def skip(folder, items):
                excluded = set()
                for item in items:
                    p = Path(folder)/item
                    check(not p.is_symlink(), f'linked source {p}')
                    if item == '__pycache__' or p in mapped:
                        excluded.add(item)
                return excluded
            shutil.copytree(src, base/src.name, ignore=skip)
        else:
            shutil.copyfile(src, base/src.name)
    return base


if __name__ == '__main__':
    import sys
    print(len(records(sys.argv[1])), 'verified records')
