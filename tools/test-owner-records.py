# SPDX-License-Identifier: Apache-2.0
"""Mutation controls on local copies. No mutation of a deployed index or capture."""
from pathlib import Path
import runpy
import shutil
import tempfile

root = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(root/'tools/owner_records.py'))
verify = api['records']
registry = verify(root)
print('verified', len(registry))
manifest, = root.glob('CertiFFI/Programs/*/Evidence/records.tsv')

for case in ('missing', 'duplicate', 'no owner', 'wrong owner', 'unlisted', 'executable',
             'linked', 'edited', 'header', 'empty', 'bad id', 'duplicate id', 'forged lock',
             'missing archive', 'traversal', 'extra owner', 'duplicate pin', 'unknown kind',
             'inline pin', 'missing pin', 'changed pin'):
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        tools = d/'tools'
        tools.mkdir()
        for path in ('owner-index.tsv', 'lock.tsv'):
            shutil.copy(root/'tools'/path, tools)
        ev = d/manifest.parent.relative_to(root)
        shutil.copytree(manifest.parent, ev)
        shutil.copytree(manifest.parents[1]/'Checks', ev.parent/'Checks')
        index = tools/'owner-index.tsv'
        records = ev/'records.tsv'
        file = ev/'claims.tsv'
        original = file.read_text()
        if case == 'missing':
            file.unlink()
        if case == 'duplicate':
            records.write_text(records.read_text()+records.read_text().splitlines()[1]+'\n')
        if case == 'no owner':
            shutil.rmtree(ev)
        if case == 'wrong owner':
            ev.parent.rename(ev.parent.with_name('Other'))
        if case == 'unlisted':
            (ev/'extra.tsv').touch()
        if case == 'executable':
            file.chmod(0o755)
        if case == 'linked':
            file.unlink()
            file.symlink_to(manifest.parent/file.name)
        if case == 'edited':
            file.write_text(original+' ')
        if case == 'forged lock':
            index.write_bytes(index.read_bytes()+b'\n')
        if case == 'extra owner':
            shutil.copytree(ev, ev.parents[1]/'Other/Evidence')
        if case in ('traversal', 'unknown kind', 'missing archive'):
            rows = records.read_text().splitlines()
            i = next(i for i, row in enumerate(rows) if row.startswith('artifact\t'))
            parts = rows[i].split('\t')
            if case == 'traversal':
                parts[1] = '../outside'
            elif case == 'unknown kind':
                parts[0] = 'other'
            else:
                parts[2] = '0'*64
            rows[i] = '\t'.join(parts)
            records.write_text('\n'.join(rows)+'\n')
        validate = verify
        if case in ('duplicate pin', 'inline pin', 'missing pin', 'changed pin'):
            # Isolate the test reader and all captures from the approved store.
            name = 'evidence/pins.tsv'
            h = api['sha']
            data = registry[name]
            store = d/'captures'
            shutil.copytree(api['STORE'], store)
            validate = runpy.run_path(str(root/'tools/owner_records.py'))['records']
            validate.__globals__['STORE'] = store
            capture = store/h(data)
            if case == 'duplicate pin':
                forged = data + data.splitlines(keepends=True)[1]
                (store/h(forged)).write_bytes(forged)
                records.write_text(records.read_text().replace(h(data), h(forged)))
            if case == 'inline pin':
                (ev/name).write_bytes(data)
                records.write_text(records.read_text().replace('artifact\t'+name, 'data\t'+name))
            if case == 'missing pin':
                capture.unlink()
            if case == 'changed pin':
                capture.write_bytes(data + b' ')
        if case == 'duplicate id':
            file.write_text(original+original.splitlines()[1]+'\n')
        if case == 'empty':
            file.write_text(original.splitlines()[0]+'\n')
        if case == 'header':
            file.write_text('wrong'+original)
        if case == 'bad id':
            file.write_text(original.replace(original.splitlines()[1].split('\t')[0], ''))
        # Exercise structural validation even with consistent outer digests.
        if case in ('duplicate', 'header', 'duplicate id', 'empty', 'bad id', 'duplicate pin',
                    'traversal', 'unknown kind', 'missing archive', 'inline pin'):
            h = api['sha']
            records.write_text(records.read_text().replace(h(original.encode()), h(file.read_bytes())))
            before = h(index.read_bytes())
            index.write_text('sha256\n'+h(ev.parent.name.encode()+b'\0'+records.read_bytes())+'\n')
            lock = tools/'lock.tsv'
            lock.write_text(lock.read_text().replace(before,h(index.read_bytes())))
        try:
            validate(d)
        except (ValueError, OSError) as error:
            if case == 'duplicate pin' and 'duplicate evidence/pins.tsv key' not in str(error):
                raise
            if case == 'inline pin' and 'wrong kind evidence/pins.tsv' not in str(error):
                raise
            print('PASS',case)
        else:
            raise AssertionError(case)

# The generated table is optional before regen. If present, only a byte-exact
# copy of the verified artifact may collapse to the single logical facts path.
with tempfile.TemporaryDirectory() as td:
    scratch = Path(td)
    owner = scratch/manifest.parents[1].relative_to(root)
    (owner/'Evidence').mkdir(parents=True)
    shutil.copy(manifest, owner/'Evidence/records.tsv')
    key = next(k for k in registry if k.startswith('facts/'))
    generated = owner/'Inputs'/key
    generated.parent.mkdir(parents=True)

    def project():
        target = Path(tempfile.mkdtemp(dir=base))
        logical = target/'tools'/key
        logical.parent.mkdir(parents=True)
        logical.write_bytes(registry[key])
        api['replay'](scratch, target)
        if (target/generated.relative_to(scratch)).exists() or logical.read_bytes() != registry[key]:
            raise AssertionError('duplicate or changed facts')

    with tempfile.TemporaryDirectory() as base:
        project()
        generated.write_bytes(registry[key])
        project()
        for case in ('changed facts', 'linked facts'):
            generated.unlink()
            if case == 'changed facts':
                generated.write_bytes(registry[key]+b' ')
            else:
                generated.symlink_to(manifest)
            try:
                project()
            except ValueError as exc:
                expected = 'generated facts mismatch' if case == 'changed facts' else 'linked record'
                if expected not in str(exc):
                    raise
                print('PASS', case)
            else:
                raise AssertionError(case)
