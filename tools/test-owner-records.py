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
             'missing archive', 'traversal', 'extra owner', 'duplicate pin', 'unknown kind'):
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
        if case == 'duplicate pin':
            file = ev/'evidence/pins.tsv'
            original = file.read_text()
        if case in ('duplicate pin','duplicate id'):
            file.write_text(original+original.splitlines()[1]+'\n')
        if case == 'empty':
            file.write_text(original.splitlines()[0]+'\n')
        if case == 'header':
            file.write_text('wrong'+original)
        if case == 'bad id':
            file.write_text(original.replace(original.splitlines()[1].split('\t')[0], ''))
        # Exercise structural validation even with consistent outer digests.
        if case in ('duplicate', 'header', 'duplicate id', 'empty', 'bad id', 'duplicate pin',
                    'traversal', 'unknown kind', 'missing archive'):
            h = api['sha']
            records.write_text(records.read_text().replace(h(original.encode()), h(file.read_bytes())))
            before = h(index.read_bytes())
            index.write_text('sha256\n'+h(ev.parent.name.encode()+b'\0'+records.read_bytes())+'\n')
            lock = tools/'lock.tsv'
            lock.write_text(lock.read_text().replace(before,h(index.read_bytes())))
        try:
            verify(d)
        except (ValueError, OSError):
            print('PASS',case)
        else:
            raise AssertionError(case)
