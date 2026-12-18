# SPDX-License-Identifier: Apache-2.0
"""Print or write proposed digests for an existing inventory. Never write the approval lock."""
from pathlib import Path
from hashlib import sha256
import argparse


def draft(root, write):
    indexes = ['sha256']
    for manifest in sorted(root.glob('CertiFFI/Programs/*/Evidence/records.tsv')):
        owner = manifest.parents[1]
        out = ['kind\tpath\tsha256']
        for row in manifest.read_text().splitlines()[1:]:
            kind, rel, old = row.split('\t')
            digest = old
            if kind in ('check', 'data'):
                folder = owner / ('Evidence' if kind == 'data' else 'Checks')
                f = folder / rel
                if not f.resolve().is_relative_to(folder.resolve()) or f.is_symlink():
                    raise ValueError(rel)
                digest = sha256(f.read_bytes()).hexdigest()
                if digest != old:
                    print(f, old, digest)
            out.append(f'{kind}\t{rel}\t{digest}')
        data = ('\n'.join(out)+'\n').encode()
        indexes.append(sha256(owner.name.encode()+b'\0'+data).hexdigest())
        if write:
            manifest.write_bytes(data)
    text = '\n'.join(indexes)+'\n'
    print(text, end='')
    if write:
        (root/'tools/owner-index.tsv').write_text(text)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('root', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    draft(args.root, args.write)
