# SPDX-License-Identifier: Apache-2.0
"""Compare a function's file bytes with the pages a loader maps for the image.

A loader maps whole pages, in program header order. A later segment replaces
every page it touches, including bytes outside its own address range.
"""
import struct

from ..encodings import require

PAGE_SIZES = (4096, 16384, 65536)  # AArch64 translation granules.


def _loads(data):
    ph, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    return [h for h in struct.iter_unpack("<IIQQQQQQ", data[ph:ph + 56*count]) if h[0] == 1]


def _up(x, page):
    return (x + page - 1) // page * page


def mapped(data, loads, page, pc, size):
    """Bytes and permissions of [pc, pc+size), or None when no page mapping exists."""
    if any(filesz and (va - off) % page for _, _, off, va, _, filesz, _, _ in loads):
        return None
    memory, flags = bytearray(size), [None] * size

    def paint(start, stop, perms, offset=None):
        for va in range(max(start, pc), min(stop, pc + size)):
            at = None if offset is None else offset + va - start
            memory[va-pc] = data[at] if at is not None and at < len(data) else 0
            flags[va-pc] = perms

    for _, perms, off, va, _, filesz, memsz, _ in loads:
        end = va + filesz
        if filesz:
            low = va // page * page
            paint(low, _up(end, page), perms, off - (va - low))
        else:  # Linux replaces the whole page that holds va, also when the segment is empty.
            paint(va // page * page, _up(va + memsz, page), perms)
        if memsz > filesz:
            if filesz and perms & 2:  # The rest of a writable last page is cleared.
                paint(end, _up(end, page), perms)
            paint(_up(end, page), _up(va + memsz, page), perms)
    return bytes(memory), flags


def check(data, name, pc, words):
    """Reject an image when a page mapping changes the checked code or its permissions.

    Every size in PAGE_SIZES that can map the image is checked in the same way,
    whatever alignment the segments declare. An image that none of them can map
    is refused, since no such program can run.
    """
    code = struct.pack(f"<{len(words)}I", *words)
    loads = _loads(data)
    owner, = [h[1] for h in loads if h[3] <= pc and pc + len(code) <= h[3] + h[5]]
    images = [(page, image) for page in PAGE_SIZES
              if (image := mapped(data, loads, page, pc, len(code)))]
    require(images, f"{name}: no page size can map this image, since a load segment has different "
            "file and address offsets within a page. Link it without -N or -n")
    for page, (memory, flags) in images:
        require(memory == code, f"{name}: another load segment replaces this code when mapped "
                f"with {page}-byte pages")
        require(set(flags) == {owner},
                f"{name}: another load segment changes the permissions of this code when "
                f"mapped with {page}-byte pages. Link with -z max-page-size=65536")
