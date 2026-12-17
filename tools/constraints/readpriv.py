# SPDX-License-Identifier: Apache-2.0
"""Shared permission model for the *-READ-PRIV deployment constraints (D2300 NOTE-v2 §2.4).
A node is EXPOSED when some principal outside the trusted uid set T can read it, judged from its
metadata, never from whether a read by the checking user happens to succeed:
  owner not in T with the owner read bit; the group read bit with a group member not in T (from
  <etc>/group members and <etc>/passwd primary gids); the other read bit; a POSIX ACL (xattr
  system.posix_acl_access) USER/GROUP entry granting read through the mask to a principal not in T.
For a directory the read or search bit counts. Conservative: ancestor search bits are not used
to clear a node (a node may be reported exposed although unreachable, never the reverse)."""
import os, stat, struct


def principals(etc):
    """(uid -> name, gid -> set of member uids) from <etc>/passwd and <etc>/group."""
    users, byname, groups = {}, {}, {}
    for l in open(os.path.join(etc, "passwd"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[2].isdigit() and f[3].isdigit():
            users[int(f[2])] = f[0]
            byname[f[0]] = int(f[2])
            groups.setdefault(int(f[3]), set()).add(int(f[2]))
    for l in open(os.path.join(etc, "group"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[2].isdigit():
            s = groups.setdefault(int(f[2]), set())
            for m in filter(None, f[3].split(",")):
                # an unknown member name is a principal we cannot place: treat it as untrusted
                s.add(byname.get(m, -1))
    return users, groups


def acl(path):
    """POSIX access ACL entries [(tag, perm, id)], or [] when the node has none."""
    try:
        b = os.getxattr(path, "system.posix_acl_access")
    except OSError:
        return []
    if len(b) < 4 or struct.unpack_from("<I", b)[0] != 2:
        return [(-1, 7, -1)]  # unparseable: fail closed (an unknown grant)
    return [struct.unpack_from("<HHI", b, o) for o in range(4, len(b) - 7, 8)]


def exposed(path, T, groups):
    """A reason string when a principal outside T can read path, else None."""
    st = os.stat(path)
    rbit = lambda m: m & (stat.S_IRUSR | stat.S_IXUSR) if stat.S_ISDIR(st.st_mode) else m & stat.S_IRUSR
    m = st.st_mode
    if st.st_uid not in T and rbit(m):
        return f"owner uid {st.st_uid} not trusted, mode {stat.filemode(m)}"
    if rbit(m << 3) and any(u not in T for u in groups.get(st.st_gid, set())):
        return f"group gid {st.st_gid} has an untrusted member, mode {stat.filemode(m)}"
    if rbit(m << 6):
        return f"other can read, mode {stat.filemode(m)}"
    ents = acl(path)
    mask = next((p for t, p, _ in ents if t == 0x10), 7)
    for t, p, i in ents:
        if t == -1:
            return "unparseable ACL"
        if t == 2 and p & mask & 4 and i not in T:
            return f"ACL grants read to uid {i}"
        if t == 8 and p & mask & 4 and any(u not in T for u in groups.get(i, {-1})):
            return f"ACL grants read to gid {i} with an untrusted member"
    return None
