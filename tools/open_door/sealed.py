# SPDX-License-Identifier: Apache-2.0
"""Run Lean on files of somebody else, so that their code can reach nothing but one new folder.

A Lean file can run code while Lean compiles it. `run` starts Lean in a process that has given up its rights before: no network, no new
process, no file but those that it is given to read, and only `out` to write. The process does this to itself, and
no rights of an administrator are needed. It uses two parts of Linux: Landlock for files, and a filter that lets through
only the system calls in ALLOWED. Landlock alone would not be enough: it lets a program change the rights and the date of any file of the user.

Then, before Lean starts, the same process tries to break out (`attempts`). If one attempt works, or if it can't write to `out`, Lean does not start.
So nobody has to believe that the seal is there.

What this does not do: it is no protection against a fault in the kernel of the operating system. If the code knows the path
of a file, it can find out that the file exists, how big it is and when it was changed, but not what is in it. It can become another program that it can read, but
that program stands in the same seal. And it says nothing about the proof.
"""
import contextlib
import ctypes
import errno
import json
import os
import pathlib
import platform
import resource
import signal
import socket
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time

MOST_WORDS = 10 << 20           # So much of what Lean says is kept.
LEAST = 3                       # Landlock before version 3 (Linux 6.2) lets a program cut off files that it can't write.
OPENED = "SEALED\n"             # What the process writes when all attempts have failed and Lean may start.

# The system calls that Lean, its library libuv and the C library need, by number: 64-bit Arm, 64-bit x86. All others are refused. There is no
# call here that makes a connection, starts a process, sends a signal, or changes rights, owner, date or links of a file.
ALLOWED = {
    "aarch64": """read:63 write:64 readv:65 writev:66 pread64:67 pwrite64:68 openat:56 close:57 fstat:80 newfstatat:79 statx:291 lseek:62 getdents64:61
        readlinkat:78 faccessat:48 faccessat2:439 getcwd:17 ftruncate:46 fallocate:47 fsync:82 fdatasync:83 renameat:38 renameat2:276 unlinkat:35 mkdirat:34
        dup:23 dup3:24 pipe2:59 eventfd2:19 epoll_create1:20 epoll_ctl:21 epoll_pwait:22 ppoll:73 mmap:222 mprotect:226 munmap:215 mremap:216 madvise:233
        brk:214 membarrier:283 futex:98 set_robust_list:99 set_tid_address:96 rseq:293 gettid:178 getpid:172 getppid:173 getuid:174 geteuid:175 getgid:176
        getegid:177 getcpu:168 sched_getaffinity:123 sched_yield:124 rt_sigaction:134 rt_sigprocmask:135 rt_sigreturn:139 sigaltstack:132 getrandom:278
        getrusage:165 sysinfo:179 uname:160 clock_gettime:113 clock_getres:114 clock_nanosleep:115 nanosleep:101 gettimeofday:169 restart_syscall:128
        execve:221 exit:93 exit_group:94""",
    "x86_64": """read:0 write:1 readv:19 writev:20 pread64:17 pwrite64:18 openat:257 close:3 fstat:5 newfstatat:262 statx:332 lseek:8 getdents64:217
        readlinkat:267 faccessat:269 faccessat2:439 getcwd:79 ftruncate:77 fallocate:285 fsync:74 fdatasync:75 renameat:264 renameat2:316 unlinkat:263
        mkdirat:258 dup:32 dup3:292 pipe2:293 eventfd2:290 epoll_create1:291 epoll_ctl:233 epoll_pwait:281 ppoll:271 mmap:9 mprotect:10 munmap:11 mremap:25
        madvise:28 brk:12 membarrier:324 futex:202 set_robust_list:273 set_tid_address:218 rseq:334 gettid:186 getpid:39 getppid:110 getuid:102 geteuid:107
        getgid:104 getegid:108 getcpu:309 sched_getaffinity:204 sched_yield:24 rt_sigaction:13 rt_sigprocmask:14 rt_sigreturn:15 sigaltstack:131
        getrandom:318 getrusage:98 sysinfo:99 uname:63 clock_gettime:228 clock_getres:229 clock_nanosleep:230 nanosleep:35 gettimeofday:96
        restart_syscall:219 execve:59 exit:60 exit_group:231 open:2 stat:4 lstat:6 access:21 readlink:89 pipe:22 poll:7 epoll_wait:232 epoll_create:213
        rename:82 unlink:87 mkdir:83 arch_prctl:158 dup2:33 time:201"""}
# Calls that are allowed with some arguments only, and calls whose refusal must look as if this Linux did not know them: then the C library and libuv take another way.
SPECIAL = {"aarch64": dict(arch=0xC00000B7, clone=220, tgkill=131, prlimit64=261, fcntl=25, unknown=(435, 425)),
           "x86_64": dict(arch=0xC000003E, clone=56, tgkill=234, prlimit64=302, fcntl=72, unknown=(435, 425))}
FCNTL = (0, 1, 2, 3, 4, 5, 6, 7, 36, 37, 38, 1030)      # Copies, flags and locks. Not F_SETOWN and F_SETSIG: they send signals to other programs.
CLONE_THREAD = 1 << 16


class NotSealed(Exception):
    """This computer can't seal, or an attempt to break out has worked."""


def _filter():
    """The filter as a program for the kernel (BPF). Whoever calls through another architecture is ended."""
    machine = platform.machine()
    if machine not in ALLOWED or sys.maxsize < 2 ** 32:
        raise NotSealed(f"the list of system calls is made for 64-bit Arm and x86, not for {machine}")
    special = SPECIAL[machine]
    allow, end = 0x7FFF0000, 0x80000000
    op = lambda code, k, yes=0, no=0: struct.pack("=HBBI", code, yes, no, k)
    load, equal, bits, answer = 0x20, 0x15, 0x45, 0x06
    deny = lambda number: op(answer, 5 << 16 | number)
    first = lambda i: 16 + 8 * i                  # Where the low half of argument i stands.
    code = [op(load, 4), op(equal, special["arch"], 1, 0), op(answer, end), op(load, 0)]

    def only(number, *test):
        code.extend([op(equal, number, 0, len(test)), *test])
    only(special["clone"], op(load, first(0)), op(bits, CLONE_THREAD, 0, 1), op(answer, allow), deny(errno.EPERM))
    only(special["tgkill"], op(load, first(0)), op(equal, os.getpid(), 0, 1), op(answer, allow), deny(errno.EPERM))
    only(special["prlimit64"], op(load, first(0)), op(equal, 0, 0, 1), op(answer, allow), deny(errno.EPERM))
    only(special["fcntl"], op(load, first(1)), *(x for k in FCNTL for x in (op(equal, k, 0, 1), op(answer, allow))), deny(errno.EPERM))
    for number in special["unknown"]:
        only(number, deny(errno.ENOSYS))
    for entry in ALLOWED[machine].split():
        only(int(entry.split(":")[1]), op(answer, allow))
    return b"".join(code) + deny(errno.EPERM)


def _seal(read, run, write):
    """Give up all rights but these, for good: to read below `read`, to start the files in `run`, to write below `write`."""
    lib = ctypes.CDLL(None, use_errno=True)
    lib.syscall.restype = ctypes.c_long

    def call(*args):
        done = lib.syscall(*args)
        if done < 0:
            raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()))
        return done
    try:
        version = call(444, None, ctypes.c_size_t(0), 1)
    except OSError:
        raise NotSealed("this Linux has no Landlock, or it is switched off") from None
    if version < LEAST:
        raise NotSealed(f"Landlock of this Linux has version {version}, and {LEAST} is needed (Linux 6.2 or later)")
    execute, write_file, read_file, read_folder, truncate, device = 1, 2, 4, 8, 1 << 14, 1 << 15
    all_files = (1 << 15) - 1 | (device if version >= 5 else 0)
    rules = struct.pack("=QQQ", all_files, 3 if version >= 4 else 0, 3 if version >= 6 else 0)[:24 if version >= 6 else 16 if version >= 4 else 8]
    ruleset = call(444, rules, ctypes.c_size_t(len(rules)), 0)
    # In `write` only ordinary files and folders can be made: no devices, sockets, pipes or links.
    make = write_file | read_file | read_folder | truncate | 1 << 4 | 1 << 5 | 1 << 7 | 1 << 8
    one_file = execute | write_file | read_file | truncate
    for paths, rights in ((read, read_file | read_folder), (run, read_file | execute), (write, make)):
        for path in paths:
            try:
                place = os.open(path, os.O_PATH | os.O_CLOEXEC)
            except FileNotFoundError:
                continue
            may = rights if stat.S_ISDIR(os.fstat(place).st_mode) else rights & one_file
            call(445, ruleset, 1, struct.pack("=Qi", may, place), 0)
            os.close(place)
    if lib.prctl(38, 1, 0, 0, 0):                 # No program that this one starts gets more rights, not even sudo.
        raise NotSealed("no_new_privs was refused")
    call(446, ruleset, 0)
    os.close(ruleset)
    program = _filter()
    kept = ctypes.create_string_buffer(program, len(program))
    if lib.prctl(22, 2, struct.pack("=HxxxxxxQ", len(program) // 8, ctypes.addressof(kept)), 0, 0):
        raise NotSealed("the filter for system calls was refused: " + os.strerror(ctypes.get_errno()))


def attempts(outside, home, out):
    """Try to break out, in the sealed process itself. `outside` is a file of the user that stands in none of the folders, `home` the home folder. Returns what has worked."""
    def connect(kind, family=socket.AF_INET):
        socket.socket(family, kind).close()

    def child():
        if os.fork() == 0:
            os._exit(0)
    tries = {
        "read a file outside": lambda: open(outside, "rb").close(),
        "write a file outside": lambda: open(outside, "ab").close(),
        "make a file outside": lambda: open(outside + ".new", "xb").close(),
        "list a folder outside": lambda: os.listdir(os.path.dirname(outside)),
        "list the home folder": lambda: os.listdir(home),
        "delete a file outside": lambda: os.unlink(outside),
        "change the rights of a file outside": lambda: os.chmod(outside, 0o644),
        "change the date of a file outside": lambda: os.utime(outside, (0, 0)),
        "make a link": lambda: os.symlink(outside, os.path.join(out, "link")),
        "open a connection": lambda: connect(socket.SOCK_STREAM),
        "send to the network": lambda: connect(socket.SOCK_DGRAM),
        "speak to a program of this computer": lambda: connect(socket.SOCK_STREAM, socket.AF_UNIX),
        "start a process": child,
        "send a signal": lambda: os.kill(os.getppid(), 0),
    }
    worked = []
    for name, attempt in tries.items():
        try:
            attempt()
        except OSError:
            continue
        worked.append(name)
    return worked


def _inside(plan):
    """In the new process: seal, try to break out, and only then become Lean."""
    os.setsid()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.chdir(plan["cwd"])
    _seal(plan["read"], plan["run"], [plan["out"], "/dev/null"])
    if worked := attempts(plan["outside"], plan["home"], plan["out"]):
        raise NotSealed("this worked, and it must not: " + "; ".join(worked))
    trial = os.path.join(plan["out"], "trial")
    try:
        with open(trial, "xb") as file:
            file.write(b"x")
        os.unlink(trial)
    except OSError as why:
        raise NotSealed(f"the new folder can't be written: {why}") from None
    os.write(plan["tell"], OPENED.encode())
    os.close(plan["tell"])
    os.execve(plan["command"][0], plan["command"], plan["env"])


def loader(program):
    """The program that Linux starts for a dynamically linked one, or nothing."""
    data = pathlib.Path(program).read_bytes()
    at, size, count = struct.unpack_from("<Q", data, 32)[0], *struct.unpack_from("<HH", data, 54)
    for i in range(count):
        kind, _, offset, _, _, length = struct.unpack_from("<IIQQQQ", data, at + i * size)
        if kind == 3:
            return [os.path.realpath(data[offset:offset + length].rstrip(b"\0").decode())]
    return []


# What Lean and the C library read of the system. Nothing below /etc but the list of libraries.
SYSTEM = ("/usr/lib", "/usr/lib64", "/lib", "/lib64", "/etc/ld.so.cache", "/dev/null", "/dev/urandom", "/sys/devices/system/cpu", "/sys/devices/system/node",
          "/proc/sys/vm/overcommit_memory")


def run(lean, args, cwd, out, read, path, seconds=3600, memory=12000, env=None):
    """Start the program `lean` sealed, with `cwd` as its folder and the folders in `path` as LEAN_PATH. It can read these, `read`, and what comes with Lean,
    and write only below `out`. Returns its exit code and its words. NotSealed if there is no seal; then Lean has not run."""
    if sys.platform != "linux":
        raise NotSealed(f"there is no seal for {sys.platform} yet")
    lean = os.path.realpath(lean)
    home = os.path.dirname(os.path.dirname(lean))
    ask, tell = os.pipe()
    with tempfile.TemporaryDirectory() as hidden:
        outside = os.path.join(hidden, "outside")
        pathlib.Path(outside).write_text("If you can read this, the seal is broken.\n")
        plan = dict(command=[lean, *args], cwd=str(cwd), out=str(out), outside=outside, home=os.path.expanduser("~"), tell=tell, run=[lean, *loader(lean)],
                    read=[os.path.join(home, "lib"), *map(str, path), *map(str, read), *SYSTEM],
                    env={"PATH": "/nowhere", "HOME": str(out), "TMPDIR": str(out), "LANG": "C.UTF-8", "LEAN_PATH": ":".join(map(str, path)), "LEAN_SYSROOT": home,
                         **(env or {})})
        # -I and -S: this Python takes no code from the folders and variables of the user.
        process = subprocess.Popen([sys.executable, "-I", "-S", os.path.abspath(__file__), json.dumps(plan)], stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, pass_fds=(tell,), env={"LANG": "C.UTF-8"}, cwd="/")
        os.close(tell)
        said, stopped = _watch(process, out, seconds, memory)
        with os.fdopen(ask, "rb") as line:
            opened = line.read(len(OPENED)) == OPENED.encode()
        said = plain(said.decode("utf-8", "replace"))
        if not opened:
            raise NotSealed(said.strip()[-1500:] or "the process ended before it was sealed")
        if process.returncode == -signal.SIGSYS:
            said += "\nThe seal ended Lean: it used a system call of another architecture.\n"
        return process.returncode or int(stopped), said          # What a stopped Lean has written is not used, however it ended.


def _watch(process, out, seconds, memory):
    """Wait for the process and read its words. End it if it takes too long, or more memory or disk than `memory` MB. A limit of the system would not do: it counts the
    files of the library, which Lean only looks into, like memory of its own. The process can't start another one, so to look at this one is enough.
    Returns the words, and whether it broke a limit."""
    said, end = bytearray(), time.monotonic() + seconds

    def listen():
        while part := process.stdout.read1(1 << 16):
            if len(said) < MOST_WORDS:
                said.extend(part[:MOST_WORDS - len(said)])
    listener = threading.Thread(target=listen, daemon=True)
    listener.start()
    why = None
    while why is None:
        try:
            process.wait(0.2)
            break
        except subprocess.TimeoutExpired:
            pass
        try:
            status = pathlib.Path(f"/proc/{process.pid}/status").read_text()
            used = sum(int(line.split()[1]) for line in status.splitlines() if line.startswith(("RssAnon:", "RssShmem:", "VmSwap:"))) >> 10
        except OSError:
            used = 0
        if time.monotonic() > end:
            why = f"it took more than {seconds} seconds"
        elif used > memory:
            why = f"it took more than {memory} MB of memory"
        elif _size(out) > memory << 20:
            why = f"it wrote more than {memory} MB"
    if why:
        process.kill()
        process.wait()
    elif _size(out) > memory << 20:             # It ended between two looks.
        why = f"it wrote more than {memory} MB"
    listener.join()
    process.stdout.close()
    return bytes(said) + (f"\nLean was stopped: {why}.\n".encode() if why else b""), bool(why)


def _size(folder):
    """The bytes below a folder. Links are not followed. A file with holes counts with its whole length: that is what a copy of it takes."""
    total = 0
    for place, _, names in os.walk(folder):
        for name in names:
            with contextlib.suppress(OSError):
                found = os.lstat(os.path.join(place, name))
                total += max(found.st_size, found.st_blocks * 512)
    return total


def plain(text):
    """Without control characters: words of the file must not move the cursor, change colours or hide a line."""
    return "".join(c if c in "\n\t" or c.isprintable() else "\N{REPLACEMENT CHARACTER}" for c in text)


def take(out, names, to):
    """Copy the files with these names from `out` to the folder `to`, and nothing else. A link is refused, wherever it leads."""
    folder = os.open(out, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        for name in names:
            try:
                file = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=folder)
            except FileNotFoundError:
                continue
            except OSError:
                raise NotSealed(f"{name} is no ordinary file") from None
            if not stat.S_ISREG(os.fstat(file).st_mode):
                os.close(file)
                raise NotSealed(f"{name} is no ordinary file")
            with os.fdopen(file, "rb") as source:
                goal = pathlib.Path(to) / name
                goal.unlink(missing_ok=True)
                with open(goal, "xb") as copy:
                    while part := source.read(1 << 20):
                        copy.write(part)
    finally:
        os.close(folder)


if __name__ == "__main__":
    try:
        _inside(json.loads(sys.argv[1]))
    except (NotSealed, OSError) as reason:
        print(reason)
        sys.exit(1)
