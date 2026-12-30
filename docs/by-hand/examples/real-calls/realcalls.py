# How many real calls of a function meet the conditions of your statement?
#   gdb -q -batch -x realcalls.py --args PROGRAM ARGUMENTS          and once more with WRONG=1 in front
# Change the three parts marked HERE. x("x0") is a register, num(address, bytes) a number in memory.
import gdb, os
from collections import Counter

NAME = "take16"                                                     # HERE 1: the function
WRONG = os.environ.get("WRONG") == "1"
count, open_calls, limit = Counter(), {}, 200000

def x(r): return int(gdb.parse_and_eval("(unsigned long)$" + r)) & (2**64 - 1)
def num(at, n): return int.from_bytes(bytes(gdb.selected_inferior().read_memory(at, n)), "little")
def apart(a, n, b, m): return a + n <= b or b + m <= a

def conditions():                                                   # HERE 2: each condition, by name
    r, value, counter = x("x0"), x("x1"), x("x2")
    at, left = num(r, 8), num(r + 8, 4)
    return {
        "r at a multiple of 8": r % 8 == 0,
        "value and count at multiples of 4": value % 4 == 0 and counter % 4 == 0,
        "value outside *r": apart(value, 4, r, 16),
        "count outside *r": apart(counter, 4, r, 16),
        "value and count are two objects": apart(value, 4, counter, 4),
        "the text outside all three": all(apart(at, left, a, n) for a, n in ((r, 16), (value, 4), (counter, 4))),
        "r->at even": left < 2 or at % 2 == 0,
    }, (r, value, counter, at, left, num(r + 12, 4), num(at, 2) if left >= 2 else 0, num(value, 4), num(counter, 4))

def as_stated(call):                                                # HERE 3: the end, as your model says it
    r, value, counter, at, left, taken, v, old, before = call
    now = (x("x0") & 0xffffffff, num(r, 8), num(r + 8, 4), num(r + 12, 4), num(value, 4), num(counter, 4))
    if left < 2: return now == (0, at, left, taken, old, before)    # nothing has changed
    return now == (1, at + 2, left - 2, taken, v, before + (2 if WRONG else 1))

class Begin(gdb.Breakpoint):
    def stop(self):
        found, call = conditions()
        good = all(found.values())
        count["calls"] += 1
        count["meet all"] += good
        for name, holds in found.items(): count["NOT " + name] += not holds
        open_calls.setdefault(gdb.selected_thread().num, []).append((good, call))
        return count["calls"] >= limit

class End(gdb.Breakpoint):
    def stop(self):
        good, call = open_calls[gdb.selected_thread().num].pop()
        if good: count["these end as stated" if as_stated(call) else "THESE END OTHERWISE"] += 1
        return False

gdb.execute("set pagination off")
gdb.execute("start", to_string=True)
Begin("*%d" % int(gdb.parse_and_eval("(unsigned long)&" + NAME)))
for line in gdb.execute("disassemble " + NAME, to_string=True).splitlines():
    if line.split()[-1:] in (["ret"], ["retaa"]): End("*" + line.split()[0])
gdb.execute("continue", to_string=True)
for name, n in count.items(): print("%7d  %s" % (n, name))
if gdb.selected_inferior().pid: print("STOPPED EARLY (a signal, an address that can't be read, or the limit): these are not all calls")
