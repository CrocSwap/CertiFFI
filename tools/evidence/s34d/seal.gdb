set pagination off
set confirm off
catch syscall 277
commands
silent
python
import gdb
inf = gdb.selected_inferior()
base = int(gdb.parse_and_eval("(long)&mi_options"))
img = base - 0x473ef8
import struct
def q(a): return struct.unpack("<q", bytes(inf.read_memory(a, 8)))[0]
def i4(a): return struct.unpack("<i", bytes(inf.read_memory(a, 4)))[0]
for idx, nm in ((0, "show_errors"), (2, "verbose"), (19, "max_errors"), (20, "max_warnings")):
    e = base + 32 * idx
    print("SEAL option %s value=%d init=%d" % (nm, q(e), i4(e + 8)))
for nm, off in (("mi_error_handler", 0x4983d0), ("mi_error_arg", 0x498418), ("mi_out_default?", 0x498400), ("mi_out_arg", 0x498408), ("deferred_free?", 0x498448), ("deferred_arg", 0x498450), ("mi_max_error_count", 0x473dd0), ("mi_max_warning_count", 0x473dd8), ("error_count", 0x498420), ("warning_count", 0x498338)):
    v = q(img + off)
    rel = v - img
    print("SEAL %s @img+%#x = %#x%s" % (nm, off, v & 0xffffffffffffffff, (" (img+%#x)" % rel) if 0 <= rel < 0x600000 else ""))
end
continue
end
run
quit
