#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for HOST-READOUT-PRIV/linux.py: each builds a fake root (sysfs/procfs/dev shape, files owned
by the running user, who is the only trusted uid; <root>/etc names an untrusted user eve) and states
the verdict the check must reach. Prints 'PLANT <name> <expected> <rc> VERDICT <v>' per plant
(C-constraint compares). rc 0 when every plant ran."""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.path.join(HERE, "linux.py")
U, G = os.getuid(), os.getgid()
CPU = "sys/devices/system/cpu"
BASE = {  # a GB10-shaped root, everything trusted-only
    CPU + "/cpufreq/policy0/scaling_cur_freq": 0o400, CPU + "/cpufreq/policy0/cpuinfo_cur_freq": 0o400,
    CPU + "/cpufreq/policy0/cpuinfo_avg_freq": 0o400, CPU + "/cpufreq/policy0/perf_limited": 0o600,
    CPU + "/cpufreq/policy0/scaling_max_freq": 0o644,  # static capability: not a readout, never checked
    CPU + "/cpu0/acpi_cppc/feedback_ctrs": 0o400, CPU + "/cpu0/acpi_cppc/nominal_freq": 0o444,
    "sys/class/thermal/thermal_zone0/temp": 0o400, "sys/class/thermal/thermal_zone0/trip_point_0_temp": 0o444,
    "sys/class/hwmon/hwmon0/temp1_input": 0o400, "sys/class/hwmon/hwmon0/name": 0o444,
    "dev/nvidia0": 0o600, "dev/nvidiactl": 0o600,
    "proc/sys/kernel/perf_event_paranoid": 0o644, "proc/cpuinfo": 0o444,
}
TEXT = {"proc/sys/kernel/perf_event_paranoid": "4\n", "proc/cpuinfo": "processor\t: 0\nBogoMIPS\t: 2000.00\n"}


def plant(name, expect, change=None, drop=(), text=None, etc_group_extra=""):
    d = tempfile.mkdtemp(prefix="rta-hrp-")
    try:
        files = {k: v for k, v in BASE.items() if k not in drop}
        files.update(change or {})
        tx = dict(TEXT, **(text or {}))
        for rel, mode in files.items():
            p = os.path.join(d, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w").write(tx.get(rel, "1\n"))
            os.chmod(p, mode)
        os.makedirs(os.path.join(d, "sys/kernel/tracing"), mode=0o700)
        os.makedirs(os.path.join(d, "etc"))
        open(os.path.join(d, "etc/passwd"), "w").write(f"me:x:{U}:{G}::/:/bin/sh\neve:x:4242:4242::/:/bin/sh\n")
        open(os.path.join(d, "etc/group"), "w").write(f"me:x:{G}:{etc_group_extra}\neve:x:4242:\n")
        r = subprocess.run([sys.executable, "-I", CHECK, "--root", d, "--trusted", str(U)],
                           capture_output=True, text=True, timeout=60)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


plant("clean-gb10-shape", "PASS")
plant("absent-everything", "PASS", drop=tuple(BASE))
plant("open-scaling_cur_freq", "FAIL", {CPU + "/cpufreq/policy0/scaling_cur_freq": 0o444})
plant("open-cppc-feedback_ctrs", "FAIL", {CPU + "/cpu0/acpi_cppc/feedback_ctrs": 0o444})
plant("open-perf_limited", "FAIL", {CPU + "/cpufreq/policy0/perf_limited": 0o644})
plant("open-thermal-zone", "FAIL", {"sys/class/thermal/thermal_zone0/temp": 0o444})
plant("open-hwmon-fan", "FAIL", {"sys/class/hwmon/hwmon0/fan1_input": 0o444})
plant("open-powercap-energy", "FAIL", {"sys/class/powercap/intel-rapl:0/energy_uj": 0o444})
plant("open-nvidia-node", "FAIL", {"dev/nvidia0": 0o666})
plant("group-with-untrusted-member", "FAIL", {"sys/class/thermal/thermal_zone0/temp": 0o440}, etc_group_extra="eve")
plant("group-trusted-only", "PASS", {"sys/class/thermal/thermal_zone0/temp": 0o440})
plant("unknown-sensor-open", "FAIL", {"sys/class/hwmon/hwmon0/humidity1_input": 0o444})
plant("unknown-sensor-closed", "PASS", {"sys/class/hwmon/hwmon0/humidity1_input": 0o400})
plant("perf-paranoid-1", "FAIL", text={"proc/sys/kernel/perf_event_paranoid": "1\n"})
plant("cpuinfo-mhz-open", "FAIL", text={"proc/cpuinfo": "processor\t: 0\ncpu MHz\t\t: 2808.000\n"})
plant("static-caps-open-only", "PASS", {CPU + "/cpu0/acpi_cppc/nominal_freq": 0o444})
