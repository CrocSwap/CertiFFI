# SPDX-License-Identifier: Apache-2.0
"""Emit endpoint checks from the same points and patches as the prefix proof."""
import re


def endpoint_proof(data, final_id):
    heads = list(re.finditer(r"def p(\d+) : Point := .*?#v\[([^\]]*)\]", data))
    if len(heads) != 1 or heads[0][1] != str(final_id):
        raise ValueError("expected only the designated endpoint point")
    head = heads[0]
    i = head[1]
    fp = int(head[2].split(",")[29].split("#")[0])
    mem = {}
    last = "virtualByte"
    out = []
    for line in data.splitlines():
        if ":= patch " not in line:
            continue
        _, name, _, _, prev, addr, size, word = line.split()
        if prev != last:
            raise ValueError("nonsequential patch " + name)
        base = int(addr.split("#")[0])
        for j, b in enumerate(int(word.split("#")[0]).to_bytes(int(size), "little")):
            mem[base + j] = b
        proof = "ImageIntact.initial" if prev == "virtualByte" else "low_" + prev
        out.append(f"private theorem low_{name} : ImageIntact {name} := {proof}.patchAbove (by decide +kernel)")
        last = name

    if f"def m{i} := {last}" not in data.splitlines():
        raise ValueError("endpoint memory must be the last patch")

    def read_word(a):
        return int.from_bytes(bytes(mem[a + j] for j in range(8)), "little")

    y = read_word(fp)
    z = read_word(y)
    out.append("""
theorem finalEndpoint : Endpoint POINT MEMORY := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_,by decide +kernel,?_,low_LAST.code,?_,?_⟩
  · have n : ∀ j : Fin 35, POINT.gpr[30] ≠ goalPC + BitVec.ofNat 64 (4*j.val) := by decide +kernel
    rintro ⟨i,hi,e⟩
    exact n ⟨i,hi⟩ e
  · have h : ∀ j : Fin 32, (pageClass (page (POINT.gpr[0] + 8 + BitVec.ofNat 64 j.val))).isSome ∧
        (pageClass (page (POINT.gpr[1] + 8 + BitVec.ofNat 64 j.val))).isSome := by decide +kernel
    rintro _ (rfl|rfl) i hi
    · exact (h ⟨i,hi⟩).1
    · exact (h ⟨i,hi⟩).2
  · have h : ∀ i : Fin 8, MEMORY (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) = 0 := by decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · refine ⟨FRAME1,FRAME2,?_,?_,?_⟩
    all_goals apply wordOfBytes; decide +kernel
""".replace("POINT", "p"+i).replace("MEMORY", "m"+i).replace("LAST", last)
        .replace("FRAME1", str(y)).replace("FRAME2", str(z)))
    return "\n".join(out)


def generate(stage, final_id):
    route = stage / "CertiFFI/Programs/Signer/Function/Runtime/SealWitness/Route"
    source = (route / "EndpointData.lean").read_text()
    proof = endpoint_proof(source, final_id)
    (route / "EndpointProof.lean").write_text("""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.EndpointData
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.EndpointChecks

/- Generated from the terminal point and the writes of this route. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

""" + proof + """
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places
end
""")
