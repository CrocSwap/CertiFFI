# SPDX-License-Identifier: Apache-2.0
"""Record a post-indexed byte transfer at its two pre-writeback addresses."""
from .program import program
from .encodings import require
from .function_entry import lean_header, _camel_name


def post_pair(rows, start, end):
    """Allow the common countdown, load, optional XOR and store."""
    body = list(rows[start:end])
    tags = [row.tag for row in body]
    if not {"ldrbPost", "strbPost"}.intersection(tags):
        return None
    require(tags in (["subsImm", "ldrbPost", "strbPost"],
                     ["subsImm", "ldrbPost", "eorShift", "strbPost"]),
            "unsupported byte loop body")
    count = body[0].fields
    inc, src, data = body[1].fields
    out, dst, value = body[-1].fields
    require(count == (0,count[1],count[1],1,0), "expected W countdown")
    require(inc == out == 1 and data == value, "expected byte stride and matching value")
    require(max(src,dst,data,count[1]) < 31 and len({src,dst,data,count[1]}) == 4,
            "byte loop aliases a live register")
    if len(tags) == 4:
        xor = body[2].fields
        require(xor[-1] == data and data in (xor[2], xor[4]), "XOR does not use the loaded byte")
    return src, dst


def _address(b, start, pc, reg, rows):
    xor = ",LogicalShift.Eor.operands" if any(r.tag == "eorShift" for r in rows[start:pc]) else ""
    names = ", ".join(f"b{b}_g_{i}" for i in range(pc,start,-1))
    return f"""    change (b{b}_g_{pc} base g sp none V d)[{reg}] = g[{reg}]
    simp [g,{names},Vector.setIfInBounds{xor}]
"""


def _progress(b, start, end, rows, src, dst):
    """Extract the counter, both post-increments and the NE test from one snapshot."""
    reg = rows[start].fields[1]
    latch = rows[end]
    require(latch.tag == "condBranch" and latch.fields[1] == 1, "expected NE latch")
    deps = ", ".join(f"b{b}_g_{i}" for i in range(end, start, -1))
    extra = ",LogicalShift.Eor.operands" if end-start == 4 else ""
    return f"""
theorem byteProgress{start} {{s t : State}} {{base : VA}} {{g : Vector VA 31}} {{sp : VA}}
    {{V : CertiFFI.Card.Walk.Bytes}} {{d : BitVec 8}} {{k : Nat}}
    (count : (g[{reg}].setWidth 32).toNat = k+1)
    (snap : atSnap s (block{b}_out base g sp none V d) t) :
    t.regs.gpr[{reg}] = BitVec.ofNat 64 k ∧
    t.regs.gpr[{src}] = g[{src}] + 1#64 ∧ t.regs.gpr[{dst}] = g[{dst}] + 1#64 ∧
    (Conditional.holds 1#4 t.regs.PSTATE = true ↔ k ≠ 0) := by
  obtain ⟨dec,bit⟩ := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,{reg},{reg},1,0⟩
    (snapRegs (pcAt base {start}) g sp 0#4) k (by decide) (by decide) count
  rw [snap.2.1]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [block{b}_out,{deps},Vector.setIfInBounds{extra}] using dec
  · simp [block{b}_out,{deps},Vector.setIfInBounds{extra},baseOf,IsaWitness.Release.Export.KitL1.rd64G]
    <;> rfl
  · simp [block{b}_out,{deps},Vector.setIfInBounds{extra},baseOf,IsaWitness.Release.Export.KitL1.rd64G]
    <;> rfl
  · have flags := snap.2.2.2.1
    simp only [block{b}_out,flagsMatch] at flags
    have z : t.regs.PSTATE.Z = BitVec.ofBool (k == 0) := flags.2.1.trans bit
    change (!(t.regs.PSTATE.Z == 1#1)) = true ↔ _
    rw [z]
    cases k <;> simp
"""


def _transfer(name, b, start, end, rows, src, dst):
    read, store = start+1, end-1
    args = "base g sp none V d"
    return f"""
theorem byteBody{start} {{plan : AccessPlan}} {{P : VA → Prop}} {{A B : State → Prop}}
    (base : VA) (code : {name}Blocks.CodeAt env base)
    (align : Nat → Nat)
    (placed : ∀ i < {name}.count, plan (pcAt base i) = some ({name}.operands i,align i))
    (positive : ∀ i < {name}.count, 0 < align i)
    (rd : align {read} = 1) (wr : align {store} = 1)
    (access : ∀ s, A s → ∃ d : BitVec 8,
      ReadOK s (el0ReadByte? (seeReset s)) s.regs.gpr[{src}] 1 d ∧
      SpanAt P s.regs.gpr[{src}] 1 1 ∧
      WriteNormalOK env s s.regs.gpr[{dst}] 1 ∧ SpanAt P s.regs.gpr[{dst}] 1 1 ∧
      ∀ t, atSnap s (block{b}_out base s.regs.gpr s.regs.SP_EL0 none
          (el0ReadByte? (seeReset s)) d) t → B t) :
    RecordedContract plan env P (pcAt base {start}) (pcAt base {end}) A B := by
  intro s atHead a
  obtain ⟨d,read,src,write,dst,post⟩ := access s a
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let V := el0ReadByte? (seeReset s)
  have input : baseOf (b{b}_g_{read} {args}) sp {src}#5 = g[{src}] := by
{_address(b,start,read,src,rows)}  have output : baseOf (b{b}_g_{store} {args}) sp {dst}#5 = g[{dst}] := by
{_address(b,start,store,dst,rows)}  have ok : Block{b}Ok env s {args} := by
    constructor
    · rw [input]
      exact read
    · rw [output]
      exact write.toWriteOK
  obtain ⟨t,run,atLatch,snap,log⟩ := {name}Records.seg{b} env Standalone.safe Standalone.det s
    {args} code ok atHead ⟨.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
    plan align placed positive P (by rw [input,rd]; exact src)
    (by rw [output,wr]; exact dst) (by rw [output]; exact write)
  exact ⟨_,t,run,atLatch,post t snap,log⟩
"""


def emit_byte_bodies(plan, rows):
    """Return (module source, required record indices)."""
    name = _camel_name(plan.spec.symbol)
    code, indices = [], []
    for loop in plan.spec.loops:
        block, = [b for b in plan.blocks if b.start == loop.head]
        body = rows[block.start:block.end]
        if not any(r.tag in ("ldrbPost", "strbPost") for r in body):
            continue
        pair = post_pair(rows, block.start, block.end-1)
        require(pair is not None, "missing byte loop latch")
        require(rows[block.end-1].flow == "branch" and rows[block.end-1].targets[0] == loop.head,
                "expected latch immediately after byte store")
        indices.append(block.idx)
        code.append(_progress(block.idx, block.start, block.end-1, rows, *pair))
        code.append(_transfer(name, block.idx, block.start, block.end-1, rows, *pair))
    require(indices, "no post-indexed byte loops")
    imports = [f"{program().card}.StoppedPlacement", "CertiFFI.Card.Entry.RecordedContract",
               "CertiFFI.Card.Walk.Compare",
               *(f"{program().gen}.{name}Record{i}" for i in indices)]
    ns = f"{program().card}.Standalone.{name}.ByteLoops"
    header = lean_header().replace(f"public import {program().card}.WindowFacts",
                            "\n".join("public import " + m for m in imports))
    return header + f"""
namespace {ns}
open {name}Blocks FunctionEntry CertiFFI.Card.Entry IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b IsaWitness.Forms.Impl.Forms
open FunctionEntry (env)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
{''.join(code)}
end {ns}
end
""", tuple(indices)
