/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.User
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LibcEffect
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Value

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Forms.Impl.Forms.Sve
open Exception.SvcDecode
open IsaWitness.Std.Translate IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}

theorem countCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.cntb.desc.mask = DeltaKey.cntb.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧ FetchedMemory c s t ∧
    t.regs._P = s.regs._P ∧ t.regs._Z = s.regs._Z ∧
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V ∧
    ∀ a : Cntb.Fields, Cntb.encode a = w →
      t.regs.gpr = (IsaWitness.Std.Forms.AddSubShift.writeX64 a.rd
        (Cntb.countValue a.imm4 a.pattern s.regs) s.regs).gpr := by
  obtain ⟨seen, pc, mem, x, u, ready, phase, enc, mt, dec, ps, gp, zb, pb, len,
    g, p, z, n, zero, carry, neg⟩ :=
    registerUser H matched aligned view (k := .cntb) trivial hit ok user
  obtain ⟨a, eq⟩ := Cntb.encode_onto w hit
  have result (b : Cntb.Fields) (h : Cntb.encode b = w) := by
    have run := dec
    rw [← h] at run
    exact (cntbEncoded (real := real) b ready phase enc mt run).1
  have frame : u.regs._P = x.regs._P ∧ u.regs._Z = x.regs._Z ∧ u.regs.PSTATE = x.regs.PSTATE := by
    rw [result a eq]
    unfold IsaWitness.Std.Forms.AddSubShift.writeX64
    split <;> exact ⟨rfl, rfl, rfl⟩
  have state := frame.2.2.trans ps
  refine ⟨seen, pc, mem, p.trans (frame.1.trans pb), z.trans (frame.2.1.trans zb),
    n.trans (congrArg (fun q => q.N) state), zero.trans (congrArg (fun q => q.Z) state),
    carry.trans (congrArg (fun q => q.C) state), neg.trans (congrArg (fun q => q.V) state), ?_⟩
  intro b h
  rw [g, result b h]
  unfold IsaWitness.Std.Forms.AddSubShift.writeX64 Cntb.countValue
  have lenEq : IsaWitness.Forms.Impl.SimdLength.lengthAt x.regs =
      IsaWitness.Forms.Impl.SimdLength.lengthAt s.regs := len
  rw [lenEq]
  split
  · exact gp
  · exact congrArg (fun r => r.setIfInBounds b.rd.toNat
      (Cntb.countValue b.imm4 b.pattern s.regs)) gp

theorem cntbSiteCycle (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some 0x0420e3e6#32)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    t.regs._PC = s.regs._PC + 4#64 ∧ FetchedMemory c s t ∧
    t.regs._P = s.regs._P ∧ t.regs._Z = s.regs._Z ∧
    t.regs.gpr = s.regs.gpr.setIfInBounds 6 (Cntb.countValue 0 31 s.regs) ∧
    t.regs.gpr[6] = Cntb.countValue 0 31 s.regs := by
  obtain ⟨_, pc, mem, p, z, _, _, _, _, all⟩ := countCycle H matched aligned view rfl ok user
  have gp : t.regs.gpr = s.regs.gpr.setIfInBounds 6 (Cntb.countValue 0 31 s.regs) :=
    all ⟨0, 31, 6⟩ rfl
  refine ⟨pc, mem, p, z, gp, ?_⟩
  rw [gp, Vector.getElem_setIfInBounds]
  simp

end CertiFFI.Card.Rules.Std.SveV1
