/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Pages
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def owner (p : Nat) := (phys p).map BitVec.toNat

structure Backing (a : Input) (s : State) : Prop where
  reads : Readback s
  allocated : a.owner = owner
  separate : ∀ p, a.table p → 0x500000000 ≤ p

theorem inverse {v : VA} (h : mapped v) : phys (0x400000000 + v.toNat) = some v := by
  have := mapped_low h
  unfold phys
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem mapped_of_page {v : VA} {w x : Bool} (h : pageClass (page v) = some (w,x)) :
    mapped v := by rw [mapped, h]; rfl

theorem Readback.mem {s : State} (read : Readback s) {v : VA} (h : mapped v) :
    userMem s v = some (virtualByte v) := (read v h).1

theorem Backing.byte {a : Input} {s : State} (h : Backing a s) {v : VA} (hv : mapped v) :
    byteAt a s v (virtualByte v) := by
  obtain ⟨mem,m,hm,pa,rd,_,_,data,_⟩ := h.reads v hv
  refine ⟨mem,m,hm,rd,data,fun t => ?_,?_⟩
  · have := h.separate _ t
    have := mapped_low hv
    omega
  · rw [h.allocated, owner, pa, inverse hv]
    rfl

theorem Readback.perms {s : State} (read : Readback s) {v : VA} {w x : Bool}
    (h : pageClass (page v) = some (w,x)) :
    ∃ m, userMap s v = some m ∧ m.perms.write = w ∧ m.perms.exec = x ∧
      (x = true → IsaWitness.Std.Translate.el0FetchPA? s v = some m.pa) := by
  obtain ⟨_,m,hm,_,_,hw,hx,_,hf⟩ := read v (mapped_of_page h)
  simp only [wr, ex, h, Option.getD_some] at hw hx hf
  exact ⟨m, hm, hw, hx, hf⟩

theorem Readback.word {s : State} (read : Readback s) (p w : VA)
    (h : ∀ i < 8, let v := p + BitVec.ofNat 64 i
                  mapped v ∧ virtualByte v = octet w i) : WordAt s p w := by
  have hw := CertiFFI.Card.Rules.Release.Export.SvebAbiView.read64_of_bytes w
    (CertiFFI.Card.OS.Standard.abiView (userSide s)) 0 p (by
      intro i hi
      rw [Nat.zero_add]
      exact (read.mem (h i hi).1).trans (congrArg some (h i hi).2))
  have idw : w.extractLsb' 0 64 = w := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [idw] at hw
  exact hw

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
