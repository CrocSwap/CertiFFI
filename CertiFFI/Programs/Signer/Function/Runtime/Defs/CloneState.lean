/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CloneImage
public import CertiFFI.Card.Tests.State.W11.Ram

public import CertiFFI.Card.Tests.State.W11.TableBase
public import CertiFFI.Card.Rules.Release.Export.S3RebuildStart
public import CertiFFI.Card.Rules.Release.Export.KitL1Arm
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Clone
open CertiFFI.Card.Tests.State
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
set_option autoImplicit false

def pageByte (i : Nat) : BitVec 8 :=
  (codeW (i / 4)).extractLsb' (i % 4 * 8) 8

def ent (l : Nat) : Nat := W11.tbM l + 8 * (pc0 / 2^(39-9*l) % 512)

def byteP (x : Nat) : BitVec 8 :=
  if x / 4096 = 32 then
    if pc0 % 4096 ≤ x % 4096 ∧ x % 4096 < pc0 % 4096 + 8 then
      pageByte (x % 4096 - pc0 % 4096) else 0
  else if x < 0x4000 ∧ x / 8 * 8 = ent (x / 4096) then
    (W11.word (x / 4096)).extractLsb' (x % 8 * 8) 8 else 0

def stP : State :=
  { W11.st with
    regs := { W11.st.regs with
      _PC := BitVec.ofNat 64 pc0
      gpr := W11.st.regs.gpr.set 8 0#64 }
    mem := W11.ram.foldl (fun m x => m.insert x (byteP x)) ∅ }

def chk (i : Nat) : Option Cfg → Bool
  | some cc => (match okResult (translate cc byteP ⟨false, true, false, true⟩ (BitVec.ofNat 64 (pc0 + i)))
      with | some (pa, u) => pa == 0x20000 + pc0 % 4096 + i && u.isNone | none => false) &&
    (okResult (translate cc byteP ⟨true, false, false, true⟩ (BitVec.ofNat 64 (pc0 + i)))).isSome &&
    decide (cc.oaBits < 56)
  | none => false

def mov : Forms.MoveWide.Fields := ⟨1, 0, 220, 8⟩

end CertiFFI.Programs.Signer.Runtime.Clone
end
