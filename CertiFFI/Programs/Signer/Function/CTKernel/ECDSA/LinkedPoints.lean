/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Gen.CtEcmultGen
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Addresses
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedData
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedRows
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadTable

/-! The attempt and verification calls share the same loaded generator rows. -/
@[expose] public noncomputable section
variable [CertiFFI.Programs.Signer.Function.Card.CTKernel.Load]
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard

open EC IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness

theorem firstPoint_aligned : firstPoint.toNat % 8 = 0 := by
  have g : CertiFFI.Programs.Signer.Facts.ct.gTable < 2^23 ∧ CertiFFI.Programs.Signer.Facts.ct.gTable % 8 = 0 := by decide +kernel
  have := Load.page
  have := Load.data
  show (BitVec.ofNat 64 (Load.bias + CertiFFI.Programs.Signer.Facts.ct.gTable) + 72#64).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

abbrev pointBase := Load.layout.textBase +
  (BitVec.ofNat 64 Symbols.ctEcmultGenOff - Gen.CtEcmultGen.entry)

theorem pointLocation : EC.tableAddress pointBase = firstPoint := LoadTable.pointTable

structure PointsAt (c : Inner.Call) (b : BitVec 64) : Prop where
  data : TableData c.s₀ (EC.tableAddress b)
  sep : ∀ q, InRange (EC.tableAddress b) (15 * 72) q → c.outside q
  bytes : ∀ q, InRange (EC.tableAddress b) (15 * 72) q → c.init.V q = el0ReadByte? c.s₀ q

theorem points (c : Envelope.Call) (base b : BitVec 64)
    {L : CtKernelLayout} {a : CtSignArgs}
    (d : CtSignDisjoint L a) (sp : c.init.sp = a.sp0) (view : c.init.V = el0ReadByte? c.s₀)
    (loc : EC.tableAddress b = L.rodataBase + BitVec.ofNat 64 (L.gTableOff + 72))
    (data : TableData c.s₀ (EC.tableAddress b)) : PointsAt (c.inner base) b := by
  have sep : ∀ q, InRange (EC.tableAddress b) (15 * 72) q → c.outside q := by
    rintro _ ⟨i,hi,rfl⟩
    unfold Envelope.Call.outside Envelope.Call.bottom Envelope.Call.sp
    rw [sp,show a.sp0 - 32#64 - 4096#64 = a.sp0 - 4128#64 by bv_omega]
    apply Nat.le_of_not_gt
    intro h
    apply d.stack_rodata _ _ (pointScope loc i hi)
    exact ⟨_,h,by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]; bv_omega⟩
  refine ⟨data,fun q h => Envelope.outsideInner base (sep q h),?_⟩
  intro q h
  rw [Envelope.innerSame base (sep q h),view]
  rfl

theorem entryPoints {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (es : EcdsaSpec) (ctx : Bytes 200)
    (x : CtSignX Load.layout a witnessImage F sk msg nd r k s) :
    PointsAt ((entryCall s es ctx sk msg nd).inner (envBase Load.layout)) pointBase := by
  apply points _ _ _ x.system.disjoint x.user.sp rfl pointLocation
  rw [pointLocation]
  exact pointTable x rfl firstPoint_aligned loadedByte (fun i _ => loadedByte_at i) deployedRow

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Linked
end
