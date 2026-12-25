/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.NonceRound
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts

/-! Exercise the indexed contract at the first invocation from the linked
entry. The prefix ends immediately before the BL, at the very state from
which the witnessed Next invocation starts. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA ECDSA.Envelope
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Gen.CtEcdsaSignEnvelopeBlocks
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000

def Exercise (r : LaunchRecord) (a : CtSignArgs) (k : LinuxK) (s : State)
    (c : Inner.Call) : Prop :=
  ∃ n x y o, SysRun (env a) n s x ∧ At (env a) callPC x ∧ Invoked r a k c 0 x y o

theorem first {a : CtSignArgs} {b scalar : BitVec 64} {tab : Inner.Table} {c : Envelope.Call}
    (r : LaunchRecord) (k : LinuxK) (dis : CtSignDisjoint witnessLayout a)
    (pr : Program (env a) b base scalar tab c) (start : Start (env a) c)
    (valid : Inner.Key.Valid (c.inner b)) (range : Inner.Key.InRange (c.inner b))
    (s : State) (atPC : At (env a) (pcAt b 0) s) (init : atSysSnap c.s₀ c.init s) :
    Exercise r a k s (c.inner b) := by
  obtain ⟨n,x,rx,ax,hx⟩ := block0 (env a) pr.image.good pr.image.det c.s₀ b c.init.g c.init.sp
    c.init.fl c.init.dit c.init.ssbs c.init.V pr.image.code (frontAccess b start.stack start.features)
    s atPC init
  obtain ⟨imm,bl⟩ := pr.link
  have enter : Contract (env a) (pcAt b 7) (Gen.CtEcdsaSignInnerBlocks.pcAt base 0)
      (atSnap c.s₀ (c.plain b)) (atSnap c.s₀ (c.inner b).init) :=
    stepBl pr.image.good pr.image.det imm bl.code (pr.inner.image.code.1 0 (by decide +kernel))
      bl.continues bl.safe bl.form rfl (by rw [bl.dest]; exact pr.inner.image.low 0 (by decide)) bl.dest
  have p := permissions b start
  have st := innerStart b start
  have seed := Inner.Key.seedRound pr.inner.image st pr.inner.init
    (fun _ v => Inner.Key.initialCalls p pr.inner.init pr.inner.leaves v)
  have setup := Contract.seq (Inner.keyTest pr.inner st p valid)
    (Contract.seq (Inner.Key.accept pr.inner.image range) seed)
  obtain ⟨m,y,ry,ay,hy⟩ := Contract.seq enter setup x ax hx.1
  obtain ⟨j,z,t,o,rz,az,h⟩ := round r k 0 (by decide) dis pr.inner st ay hy
  exact ⟨_,z,t,o,rx.append (ry.append rz).toSysRun,az,h⟩

theorem entry {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha)
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord} {k : LinuxK} {s : State}
    (ctx : Bytes 200) (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (range : 0 < Drbg.decode sk ∧ Drbg.decode sk < Secp.n) :
    Exercise r a k s ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)) := by
  obtain ⟨inner,valid⟩ := Linked.entryE1 hs ctx x core acc
  have pr := witnessPlacement.program (c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd)
    x.system.disjoint inner
  have atPC := x.atEntry core.facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  have pc : witnessLayout.textBase + BitVec.ofNat 64 witnessLayout.envOff =
      pcAt (envBase witnessLayout) 0 := by simp [pcAt,envPlace]
  rw [pc] at atPC
  exact first r k x.system.disjoint pr (x.start core.facts acc rfl) valid range s atPC (entrySnap_at s)

open Shared in
theorem exercise {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    (hs : Secp.VerifyKeySound hp cl ha) (i : Fin 2) :
    Exercise r args k (state i)
      ((entryCall (state i) (Secp.spec hp cl ha hs) ctx (key i) msg none).inner (envBase witnessLayout)) :=
  entry hs ctx (x i) (core i) (acc i) (range i)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
end
