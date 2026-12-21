/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.DecodeSite
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.ZeroSite
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.ScalarSite
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.RetryRegion

/-! All six sign_inner calls. The two ECDSA bodies at words 35 and 113
remain explicit pre-return hypotheses. Invalid keys skip initialization
and take the same zero-output exit as exhaustion. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Card Walk.OpStep
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false


structure Program (E : Env) (base scalar : BitVec 64) (c : Call) (tab : Table) : Prop where
  image : Image E base
  decode : Key.DecodeSite E base scalar
  zero : Key.ZeroSite E base scalar
  init : Key.InitSite E base c tab
  leaves : Key.ScalarSite E tab.shaBase scalar
  next : NextSite E base c tab
  links : Links E base
  ret : E.code (pcAt base 128) (Gen.CtEcdsaSignInner.words 128)

variable {E : Env} {base scalar : BitVec 64} {c : Call} {tab : Table}

theorem keyTest (pr : Program E base scalar c tab) (a : Start E c)
    (p : Permissions E c) (valid : Key.Valid c) :
    Contract E (pcAt base 0) (pcAt base 18) (atSnap c.s₀ c.init) (holds c.s₀ (Key.Tested c)) := by
  refine Contract.seq (Key.prologue pr.image a) ?_
  apply fromHolds
  intro t h
  refine Contract.seq (Key.decodeCall pr.image a p pr.decode valid h) ?_
  apply fromHolds
  rintro u ⟨x,ov,value,out⟩
  refine Contract.seq (Key.check pr.image value out) ?_
  apply fromHolds
  exact fun _ check => Key.zeroCall pr.image p pr.zero check

theorem contract (pr : Program E base scalar c tab) (a : Start E c)
    (p : Permissions E c) (valid : Key.Valid c) (bodies : Bodies E base c) :
    Contract E (pcAt base 0) (pcAt base 122) (atSnap c.s₀ c.init) (holds c.s₀ (Exit c)) := by
  refine Contract.seq (keyTest pr a p valid) ?_
  apply fromHolds
  intro t h
  refine Key.branch pr.image a h (Contract.seq (Key.seedRound pr.image a pr.init ?_) ?_)
  · exact fun _ v => Key.initialCalls p pr.init pr.leaves v
  · exact retryRegion pr.image a p pr.next pr.links bodies

theorem returns {w : BitVec 32} (pr : Program E base scalar c tab) (a : Start E c)
    (p : Permissions E c) (valid : Key.Valid c) (bodies : Bodies E base c)
    (next : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2^55) :
    Contract E (pcAt base 0) c.init.g[30] (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) :=
  Contract.seq (contract pr a p valid bodies) (resume pr.image p.slots.stack pr.ret next low)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
