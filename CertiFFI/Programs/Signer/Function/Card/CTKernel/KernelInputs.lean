/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryMemOS
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Layout

/-! A data presentation of every admitted signing call. SP and LR range over
their aligned slots. The two inverse laws for signed inputs below allow the
card to be applied at any existing call, including arbitrary optional data. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelInputs
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
set_option autoImplicit false

structure Registers where
  sig65 : BitVec 64
  sk : BitVec 64
  msg : BitVec 64
  ndata : BitVec 64
  hasNdata : BitVec 32
  stackSlot : Nat
  returnSlot : Nat

/-- Slots 0 through 257 lack room for the 4128-byte frame. -/
def stack (i : Nat) := BitVec.ofNat 64 ((i % (2^60 - 258) + 258) * 16)
def link (i : Nat) := BitVec.ofNat 64 (i % 2^53 * 4)

theorem stack_nat (i : Nat) : (stack i).toNat = (i % (2^60 - 258) + 258) * 16 := by
  have h := Nat.mod_lt i (show 0 < 2^60 - 258 by decide)
  unfold stack
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem link_nat (i : Nat) : (link i).toNat = i % 2^53 * 4 := by
  have h := Nat.mod_lt i (show 0 < 2^53 by decide)
  unfold link
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def args (x : Registers) : CtSignArgs where
  sig65 := x.sig65
  sk := x.sk
  msg := x.msg
  ndata := x.ndata
  hasNdata := x.hasNdata
  sp0 := stack x.stackSlot
  ret := link x.returnSlot
  sp_align := by rw [stack_nat]; omega
  sp_room := by rw [stack_nat]; omega
  ret_align := by rw [link_nat]; omega
  ret_low := by
    rw [link_nat]
    have h := Nat.mod_lt x.returnSlot (show 0 < 2^53 by decide)
    omega

def registers (a : CtSignArgs) : Registers :=
  ⟨a.sig65, a.sk, a.msg, a.ndata, a.hasNdata, a.sp0.toNat / 16 - 258, a.ret.toNat / 4⟩

private theorem args_ext (a b : CtSignArgs)
    (sig : a.sig65 = b.sig65) (sk : a.sk = b.sk) (msg : a.msg = b.msg)
    (nd : a.ndata = b.ndata) (has : a.hasNdata = b.hasNdata)
    (sp : a.sp0 = b.sp0) (lr : a.ret = b.ret) : a = b := by
  cases a
  cases b
  rw [CtSignArgs.mk.injEq]
  exact ⟨sig, sk, msg, nd, has, sp, lr⟩

set_option maxRecDepth 40000 in
theorem args_registers (a : CtSignArgs) : args (registers a) = a := by
  have sp : stack (a.sp0.toNat / 16 - 258) = a.sp0 := by
    apply BitVec.eq_of_toNat_eq
    rw [stack_nat]
    have := a.sp0.isLt
    have := a.sp_room
    have := a.sp_align
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have lr : link (a.ret.toNat / 4) = a.ret := by
    apply BitVec.eq_of_toNat_eq
    rw [link_nat]
    have := a.ret_align
    have := a.ret_low
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  exact args_ext (args (registers a)) a rfl rfl rfl rfl rfl sp lr

theorem bytes {n : Nat} (b : Bytes n) : Sha.buffer n (KernelLayout.byte b) = b :=
  KernelLayout.bytes_ext (fun i => Sha.buffer_get _ i)

theorem optional (nd : Option (Bytes 32)) :
    (nd.map KernelLayout.byte).map (Sha.buffer 32) = nd := by
  cases nd <;> simp [bytes]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelInputs
end
