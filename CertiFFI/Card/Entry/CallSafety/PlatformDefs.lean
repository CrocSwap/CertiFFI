/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.SynCoreStart
public import CertiFFI.Card.Walk.OpStep

/-! Instantiate a read-only code page with caller-selected bytes and
registers. Each image is independent and starts at the fixture's PC. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std
set_option autoImplicit false

abbrev state (d : SynCore.Input) := @SynCore.stS d

def word (d : SynCore.Input) (i : Nat) : BitVec 32 :=
  let j := 72 + 4 * i
  codeWord (d.pageByte j) (d.pageByte (j+1)) (d.pageByte (j+2)) (d.pageByte (j+3))

def env (d : SynCore.Input) (n : Nat) (ret : BitVec 64) : Env where
  code p w := ∃ i < n, p = BitVec.ofNat 64 (72 + 4 * i) ∧ w = word d i
  region p := 72 ≤ p.toNat ∧ p.toNat < 72 + 4 * n
  writes _ := False
  ret := ret

variable {d : SynCore.Input} {n : Nat} {ret : BitVec 64}

theorem safe (hn : n ≤ 16) (stop : 72 + 4 * n ≤ ret.toNat) : (env d n ret).Safe := by
  constructor
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    change 72 ≤ (BitVec.ofNat 64 (72 + 4 * i)).toNat ∧
      (BitVec.ofNat 64 (72 + 4 * i)).toNat < 72 + 4 * n
    simp only [BitVec.toNat_ofNat]
    omega
  · rintro _ _ ⟨i,hi,rfl,rfl⟩ eq
    change BitVec.ofNat 64 (72 + 4 * i) = ret at eq
    rw [← eq, BitVec.toNat_ofNat] at stop
    omega
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    rw [BitVec.toNat_ofNat]
    omega
  · rintro _ _ _ _ _ ⟨_,h,_⟩
    exact h

theorem det (hn : n ≤ 16) : CodeDet (env d n ret).code := by
  rintro _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,eq,rfl⟩
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at h
  rw [show i = j by omega]

theorem code (d : SynCore.Input) (ret : BitVec 64) (i : Nat) (hi : i < n) :
    (env d n ret).code (BitVec.ofNat 64 (72 + 4 * i)) (word d i) :=
  ⟨i,hi,rfl,rfl⟩

end CertiFFI.Card.Entry.CallSafety.Platform
end
