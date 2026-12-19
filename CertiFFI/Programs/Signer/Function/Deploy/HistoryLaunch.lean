/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVLaunch

/-!
# The signer's launch view

At index zero both views use the start registers and the initial physical
memory. File data and zero tails must be checked at this state. A stored
byte cannot repair a conflicting resident byte.
-/
public section
namespace CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Abi CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Standard OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The page address cannot wrap when the complete mapped extent lies below
the user limit. The upper bound is strict even for the last segment. -/
theorem launchOK_of_pages {P : ProgramFacts} {page extent : Nat}
    (covers : P.span ≤ extent) (limit : 4096 * page + extent < 2 ^ 47) :
    LaunchOK (BitVec.ofNat 64 (4096 * page)) P := by
  unfold LaunchOK
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4096 * page < 2 ^ 64 by omega), Nat.mul_mod_right]
  exact ⟨rfl, by omega⟩

variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {k : LinuxK} {s : State} {b : OSWitness.Machine.VA} {P : ProgramFacts}

/-- Per-load memory checks suffice for the whole stored image. Only bytes
absent from resident memory use the kernel's backing store. -/
theorem imageAtLaunchP_of_loads
    (el : s.regs.PSTATE.EL = 0#2)
    (pc : s.regs._PC = b + BitVec.ofNat 64 P.entryOff)
    (load : ∀ seg ∈ P.segs, ∀ j, j < seg.2.2.1 →
      let va := b + BitVec.ofNat 64 (seg.1 + j)
      let value := if j < seg.2.1 then chunkByteAt seg.2.2.2 j else some 0
      (userSide s).mem va = value ∨ ((userSide s).mem va = none ∧ k.stored va = value)) :
    ImageAtLaunchP vvar vdso fa b P k s := by
  refine ⟨?_, (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s el).trans pc⟩
  intro va byte hb
  change ((userSide s).mem va <|> k.stored va) = some byte
  unfold ProgramFacts.stored imageStored at hb
  let o := (va - b).toNat
  cases hs : P.segs.find? (segHit o) with
  | none => dsimp only [o] at hs; simp only [hs, reduceCtorEq] at hb
  | some seg =>
    have hm := List.mem_of_find?_eq_some hs
    have hit := List.find?_some hs
    change (decide (seg.1 ≤ o) && decide (o < seg.1 + seg.2.2.1)) = true at hit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
    have h := load seg hm (o - seg.1) (by omega)
    have addr : b + BitVec.ofNat 64 (seg.1 + (o - seg.1)) = va := by
      rw [Nat.add_sub_of_le hit.1, BitVec.add_comm]
      simp only [o, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_add_cancel]
    dsimp only at h
    rw [addr] at h
    dsimp only [o] at hs h
    simp only [hs] at hb
    rw [hb] at h
    rcases h with mem | ⟨mem, stored⟩
    · rw [mem]; rfl
    · rw [mem, stored]; rfl

/-- Linux launch establishes EL0 for the unique actual start, independently
of how many own steps the view contains. -/
theorem launch_el0 {main : Nat} {x : RealRun} {tidOf : Nat → Nat}
    (init : OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) tidOf main x k)
    (start : x.start main = some s) : s.regs.PSTATE.EL = 0#2 := by
  obtain ⟨t, ht, hi⟩ := init
  have eq := Option.some.inj (ht.symm.trans start)
  subst t
  exact hi.2.2.1.1

/-- In both arms the pin plus the independent PC check is equivalent to
actual launch evidence at the initial memory. A wrong PC cannot pass. -/
theorem launchPin_iff {main : Nat} {x : RealRun} {tidOf : Nat → Nat}
    (init : OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) tidOf main x k)
    (start : x.start main = some s) (entryPC : OSWitness.Machine.VA)
    (AtLaunch : LinuxK → State → Prop) (ys : List State) (ks : List LinuxK) :
    (s.regs._PC = entryPC ∧ LaunchPin vvar vdso fa main entryPC AtLaunch x k ys ks) ↔
    (s.regs._PC = entryPC ∧ AtLaunch k {s with mem := x.init}) := by
  have el := launch_el0 init start
  have hpc := CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc {s with mem := x.init} el
  constructor
  · rintro ⟨pc, pin⟩
    have h : (x.start main).map (fun t => {t with mem := x.init}) = some {s with mem := x.init} := by
      rw [start]; rfl
    exact ⟨pc, pin _ h (hpc.trans pc)⟩
  · rintro ⟨pc, image⟩
    refine ⟨pc, ?_⟩
    intro a ha _
    change (x.start main).map (fun t => {t with mem := x.init}) = some a at ha
    simp only [start, Option.map_some, Option.some.injEq] at ha
    exact ha ▸ image

theorem launchPin_of_image {main : Nat} {x : RealRun} {tidOf : Nat → Nat}
    (init : OSWitness.Deploy.LaunchK (linuxOS vvar vdso fa) tidOf main x k)
    (start : x.start main = some s)
    (image : ImageAtLaunchP vvar vdso fa b P k {s with mem := x.init})
    (ys : List State) (ks : List LinuxK) :
    s.regs._PC = b + BitVec.ofNat 64 P.entryOff ∧
    LaunchPin vvar vdso fa main (b + BitVec.ofNat 64 P.entryOff)
      (ImageAtLaunchP vvar vdso fa b P) x k ys ks := by
  have hpc := CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc {s with mem := x.init}
    (launch_el0 (s := s) init start)
  exact (launchPin_iff init start _ _ ys ks).mpr ⟨hpc.symm.trans image.2, image⟩

end CertiFFI.Programs.Signer.Function.Deploy
end
