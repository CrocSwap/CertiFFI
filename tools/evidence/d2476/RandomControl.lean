module
public import RandomState
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainReadOnly
public import IsaWitness.Release.L6.L3A.W11.Slots
public import IsaWitness.Release.L6.L4B.ReadBytePA
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.Release.Export.SveV1.Step
@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Export.IscVarW IsaWitness.Std.ArchFacts
open OSWitness.Contract OSWitness.Machine
namespace RandomTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier

private theorem ctl (r : Regs) (i : Fin 31) (x : BitVec 64)
    (h : translationControlLocs.all (fun l => !(Loc.gpr i).overlaps l) = true) :
    Agree translationControlLocs r {r with gpr := r.gpr.set i.val x} := by
  intro l hl
  have no : (Loc.gpr i).overlaps l = false := by simpa using List.all_eq_true.1 h l hl
  let t := {r with gpr := r.gpr.set i.val x}
  have a := IsaWitness.Std.Loc.copy_frame (Loc.gpr i) l no t r
  have e : (Loc.gpr i).copy t r = t := by simp [Loc.copy, t]
  rw [e] at a
  exact a l (by simp)

private theorem join {r s t : Regs} (h : Agree translationControlLocs r s)
    (g : Agree translationControlLocs s t) : Agree translationControlLocs r t := by
  intro l hl
  have a := g l hl
  rw [← h l hl, LocAlg.copy_src] at a
  exact a

private theorem ctlBefore : Agree translationControlLocs stS.regs before.regs := by
  exact join (ctl stS.regs 8 278#64 (by decide +kernel))
    (join (ctl _ 1 1#64 (by decide +kernel)) (ctl _ 0 buf (by decide +kernel)))

theorem cfgBefore (x : VA) : cfgAt before x = cfgAt stS x :=
  IsaWitness.Export.C2.cfgAtControlLocal stS before x ctlBefore

theorem ctlAfter : Agree translationControlLocs stS.regs after.regs :=
  join ctlBefore (ctl before.regs 0 1#64 (by decide +kernel))

theorem cfgAfter (x : VA) : cfgAt after x = cfgAt stS x :=
  IsaWitness.Export.C2.cfgAtControlLocal stS after x ctlAfter

theorem number : callNr u = 278 := by decide +kernel
theorem arg0 : callArgs u 0 = buf := by decide +kernel
theorem arg1 : callArgs u 1 = 1#64 := by decide +kernel
theorem flags : callArgs u 2 = 0#64 := by decide +kernel

private theorem finishRegs (s : State) :
    userRegs (finish s) = (Ret.ok 1).regs (userRegs s) := by
  have g : (fun i : Fin 31 => (s.regs.gpr.set 0 1#64)[i]) =
      fun i : Fin 31 => if i = 0 then 1#64 else s.regs.gpr[i] := by
    funext i
    change (s.regs.gpr.set 0 1#64)[i.val] = if i = 0 then 1#64 else s.regs.gpr[i.val]
    rw [Vector.getElem_set]
    split <;> split <;> first | rfl | omega
  exact congrArg (fun a => { OSWitness.Machine.userRegs s with gpr := a }) g

theorem ret : v.regs = (Ret.ok 1).regs u.regs := finishRegs before
