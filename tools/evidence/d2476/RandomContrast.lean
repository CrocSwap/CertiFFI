module
public import RandomOutcome
/-! D2476. One successful Linux getrandom row and its syscall event.
Both bytes stay resident. The old raw frame and the raw content clause each
exclude the same outcome, while the tag-closed contract admits it. -/
public section
open IsaWitness.Std.Translate OSWitness.Machine OSWitness.Contract OSWitness.Linux
namespace RandomTest
set_option autoImplicit false
set_option maxRecDepth 20000

theorem getrandomContrast :
    ArmFull.Functions._get_TCR_EL2_Type_TBI0 (ArmFull.Register.TCR_EL2.get before.regs) =
      1#1 ∧
    (cfgAt before buf).any (fun c => c.tbi) ∧
    callNr u = 278 ∧ callArgs u 0 = buf ∧ callArgs u 1 = 1#64 ∧ callArgs u 2 = 0#64 ∧
    (el0Write? before buf).map Prod.fst = some 0x20160 ∧
    el0ReadPA? before buf = some 0x20160 ∧ el0ReadPA? before twin = some 0x20160 ∧
    el0ReadPA? after buf = some 0x20160 ∧ el0ReadPA? after twin = some 0x20160 ∧
    u.mem buf = some 0#8 ∧ v.mem buf = some 0xa5#8 ∧
    u.mem twin = some 0#8 ∧ v.mem twin = some 0xa5#8 ∧
    v.map = u.map ∧ v.regs = (Ret.ok 1).regs u.regs ∧
    input.tid ∈ k.threads ∧ k.owner twin = some input.tid ∧
    getrandomRow input (.done effect v) ∧
    os.CallOutcome u k (1 : Nat) (.done effect v)
      (.block (os.threads.save k (1 : Nat) v.regs)) ∧
    os.SvcEvent u k (1 : Nat) (.block (os.threads.save k (1 : Nat) v.regs)) ∧
    os.CallGuarantee k (1 : Nat) (callNr u) (callArgs u) ∧
    MemConfinedRes effect.writes u.mem v.mem ∧
    ¬ oldMemConfinedRes effect.writes u.mem v.mem ∧
    ¬ (∀ x, ¬ InBuffers effect.writes x → ¬ InBuffers effect.mapEdits x →
      space.content effect.k' v x = space.content k u x) := by
  obtain ⟨raw, aliasPA, config⟩ := atBuf
  obtain ⟨b0, b1⟩ := changed raw
  obtain ⟨t0, t1⟩ := changed aliasPA
  refine ⟨tbiReg, ?_, number, arg0, arg1, flags, write, (paBefore _).trans raw,
    (paBefore _).trans aliasPA, (paAfter _).trans raw, (paAfter _).trans aliasPA,
    b0, b1, t0, t1, mapEq, ret, List.mem_singleton_self 1, rfl, admitted, result, svc,
    caller, fixed, oldFails, oldContentFails⟩
  rw [cfgBefore]
  exact config

end RandomTest
