/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import CertiFFI.Card.Rules.Release.Export.CT.Decoder
public import CertiFFI.Card.Rules.Release.Export.CT.Backing
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle

public noncomputable section
open OSWitness.Deploy.Execution.Assumptions (L1CycleStartPremises357S)
open OSWitness.Deploy.Execution.Assumptions
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Normal
open CertiFFI.Card.Rules.Release.CT.Placed
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {canon inv : InventoryWitnesses} {s t : State} {c : Cfg} {acc : AccessDescriptor}
variable {l : Layout} {i : Nat} {real : Type} [SailReal real] {tick : Tick}

theorem Placed.fetchUpdate {pa : Nat} {u : Option LeafUpdate}
    (placed : Placed l s s.regs._PC c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u))
    (j : Fin 8) :
    (applyUpdate c.ee s.mem u).get? (l.inputPA + j.val) = s.mem.get? (l.inputPA + j.val) := by
  let fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts := inferInstance
  let sf : IsaWitness.ModelIface.Arch.S3Straddle.Facts := inferInstance
  obtain ⟨a, g, p, alts⟩ := fw.okResult_singleton _ _ _ ok
  let alt : Alt := ⟨.ok pa a g p, u⟩
  have mem : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts := by
    rw [alts]
    exact List.mem_cons_self
  refine sf.applyUpdate_get?_outside c.ee s.mem u (l.inputPA + j.val) ?_
  intro upd eq k hk
  have hit := (sf.walkUpdateIsFlags c (memOf s) fetchAccess s.regs._PC alt upd mem eq).2.1
  have apart := (placed.spec hit ⟨k, hk⟩).1
  change PublicByte l (upd.addr + k) at apart
  unfold PublicByte at apart
  omega

theorem Normal.operand (step : Normal real l i s t tick)
    (h : L1CycleStartPremises357S canon inv s c acc) (placed : Placed l s s.regs._PC c) :
    ∃ drawn f x, ReachExec s f x drawn (word l i) ∧
      x.regs.gpr[1] = (input l) ∧ x.regs.gpr[30] = (target l) ∧ x.regs._PC = pc l i ∧
      x.regs.__BranchTaken = false ∧
      ∀ j : Fin 8, x.mem.get? (l.inputPA + j.val) = s.mem.get? (l.inputPA + j.val) := by
  obtain ⟨d, f, x, _, _, reach, ok, mem, _, base, lr, addr, branch⟩ := step.decoder h
  refine ⟨d, f, x, reach, base, lr, addr, branch, fun j => ?_⟩
  rw [mem]
  exact placed.fetchUpdate ok j

end CertiFFI.Card.Rules.Release.CT
