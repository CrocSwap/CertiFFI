/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Cycle.Export.WordDescFrame
public import IsaWitness.ModelIface.Arch.Export.UserFetchRegs
public import IsaWitness.ModelIface.Arch.Export.UserFetchDraw
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu

open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation

namespace CertiFFI.Card.Execution.Memory.Translation
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem word_frame
    {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hrun : RunPremises s c acc) (f g : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (same : ∀ i : Fin 4, f (s.regs._PC + BitVec.ofNat 64 i.val) =
      g (s.regs._PC + BitVec.ofNat 64 i.val))
    (hc : ∃ k, classifyForm (flatWordAt g s.regs._PC) = some k ∧ (inv k).isSome)
    (hd : LdxpOverlap128Word (flatWordAt g s.regs._PC) = false)
    (hi : ImpDefSysWord (flatWordAt g s.regs._PC) = false)
    (hesb : EsbWord (flatWordAt g s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (hls : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (hcanon : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (hp : P (flatWordAt g s.regs._PC)) :
    WordPremises canon inv s c acc ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts := by
    let hO : IsaWitness.ModelIface.Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts :=
      inferInstance
    exact ⟨hO.spePre_quiet⟩
  haveI := IsaWitness.Export.S6.spePostFacts
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact wordPremises_of_flat_frame hrun f g hal hr hm same hc hd hi hesb hls hcanon hp

theorem descriptor_frame
    {s t : State} {ws : List (Nat × BitVec 8)} (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ d ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1,
        ∀ i < 8, w.1 ≠ d + i) (dis : DescDisjoint s) : DescDisjoint t := by
  exact async_desc_writes regs mem away dis

theorem fetch_regs {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (sc : InScope s va acc c) (regs : t.regs = s.regs) :
    (ifetchAcc t).map (fun a => accessOf a true) =
      (ifetchAcc s).map (fun a => accessOf a true) ∧
    (t.choiceState = s.choiceState → t.choiceOcc.getD 769 0 = s.choiceOcc.getD 769 0 →
      ifetchAcc t = ifetchAcc s) :=
  ⟨(IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs.ifetch_access_of_regs sc regs).1,
    IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory.ifetchAcc_of_same_draw sc regs⟩

end CertiFFI.Card.Execution.Memory.Translation
