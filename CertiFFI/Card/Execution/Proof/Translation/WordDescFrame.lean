/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Execution.Proof.Translation.FlatCodeFrame
public import CertiFFI.Card.Execution.Proof.WordFromFlat
public import CertiFFI.Card.Execution.Proof.Translation.AsyncVisible

open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.Leak

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

theorem wordPremises_of_flat_frame [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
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
  have e := flatWordAt_congr same
  rw [← e] at hc hd hi hesb hp
  exact wordPremises_of_flat hrun f hal hr hm hc hd hi hesb hls hcanon hp

theorem async_desc_writes [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} {ws : List (Nat × BitVec 8)} (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ d ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1,
        ∀ i < 8, w.1 ≠ d + i) (dis : DescDisjoint s) : DescDisjoint t := by
  apply async_desc regs _ dis
  intro va c cfg d hd i hi
  rw [mem]
  exact fold_bytes_outside ws s.mem (fun w hw => away w hw va c cfg d hd i hi)

end CertiFFI.Card.Execution.Proof.Translation
