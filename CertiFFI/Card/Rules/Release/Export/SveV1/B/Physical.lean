/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveSelected
public import IsaWitness.Release.Export.SvePhysical
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Quiet
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.ReachedSafe

open IsaWitness.Std.SveV1 (fetchQuery observedIff observedPhysical observedReach observedView)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000

open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception

theorem sve_fetch_bytes {s f x : State} {c : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    {floor : Option Int} (admitted : ∃ j, active w floor j = true) :
    fetchWord? s s.regs._PC = some w ∧
    (∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
      pa + 4 < 2 ^ 56 ∧ (∀ i < 4, isMMIO (pa + i) = false) ∧
      (∀ i < 4, ((applyUpdate c.ee s.mem u).get? (pa + i)).isSome) ∧
      w = readWordLE (applyUpdate c.ee s.mem u) pa) ∧
    ∃ k, select w floor = some (.extra k) ∧
      (∀ fl, (∃ j, active w fl j = true) → select w fl = some (.extra k)) ∧
      WordResult (inventory bytePrograms k) w x := by
  obtain ⟨k, hit⟩ := admitted
  have selected := selectIff.mpr (activeHit hit)
  have ready := (reachedReady H reach).1 k
  obtain ⟨view, phys⟩ := observedPhysical H ((observedIff H).mpr ⟨_, _, _, reach⟩)
  exact ⟨view, phys, k, selected, (fetchQuery (activeHit hit).1).2.2, selectedWord selected ready⟩

theorem gb10_sve_stage_one_bytes {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    {req : InterruptReq} {s0 s1 : State}
    (draw : cycleDraws s = .ok req s0) (poll : TakePendingInterrupts req s0 = .ok false s1)
    {k : DeltaKey} (hit : w &&& k.desc.mask = k.desc.value) :
    (∃ drawn f x, ReachExec s f x drawn w ∧ select w none = some (.extra k) ∧
      WordResult (inventory bytePrograms k) w x) ∧
    NoME (__TopLevel (real := real) ()) s ∧ AvoidsSErrorAt (__TopLevel (real := real) ()) s ∧
    KeepsBtt (__TopLevel (real := real) ()) s := by
  have view := (sve_pattern_physical H aligned w).mpr
    ⟨pa, u, b0, b1, b2, b3, translated, h0, h1, h2, h3, word⟩
  obtain ⟨drawn, f, x, reach⟩ := observedReach H ((observedView H draw poll aligned).mpr view)
  obtain ⟨sel, result, safe⟩ := reachedSafe (real := real) H matched reach hit
  exact ⟨⟨drawn, f, x, reach, sel, result⟩, safe⟩

end CertiFFI.Card.Rules.Std.SveV1
