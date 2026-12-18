/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

/-- Even if an interrupt preempts execution, the initial fetch view is
equivalent to a physical word after the fetch translation update. -/
theorem sve_pattern_physical {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (aligned : s.regs._PC.toNat % 4 = 0) (w : BitVec 32) :
    fetchWord? s s.regs._PC = some w ↔
      ∃ (pa : Nat) (u : Option LeafUpdate) (b0 b1 b2 b3 : BitVec 8),
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u) ∧
        (applyUpdate c.ee s.mem u).get? pa = some b0 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2 ∧
        (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3 ∧
        w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0 := by
  let fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts := inferInstance
  let fc : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts := inferInstance
  constructor
  · intro view
    have scope : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
    obtain ⟨pa,u,a,b,d,e,ok,_,rest⟩ := fw.fetchWord_physBytes s _ c scope.cfg aligned w view
    exact ⟨pa,u,a,b,d,e,ok,rest⟩
  rintro ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  obtain ⟨attrs,g,p,alts⟩ := fw.okResult_singleton _ _ _ translated
  obtain ⟨a,_,_,ha,_,fa,_,_⟩ := fc.ifetchAcc_run H.hacc
  subst a
  rw [← fa] at alts
  have hm : (⟨.ok pa attrs g p,u⟩ : Alt) ∈
      (translate c (memOf s) (accessOf acc true) s.regs._PC).alts := by rw [alts]; simp
  cases H.tr with
  | fault k lvl _ _ allFault =>
    have bad := allFault _ hm
    cases bad
  | mapped scope _ allOk =>
    obtain ⟨_,_,_,_,success,nd,_⟩ := allOk _ hm
    cases success
    have lane (i : Nat) (hi : i < 4) :
        el0FetchByte? s (s.regs._PC + BitVec.ofNat 64 i) =
          (applyUpdate c.ee s.mem u).get? (pa + i) := by
      obtain ⟨cfg, address⟩ :=
        fw.fetchWord_translateLane s _ c scope.cfg aligned pa u translated i hi
      simp [el0FetchByte?,cfg,address,need,nd i hi]
    have view : fetchWord? s s.regs._PC = some w := by
      have e0 : el0FetchByte? s s.regs._PC = some b0 := by simpa using (lane 0 (by decide)).trans h0
      have e1 : el0FetchByte? s (s.regs._PC + 1) = some b1 := (lane 1 (by decide)).trans h1
      have e2 : el0FetchByte? s (s.regs._PC + 2) = some b2 := (lane 2 (by decide)).trans h2
      have e3 : el0FetchByte? s (s.regs._PC + 3) = some b3 := (lane 3 (by decide)).trans h3
      unfold fetchWord?
      rw [e0,e1,e2,e3,word]
      rfl
    exact view

theorem gb10_sve_quiet_bytes {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0)
    {pa : Nat} {u : Option LeafUpdate} {b0 b1 b2 b3 : BitVec 8}
    (translated : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,u))
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (h0 : (applyUpdate c.ee s.mem u).get? pa = some b0)
    (h1 : (applyUpdate c.ee s.mem u).get? (pa + 1) = some b1)
    (h2 : (applyUpdate c.ee s.mem u).get? (pa + 2) = some b2)
    (h3 : (applyUpdate c.ee s.mem u).get? (pa + 3) = some b3)
    (word : w = BitVec.append (BitVec.append (BitVec.append b3 b2) b1) b0)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value) (reg : RegisterKey k) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = [] ∧
      ((dataVATraceV3 (eventDelta s final)).map fun row => row.2.1).sum = 0 ∧
      ((cycleA64Word s = none ∧ final.mem = s.mem) ∨
       (cycleA64Word s = some w ∧ final.mem = applyUpdate c.ee s.mem u)) := by
  have view := (sve_pattern_physical H aligned w).mpr ⟨pa,u,b0,b1,b2,b3,translated,h0,h1,h2,h3,word⟩
  obtain ⟨final,ok,_,pre,empty,paths⟩ :=
    registerCycleEvents (real := real) H matched host aligned view reg hit
  refine ⟨final,ok,pre,empty,by rw [empty]; rfl,?_⟩
  rcases paths with skip | ⟨obs,pa',u',tr,mem⟩
  · exact .inl skip
  rw [translated] at tr
  cases tr
  exact .inr ⟨obs,mem⟩

end CertiFFI.Card.Rules.Std.SveV1
