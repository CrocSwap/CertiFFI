/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.TerminalDecode
public import IsaWitness.Release.Export.SveV1.B

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

structure RegisterRelease (s : State) (idx : Int) (m : SailM Unit) : Prop where
  outcome : RegisterExit (m s)
  terminal : TerminalExit s idx (m s)
  noME : NoME m s
  noSee : Decode.NoSee (m s)
  keeps : KeepsBtt m s

structure SelectedRelease (k : DeltaKey) (floor : Option Int) (w : BitVec 32)
    (s : State) (m : SailM Unit) : Prop extends RegisterRelease s k.desc.see m where
  mask : w &&& k.desc.mask = k.desc.value
  rank : floor.getD (-1) < k.desc.see
  word : WordResult (inventory bytePrograms k) w s

theorem cntbRelease {real : Type} [SailReal real] (x : Cntb.Fields) (s : State)
    (ready : Ready .cntb s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (Cntb.encode x)
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s :=
  TerminalExit.release (cntbTerminal (real := real) x s ready off enc matched)

theorem cntbHitRelease {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& DeltaKey.cntb.desc.mask = DeltaKey.cntb.desc.value)
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterRelease s DeltaKey.cntb.desc.see (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨x, rfl⟩ := cntbFacts.onto w hit
  have term := cntbTerminal (real := real) x s ready phase.1.off enc matched
  obtain ⟨⟨safe, retry⟩, keeps⟩ := cntbRelease (real := real) x s ready phase.1.off enc matched
  exact ⟨cntbDecodeExit x s ready phase enc matched, term, safe, retry, keeps⟩

theorem cntbSelectedRelease {real : Type} [SailReal real] {floor : Option Int}
    {w : BitVec 32} {s : State} (hit : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .cntb floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp hit
  exact ⟨cntbHitRelease w s mask ready phase enc matched, mask, rank, selectedWord hit ready⟩

theorem dupRelease {real : Type} [SailReal real] (x : Dup.Fields) (s : State)
    (ready : Ready .dup s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (Dup.encode x)
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s :=
  TerminalExit.release (dupTerminal (real := real) x s ready off enc matched)

theorem dupHitRelease {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& DeltaKey.dup.desc.mask = DeltaKey.dup.desc.value)
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterRelease s DeltaKey.dup.desc.see (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨x, rfl⟩ := dupFacts.onto w hit
  have term := dupTerminal (real := real) x s ready phase.1.off enc matched
  obtain ⟨⟨safe, retry⟩, keeps⟩ := dupRelease (real := real) x s ready phase.1.off enc matched
  exact ⟨dupDecodeExit x s ready phase enc matched, term, safe, retry, keeps⟩

theorem dupSelectedRelease {real : Type} [SailReal real] {floor : Option Int}
    {w : BitVec 32} {s : State} (hit : select w floor = some (.extra .dup))
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .dup floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp hit
  exact ⟨dupHitRelease w s mask ready phase enc matched, mask, rank, selectedWord hit ready⟩

theorem ptrueRelease {real : Type} [SailReal real] (x : Ptrue.Fields) (s : State)
    (ready : Ready .ptrue s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (Ptrue.encode x)
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s :=
  TerminalExit.release (ptrueTerminal (real := real) x s ready off enc matched)

theorem ptrueHitRelease {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& DeltaKey.ptrue.desc.mask = DeltaKey.ptrue.desc.value)
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterRelease s DeltaKey.ptrue.desc.see (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨x, rfl⟩ := ptrueFacts.onto w hit
  have term := ptrueTerminal (real := real) x s ready phase.1.off enc matched
  obtain ⟨⟨safe, retry⟩, keeps⟩ := ptrueRelease (real := real) x s ready phase.1.off enc matched
  exact ⟨ptrueDecodeExit x s ready phase enc matched, term, safe, retry, keeps⟩

theorem ptrueSelectedRelease {real : Type} [SailReal real] {floor : Option Int}
    {w : BitVec 32} {s : State} (hit : select w floor = some (.extra .ptrue))
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .ptrue floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp hit
  exact ⟨ptrueHitRelease w s mask ready phase enc matched, mask, rank, selectedWord hit ready⟩

theorem whileloRelease {real : Type} [SailReal real] (x : Whilelo.Fields) (s : State)
    (ready : Ready .whilelo s) (off : Debug.Off s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (Whilelo.encode x)
    (NoME m s ∧ Decode.NoSee (m s)) ∧ KeepsBtt m s :=
  TerminalExit.release (whileloTerminal (real := real) x s ready off enc matched)

theorem whileloHitRelease {real : Type} [SailReal real] (w : BitVec 32) (s : State)
    (hit : w &&& DeltaKey.whilelo.desc.mask = DeltaKey.whilelo.desc.value)
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterRelease s DeltaKey.whilelo.desc.see (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨x, rfl⟩ := whileloFacts.onto w hit
  have term := whileloTerminal (real := real) x s ready phase.1.off enc matched
  obtain ⟨⟨safe, retry⟩, keeps⟩ := whileloRelease (real := real) x s ready phase.1.off enc matched
  exact ⟨whileloDecodeExit x s ready phase enc matched, term, safe, retry, keeps⟩

theorem whileloSelectedRelease {real : Type} [SailReal real] {floor : Option Int}
    {w : BitVec 32} {s : State} (hit : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    SelectedRelease .whilelo floor w s (__DecodeExecute (real := real) .__A64 w) := by
  obtain ⟨mask, rank⟩ := selectIff.mp hit
  exact ⟨whileloHitRelease w s mask ready phase enc matched, mask, rank, selectedWord hit ready⟩

end CertiFFI.Card.Rules.Std.SveV1
