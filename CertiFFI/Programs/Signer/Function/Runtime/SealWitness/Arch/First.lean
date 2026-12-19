/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Complete
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Advance
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Orr
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open ProgramWitness CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open OSWitness.Contract
set_option maxHeartbeats 3500000

theorem resetState : seeReset state = state := reset memory

theorem small : Small state := by
  intro c hc
  rw [resetState] at hc
  obtain ⟨d,a,_,scope,lo⟩ := cfg
  rw [scope.cfg] at hc; cases hc; exact lo

theorem separate : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset state) := by
  rw [resetState]; exact readDescDisjoint

theorem fetchBacked (v : VA) : Step.FetchBacked (seeReset state) v := by
  rw [resetState]
  intro c hc a ha i hi
  have h := reads hc _ a ha
  exact backed (.inl (by unfold tables; omega))

theorem normal {v : VA} (h : Present v) : NormalLeaf (seeReset state) v := by
  rw [resetState]
  obtain ⟨c,hc,l,t⟩ := lowConfig h.1
  obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp h.2
  intro d hd m a desc p leaf
  rw [hc] at hd; cases hd
  rw [(translations l t h.1 pc ⟨false,true,false,true⟩).1] at leaf
  cases leaf
  have f := facts l h.1 pc
  simp [Cfg.attrs,f.idx,l.mair,Attrs.device]

theorem normalMapped {v : VA} (h : mapped v) : NormalLeaf (seeReset state) v := by
  obtain ⟨m,h,_⟩ := (readback v h).2
  exact normal (present h)

theorem distinct {v w : VA} {m n : MapEntry} (a : userMap state v = some m)
    (b : userMap state w = some n) (h : ¬ TagAlias v w) : m.pa ≠ n.pa :=
  fun e => h (ArchWitness.alias a b e)

theorem codeImage {p : VA} {n : Nat}
    (text : ∀ i < n, pageClass (page (p + BitVec.ofNat 64 i)) = some (false,true)) :
    Step.CodeImg (seeReset state) p n (fun i => virtualByte (p + BitVec.ofNat 64 i)) := by
  intro i hi
  have pg := text i hi
  obtain ⟨mem,m,_,_,_,_,_,_,fetch⟩ := readback _ (mapped_of_page pg)
  refine ⟨?_,?_,fetchBacked _⟩
  · rw [resetState]; exact mem
  · rw [resetState,fetch (by rw [ex,pg];rfl)]; rfl

def firstByte (i : Nat) := virtualByte (entry + BitVec.ofNat 64 i)
def firstWord := codeWord (firstByte 0) (firstByte 1) (firstByte 2) (firstByte 3)

theorem image : Step.CodeImg (seeReset state) entry 4 firstByte := by
  apply codeImage
  have text : (List.range 4).all (fun i =>
      pageClass (page (entry + BitVec.ofNat 64 i)) == some (false,true)) = true := by decide +kernel
  exact fun i hi => eq_of_beq (List.all_eq_true.mp text i (List.mem_range.mpr hi))

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
