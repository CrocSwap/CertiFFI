/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntrySystem
public import CertiFFI.Card.Interrupt.Entry.RecordedReplay

/-! Project complete returning visits into the functional card. The initial
instruction is included. Ordinary recorded segments can be concatenated with
system segments before matching against any first-return walk. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std (State)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry (Recorded Retired AccessPlan)
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {r : LaunchRecord} {k : LinuxK} {s t entry : State} {n : Nat} {E : Env}
  {plan : AccessPlan} {system : RunStep → BitVec 32 → Prop}

def PlanDispatch (plan : AccessPlan) (E : Env) (L : CtKernelLayout) (a : CtSignArgs) : Prop :=
  ∀ (p : RunStep) (op : Listing.Op) (d : Nat), plan p.pre.regs._PC = some (op,d) →
    Retired E (ctFullScope L a) p op d →
    OrdinaryRow (ctFullScope L a) p op.encode

theorem recordedEntryRows (log : Recorded plan E (ctFullScope L a) n s t)
    (decode : PlanDispatch plan E L a) :
    VisitRows E r.main k (EntrySite entry L a system) 0 s t := by
  obtain ⟨xs,ks,os,path,_,each,rows⟩ := recordedRows log r.main k decode
  refine ⟨xs,ks,os,path,each,?_⟩
  intro p hp w cur
  obtain ⟨plain,nr,ev⟩ := rows p (List.mem_of_mem_drop hp) w cur
  refine ⟨plain,.inl ⟨nr,.inl (.inl ?_)⟩⟩
  rcases ev with branch | site
  · exact BranchWord.residue branch
  · exact SiteProof.residue site

theorem returnSitesOfRows
    (rows : VisitRows E r.main k (EntrySite s L a system) 0 s t)
    (stop : t.regs._PC = E.ret) : ReturnSites r L a E k s system := by
  intro m u run done
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path r.main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro p hp
  obtain ⟨w,cur,_⟩ := (each p hp).2.2.2
  exact ⟨w,cur,rows.returning stop path each done p (by simpa using hp) w cur⟩

/-- A system instruction has its own decoder proof. In particular it need
not satisfy an ordinary instruction's form-wide non-raiser check. -/
theorem systemEntryRows {pc : BitVec 64}
    (run : SysRun E 1 s t) (atPC : At E pc s) (det : OpStep.CodeDet E.code)
    (op : SysOp) (mem : E.code pc op.word) :
    VisitRows E r.main k (EntrySite entry L a systemWord) 0 s t :=
  (entrySystemSites (r := r) run atPC det op mem).visitRows run

/-- Join the prologue, the inner call with scrub, and the epilogue including
the external RET. No restoration is required at the two internal boundaries. -/
theorem envelopeForms {u v : State}
    (front : VisitRows (imageEnv L a img) r.main k (EntrySite s L a systemWord) 0 s u)
    (body : Recorded plan (imageEnv L a img) (ctFullScope L a) n u v)
    (decode : PlanDispatch plan (imageEnv L a img) L a)
    (back : VisitRows (imageEnv L a img) r.main k (EntrySite s L a systemWord) 0 v t)
    (stop : t.regs._PC = (imageEnv L a img).ret)
    (facts : CoreFacts s.regs) (dis : CtSignDisjoint L a) (start : s.regs.PSTATE.BTYPE = 0#2) :
    ReturnForms r L a (imageEnv L a img) k s := by
  have middle : VisitRows (imageEnv L a img) r.main k (EntrySite s L a systemWord) 0 u v :=
    recordedEntryRows (r := r) body decode
  exact (returnSitesOfRows (r := r) ((front.append middle).append back) stop).systemForms facts dis start

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
