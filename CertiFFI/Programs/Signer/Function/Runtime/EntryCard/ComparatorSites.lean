/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CycleRan
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.NonRaisers
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Progress
public import CertiFFI.Card.Interrupt.SpanAt

open IsaWitness.Release.Export.SveV1Closed (missingSysValid s3V2Top_Facts)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std.UserView.Abi (Image)
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (UserCycle)
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false
attribute [local instance] missingSysValid s3V2Top_Facts

open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open SvebM1b

open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk (cycleEdge)
set_option maxRecDepth 20000

/-- Only these four rows read data. The base registers are recovered
from the prefix, before any particular instruction form is applied. -/
def PairAt (P : VA → Prop) (i : Nat) (s : State) : Prop :=
  match i with
  | 0 => SpanAt P (s.regs.gpr[1] + 8) 16 8
  | 1 => SpanAt P (s.regs.gpr[0] + 8) 16 8
  | 12 => SpanAt P (s.regs.gpr[0] + 24) 16 8
  | 15 => SpanAt P (s.regs.gpr[1] + 24) 16 8
  | _ => True

open IsaWitness.Std.UserView Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model

def ComparatorSites (P : VA → Prop) (Config : LinuxK → State → Prop) (k : LinuxK) (entry : State) : Prop :=
  ∀ i, i < 35 → ∀ p : RunStep,
    (Translate.el0FetchPA? entry p.pre.regs._PC).isSome → Reference P p (words i) → PairAt P i p.pre →
    p.pre.regs.PSTATE.BTYPE = 0#2 →
    Register.BTypeNext.get (seeReset p.pre).regs = 0#2 →
    (∃ c acc f, IsaWitness.Release.Export.S3Rebuild.Start Rat Words.invNoLs64 p.pre c acc (words i) f) →
    (∃ a b d, CertiFFI.Card.Walk.Decoded (inv := Words.invNoLs64) p.pre p.post (words i) a b d ∧
      ((__DecodeA64 (real := Rat) a.regs._PC.toNat (words i) : SailM Unit) a = .ok () b →
        (∀ l : Loc, (∀ y ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, y.overlaps l = false) →
          Agree [l] b.regs p.post.regs) ∧ BttNotReset b.regs)) →
    (∀ v : VA, v.getLsbD 55 = false → userMem p.pre v = userMem p.post v) → Form P Config k p

variable {lb pa pb a b c d e f g h : VA} {img : Image} {s : State}
  {P : VA → Prop} {Config : LinuxK → State → Prop} {k : LinuxK} {main : Nat}

private theorem halves {q : VA} (al : q.toNat % 8 = 0) (lo : q.toNat + 40 ≤ 2^55)
    (mem : ∀ i < 32, P (q + 8 + BitVec.ofNat 64 i)) :
    SpanAt P (q + 8) 16 8 ∧ SpanAt P (q + 24) 16 8 := by
  have whole : SpanAt P (q + 8) 32 8 := by
    refine ⟨?_,?_,mem⟩ <;> bv_omega
  exact ⟨⟨by have := whole.low; omega,whole.aligned,fun i hi => mem i (by omega)⟩,
    whole.narrow 16 (by decide) (by rw [BitVec.add_assoc];rfl) (by bv_omega)⟩

theorem ComparatorSites.forms {entry : State} (sites : ComparatorSites P Config k entry)
    (atEntry : ∀ j < 140, (Translate.el0FetchPA? entry (img.start lb + BitVec.ofNat 64 j)).isSome)
    (pre : (Comparator.summary lb img pa pb a b c d e f g h).Pre s)
    (pc : s.regs._PC = img.start lb)
    (quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (alA : pa.toNat % 8 = 0) (alB : pb.toNat % 8 = 0)
    (covers : ∀ v, InFc (img.start lb) pa pb v → P v) :
    ComparatorForms main P Config k s := by
  have hyp := Comparator.hyp_of_pre (lb := lb) (img := img) (pa := pa) (pb := pb)
    (a0 := a) (a1 := b) (a2 := c) (a3 := d) (b0 := e) (b1 := f) (b2 := g) (b3 := h)
    pre pc quiet
  have ha := halves alA pre.1.boundA (fun i hi => covers _ (.inr ⟨i,hi,.inl rfl⟩))
  have hb := halves alB pre.1.boundB (fun i hi => covers _ (.inr ⟨i,hi,.inr rfl⟩))
  intro i hi p before step edge
  obtain ⟨pos,line,pend⟩ := Comparator.prefix_at hyp hi before
  have frame := Comparator.frame_step hi line step
  obtain ⟨c,acc,hyp,cs,wr,rs,fetched,_,_,rt,kept,user,⟨f,fetch⟩,_,_,next,_,bt⟩ := line.1.2
  have start : IsaWitness.Release.Export.S3Rebuild.Start Rat Words.invNoLs64 p.pre c acc (words i) f :=
    ⟨hyp,cs,wr,rs,rt,fetch,kept,user⟩
  obtain ⟨m,_,out,d,_,ran⟩ := CertiFFI.Card.Walk.ranOfCycle step fetched
  have nr := nonRaiserComparator hi
  refine sites i hi p (by rw [pos]; exact atEntry _ (by omega)) ?_ ?_ bt next ⟨c,acc,f,start⟩ ⟨m,out,d,ran.decoded nr hyp Words.invNoLs64_sub,
    fun ok => ?_⟩ (fun v lo => (frame.2.2.2 v lo).symm)
  · obtain ⟨_,_,_,_,_,cy,el,last⟩ := edge
    obtain ⟨code,_,_,_,_,_,back,low⟩ := line.2
    have al := pre.1.align
    refine ⟨cy,el,last,pend,?_,⟨_,_,_,_,codeWord_cb i hi,?_⟩,?_,?_,?_⟩
    · rw [pos,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · rw [pos]; exact code i hi
    · rw [pos]; exact back i hi
    · rw [pos,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · intro j hj
      exact covers _ (.inl ⟨4 * i + j,by omega,by rw [pos,BitVec.add_assoc,← BitVec.ofNat_add]⟩)
  · have gpr := line.1.1
    have x0 : (track s.regs.gpr).x0 = pa := pre.1.x0
    have x1 : (track s.regs.gpr).x1 = pb := pre.1.x1
    unfold PairAt
    split
    · rw [show p.pre.regs.gpr[1] = pb from (congrArg Rs.x1 gpr).trans x1]; exact hb.1
    · rw [show p.pre.regs.gpr[0] = pa from (congrArg Rs.x0 gpr).trans x0]; exact ha.1
    · rw [show p.pre.regs.gpr[0] = pa from (congrArg Rs.x0 gpr).trans x0]; exact ha.2
    · rw [show p.pre.regs.gpr[1] = pb from (congrArg Rs.x1 gpr).trans x1]; exact hb.2
    · trivial
  · rw [ran.same nr hyp Words.invNoLs64_sub] at ok
    exact ran.ended start edge.2.2.2.2.2.1 ok

theorem XL.coverageOfSites {r : LaunchRecord} {args : LArgs} (x : XL r args k s)
    (sites : ComparatorSites (SignerFootprint r) Config k s) :
    Coverage r.main (SignerFootprint r) Config k s args.ret := by
  apply x.coverage
  obtain ⟨a,b,pa,pb,ret⟩ := args
  obtain ⟨env,foot,left,right,al,_,entry,sys,res⟩ := x
  have lr : (track s.regs.gpr).x30 = ret := entry.x30
  subst lr
  have pc : s.regs._PC = ltbImg.start r.base :=
    (IsaWitness.Release.Export.SvebAbiView.abiView_pc s env.level).symm.trans entry.pc
  exact sites.forms (lb := r.base) (img := ltbImg) (pa := pa) (pb := pb)
    (a := a.w0.toBitVec) (b := a.w1.toBitVec) (c := a.w2.toBitVec) (d := a.w3.toBitVec)
    (e := b.w0.toBitVec) (f := b.w1.toBitVec) (g := b.w2.toBitVec) (h := b.w3.toBitVec)
    res.2 ⟨entry,sys,al⟩ pc env.pending left right foot

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
