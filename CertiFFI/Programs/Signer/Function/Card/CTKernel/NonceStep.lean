/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedCandidate

/-! A Next invocation from the inner BL through return. The single CycleObs
slot records the BL cycle of the uninterrupted Sail path. This is a model
observation and makes no deployment or hardware adequacy claim. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open Gen.CtEcdsaSignInnerBlocks
set_option autoImplicit false
set_option maxRecDepth 20000

def observe (main : Nat) (st : _root_.OSWitness.Machine.RunStep) : CycleObs :=
  let s := st.pre
  let u := st.post
  let log := u.events.toList.drop s.events.size
  let bs := Thread.bytesOfLog Thread.armCls log s.mem 0 0
  ⟨⟨log,s.mem,fun i => bs[i].val,st.n = main ∧ st.kind = .cycle ∧ st.env = false⟩,s,u⟩

def observed (r : LaunchRecord) (E : Env) (k : LinuxK) (s t : State)
    (n : Nat) (o : CycleObs) : Prop :=
  ∃ st xs ks os, PathOf (Walk.cycleEdge r.main) k s (st :: xs) ks os k t ∧
    (st :: xs).length = n ∧ (∀ z ∈ st :: xs, Within E z) ∧ o = observe r.main st

variable {a : CtSignArgs} {r : LaunchRecord} {s t : State} {k : LinuxK}
  {n : Nat} {E : Env} {pc : BitVec 64}

theorem log {o : CycleObs} (h : observed r E k s t n o) :
    o.trace.mem = s.mem ∧
    o.trace.log = newEvents (resetSeeV42 s) (machineTop Rat (resetSeeV42 s)) := by
  obtain ⟨st,xs,ks,os,path,_,_,rfl⟩ := h
  cases path with
  | cons pre edge _ =>
    have run : SailCycleV42 Rat st.pre st.post := edge.2.2.2.2.2.1
    unfold SailCycleV42 at run
    rw [← pre,run]
    exact ⟨rfl,rfl⟩

theorem cycle {o : CycleObs} (h : observed r E k s t n o) :
    o.pre = s ∧ SailCycleV42 Rat s o.post ∧ ReadsLatest o := by
  obtain ⟨st,xs,ks,os,path,_,_,rfl⟩ := h
  cases path with
  | cons pre edge _ =>
    obtain ⟨_,main,kind,user,_,run,_⟩ := edge
    exact ⟨pre,pre ▸ run,⟨main,kind,user⟩,fun _ _ => rfl⟩

theorem observation (run : Run E n s t) (enter : At E pc s) (leave : At E (pc + 4#64) t) :
    ∃ o, observed r E k s t n o := by
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path r.main k
  cases xs with
  | nil =>
    cases path
    have bad := enter.1.symm.trans leave.1
    bv_omega
  | cons st rest => exact ⟨_,st,rest,ks,os,path,len,each,rfl⟩

theorem unique {m : Nat} {v : Walk.Bytes} {p : BitVec 64} {x y : Bytes m}
    (hx : SHA.Buffer v p x) (hy : SHA.Buffer v p y) : x = y := by
  apply KernelLayout.bytes_ext
  intro i
  exact UInt8.toBitVec_inj.mp (Option.some.inj ((hx i).symm.trans (hy i)))

abbrev env (a : CtSignArgs) := imageEnv witnessLayout a witnessImage
abbrev callPC := pcAt (innerBase witnessLayout) 30

/-- The observation uses the actual environment and BL site of this layout. -/
def stepAt (L : CtKernelLayout) (E : Env) (r : LaunchRecord) (a : CtSignArgs)
    (st : Rfc6979State)
    (x y : LinuxK × State) (out : Bytes 32 × Rfc6979State) (o : CycleObs) : Prop :=
  ∃ (c : SHA.Next.Call) (pre post : StateSnap) (base : BitVec 64) (imm : BitVec 26) (n : Nat),
    CtSignDisjoint L a ∧ x.1 = y.1 ∧
    SHA.Next.Image E base ∧
    E.code (Gen.CtRfc6979NextBlocks.pcAt base 44) (Gen.CtRfc6979Next.words 44) ∧
    Link E (pcAt (innerBase L) 30) (Gen.CtRfc6979NextBlocks.pcAt base 0) imm ∧
    c.init = linked (pcAt (innerBase L) 30) pre ∧ c.state = st ∧ SHA.Next.Requirements E base c ∧
    At E (pcAt (innerBase L) 30) x.2 ∧ x.2.regs.PSTATE.BTYPE = 0#2 ∧ atSnap c.s₀ pre x.2 ∧ Run E n x.2 y.2 ∧
    observed r E x.1 x.2 y.2 n o ∧ At E ((pcAt (innerBase L) 30) + 4#64) y.2 ∧
    atSnap c.s₀ post y.2 ∧ SHA.Next.Post c post ∧
    SHA.Buffer post.V c.dst out.1 ∧ SHA.Buffer post.V c.src (Drbg.pack out.2)

def nextAt (L : CtKernelLayout) (E : Env) (r : LaunchRecord) (a : CtSignArgs)
    (w : E.writes = ctWriteScope a) :
    Rfc6979NextContract (LinuxK × State) CycleObs (ctSignFrame r L a) Drbg.model where
  step := stepAt L E r a
  frameKept := by
    rintro _ ⟨k,s⟩ ⟨l,t⟩ _ _ ⟨_,_,_,_,_,_,dis,eq,_,_,_,_,_,_,_,_,_,run,_⟩
    change k = l at eq
    subst l
    exact runFrame dis w run
  sound := by
    rintro st x y out o ⟨c,_,_,_,_,_,_,_,_,_,_,_,eq,_,_,_,_,_,_,_,_,post,data,state⟩
    subst st
    exact Prod.ext (unique data post.data) (Drbg.pack_injective (unique state post.state))

/-- The only image-dependent argument of the nonce contract is the
environment. Its write scope is fixed by the arguments. -/
def indexedAt (L : CtKernelLayout) (a : CtSignArgs) (img : CtKernelImage) (r : LaunchRecord) :=
  Drbg.indexed (nextAt L (imageEnv L a img) r a rfl)

theorem indexedAt_congr (L : CtKernelLayout) (a : CtSignArgs) {img img' : CtKernelImage}
    (r : LaunchRecord) (h : imageEnv L a img = imageEnv L a img') :
    indexedAt L a img r = indexedAt L a img' r := by
  have same : ∀ (E E' : Env) (w : E.writes = ctWriteScope a) (w' : E'.writes = ctWriteScope a),
      E = E' → nextAt L E r a w = nextAt L E' r a w' := by
    rintro E _ w w' rfl
    rfl
  unfold indexedAt
  rw [same (imageEnv L a img) (imageEnv L a img') rfl rfl h]

def step (r : LaunchRecord) (a : CtSignArgs) := stepAt witnessLayout (env a) r a
def next (r : LaunchRecord) (a : CtSignArgs) := nextAt witnessLayout (env a) r a rfl
def indexed (r : LaunchRecord) (a : CtSignArgs) := Drbg.indexed (next r a)

/-- The same contract for a program at the load address given by `Load`. `indexed` is the one of the example machine. -/
def indexedLoad [Load] (r : LaunchRecord) (a : CtSignArgs) :=
  Drbg.indexed (nextAt Load.layout (imageEnv Load.layout a witnessImage) r a rfl)

theorem indexedLoad_signed (r : LaunchRecord) (a : CtSignArgs) : @indexedLoad Load.signed r a = indexed r a := rfl

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
end
