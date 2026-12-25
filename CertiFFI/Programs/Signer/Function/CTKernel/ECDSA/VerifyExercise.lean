/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryPlacementWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyEntry

/-! Exercise the verifier at an actual cut of the shared signing path.
The path prefix and its caller snapshot come from the signing run. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open KernelLayout
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open Gen.CtEcdsaSignInnerBlocks
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

open OSWitness.Contract OSWitness.Deploy

/-- Preserve the particular cycle prefix provided by the replay, including its starting state. -/
def Prefix (E : Env) (main : Nat) (k : LinuxK) (s : State) (xs : List RunStep) (u : State) :=
  ∃ ks os, PathOf (Walk.cycleEdge main) k s xs ks os k u ∧ ∀ st ∈ xs, Within E st

variable {E : Env} {base : BitVec 64} {c : Call} {main : Nat} {k : LinuxK}
    {s u v : State} {xs : List RunStep} {n : Nat}

theorem Prefix.extend (p : Prefix E main k s xs u) (r : Run E n u v) :
    ∃ ys, ys.length = n ∧ Prefix E main k u ys v ∧ Prefix E main k s (xs ++ ys) v := by
  obtain ⟨_,_,front,ok⟩ := p
  obtain ⟨ys,_,_,back,len,inside⟩ := r.path main k
  obtain ⟨ks,os,both⟩ := Walk.Table.concat front back
  refine ⟨ys,len,⟨_,_,back,inside⟩,ks,os,both,?_⟩
  intro st mem
  exact (List.mem_append.mp mem).elim (ok st) (inside st)

/-- For a signing run ending at the return target, every uninterrupted execution from the same
entry that stays inside the signing region occurs at the start of that run. -/
theorem Prefix.align {all : List RunStep}
    (cut : Prefix E main k s xs u) (full : Prefix E main k s all v) (ret : v.regs._PC = E.ret) :
    ∃ rest, all = xs ++ rest ∧ Prefix E main k u rest v := by
  induction xs generalizing s all with
  | nil =>
    obtain ⟨_,_,front,_⟩ := cut
    cases front
    exact ⟨all,rfl,full⟩
  | cons a xs ih =>
    obtain ⟨_,_,front,within⟩ := cut
    obtain ⟨_,_,back,inside⟩ := full
    cases front with
    | cons pre step tail =>
      obtain ⟨_,an,ak,ae,rfl,ac,_⟩ := step
      cases back with
      | nil => exact False.elim ((within a (by simp)).1 (by rw [pre,ret]))
      | @cons _ _ _ _ _ b _ bs _ _ start next more =>
        obtain ⟨_,bn,bk,be,rfl,bc,_⟩ := next
        have same : a = b := by
          have eq := pre.trans start.symm
          rw [eq] at ac
          unfold SailCycleV42 at ac bc
          have post : a.post = b.post := by
            have e := ac.symm.trans bc
            injection e
          cases a
          cases b
          simp only at an ak ae bn bk be eq post
          simp only [an,ak,ae,bn,bk,be,eq,post]
        subst b
        obtain ⟨rest,h,p⟩ := ih
          ⟨_,_,tail,fun st mem => within st (List.mem_cons_of_mem _ mem)⟩
          ⟨_,_,more,fun st mem => inside st (List.mem_cons_of_mem _ mem)⟩
        exact ⟨rest,by rw [h]; rfl,p⟩

/-- The caller supplies the path to the BL and its argument invariant at that very endpoint. -/
structure AtVerify (E : Env) (base : BitVec 64) (c : Call) (main : Nat) (k : LinuxK)
    (xs : List RunStep) (u : State) (sig : Bytes 64) (t : StateSnap) : Prop where
  path : Prefix E main k c.s₀ xs u
  active : At E (pcAt base 113) u
  snapshot : atSnap c.s₀ t u
  args : VerifyArgs c sig t

/-- The prefix may also end at word 108, before the five argument-setup instructions. -/
theorem toVerify (im : Image E base) (a : Start E c)
    (p : Prefix E main k c.s₀ xs u) (active : At E (pcAt base 108) u)
    {t : StateSnap} (snap : atSnap c.s₀ t u) (stable : Stable c t)
    {b : Bytes 65} (buf : SHA.Buffer t.V (c.sp + 5#64) b) :
    ∃ ys z, AtVerify E base c main k (xs ++ ys) z (sig64Of65 b) (verifyArgs base t) := by
  obtain ⟨_,z,r,az,sz⟩ := block10 E im.good im.det c.s₀ base t.g t.sp t.fl t.V im.code
    ⟨trivial⟩ u active snap
  obtain ⟨ys,_,_,path⟩ := p.extend r
  exact ⟨ys,z,path,az,sz,verifyPre base a stable buf⟩

def Exercised (E : Env) (base : BitVec 64) (c : Call) (main : Nat) (k : LinuxK)
    (xs : List RunStep) (u : State) (sig : Bytes 64) (t : StateSnap) :=
  VerifyAccess E c.s₀ t ∧
    ∃ ys v out, 0 < ys.length ∧ Prefix E main k c.s₀ (xs ++ ys) v ∧
      Prefix E main k u ys v ∧
      Run E ys.length u v ∧ At E (pcAt base 114) v ∧
      atSnap c.s₀ out v ∧ VerifyPost c.es c.a sig t out ∧
      v.regs.gpr[0] = if c.es.verifyKeyOk c.a.sk c.a.msg sig then 1#64 else 0#64

theorem AtVerify.run {sig : Bytes 64} {t : StateSnap}
    (h : AtVerify E base c main k xs u sig t) (access : Permissions E c)
    (site : VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig t) :
    Exercised E base c main k xs u sig t := by
  obtain ⟨m,v,r,av,out,post,sv⟩ := site u h.active h.snapshot
  rw [show pcAt base 113 + 4#64 = pcAt base 114 by unfold pcAt; bv_omega] at av
  have pos : 0 < m := by
    by_cases hm : 0 < m
    · exact hm
    obtain ⟨steps,_,_,path,len,_⟩ := r.path main k
    have hnil : steps = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst steps
    cases path
    have eq := h.active.1.symm.trans av.1
    unfold pcAt at eq
    bv_omega
  obtain ⟨ys,len,segment,path⟩ := h.path.extend r
  exact ⟨access.verify h.args,ys,v,out,len.symm ▸ pos,path,segment,len.symm ▸ r,av,sv,post,by rw [sv.2.1,post.result]⟩

open Linked

/-- The signing path supplies this cut. In particular, a successful attempt cannot be
inferred merely from having reached the status test at word 36. -/
def ReachesSetup (a : CtSignArgs) (s : State) (es : EcdsaSpec) (ctx : Bytes 200)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) : Prop :=
  let E := imageEnv witnessLayout a witnessImage
  let c := (entryCall s es ctx sk msg nd).inner (envBase witnessLayout)
  ∃ n u t b, SysRun E n s u ∧ At E (pcAt (innerBase witnessLayout) 108) u ∧
    atSnap s t u ∧ Stable c t ∧ SHA.Buffer t.V (c.sp + 5#64) (b : Bytes 65)

/-- The complete returning path includes the verifier call on its actual arguments. -/
def ContainsVerify (a : CtSignArgs) (s : State) (es : EcdsaSpec) (ctx : Bytes 200)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) (r : LaunchRecord) (k : LinuxK)
    (all : List RunStep) (last : State) : Prop :=
  let env := imageEnv witnessLayout a witnessImage
  let c := (entryCall s es ctx sk msg nd).inner (envBase witnessLayout)
  let addr := innerBase witnessLayout
  ∃ xs u sig t, AtVerify env addr c r.main k xs u sig t ∧
    VerifyAccess env s t ∧ ∃ ys rest v out, 0 < ys.length ∧ all = xs ++ ys ++ rest ∧
      Prefix env r.main k s (xs ++ ys) v ∧ Prefix env r.main k u ys v ∧
      Prefix env r.main k v rest last ∧
      Run env ys.length u v ∧ At env (pcAt addr 114) v ∧
      atSnap s out v ∧ VerifyPost es c.a sig t out ∧
      v.regs.gpr[0] = if es.verifyKeyOk sk msg sig then 1#64 else 0#64

def Executed (a : CtSignArgs) (s : State) (es : EcdsaSpec) (ctx : Bytes 200)
    (sk msg : Bytes 32) (nd : Option (Bytes 32)) (r : LaunchRecord) (k : LinuxK) : Prop :=
  let env := imageEnv witnessLayout a witnessImage
  ∃ all last, Run env all.length s last ∧ last.regs._PC = a.ret ∧
    Prefix env r.main k s all last ∧ ContainsVerify a s es ctx sk msg nd r k all last

variable {hp : Secp.CoprimeP} {cl : Secp.Closed hp} {ha : Secp.Assoc hp}
    {a : CtSignArgs} {F : ArmFull.Feature → Bool}
    {sk msg : Bytes 32} {nd : Option (Bytes 32)} {r : LaunchRecord}

/-- Replay supplies the reached cut for this same key and digest. The result is allowed to be zero. -/
theorem exercise (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    {sig : Bytes 64} {t : StateSnap} :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let env := imageEnv witnessLayout a witnessImage
    AtVerify env (innerBase witnessLayout) c main k xs u sig t →
      Exercised env (innerBase witnessLayout) c main k xs u sig t := by
  intro c env cut
  exact cut.run (Envelope.permissions _ (x.start core.facts acc rfl))
    (entryVerifyCall hf hs ctx x core acc sig t cut.args)

theorem exerciseFromSetup (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    {b : Bytes 65} {t : StateSnap} :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let env := imageEnv witnessLayout a witnessImage
    let addr := innerBase witnessLayout
    Prefix env main k s xs u → At env (pcAt addr 108) u → atSnap s t u → Stable c t →
    SHA.Buffer t.V (c.sp + 5#64) b →
    ∃ ys z, AtVerify env addr c main k (xs ++ ys) z (sig64Of65 b) (verifyArgs addr t) ∧
      Exercised env addr c main k (xs ++ ys) z (sig64Of65 b) (verifyArgs addr t) := by
  intro c env addr p active snap stable buf
  obtain ⟨ys,z,cut⟩ := toVerify (entryE1 hs ctx x core acc).1.image
    (Envelope.innerStart _ (x.start core.facts acc rfl)) p active snap stable buf
  exact ⟨ys,z,cut,exercise hf hs ctx x core acc cut⟩

/-- At the main thread of this launch, the verifier segment belongs to the supplied returning
execution itself. Its remainder starts at the very state whose x0 is checked. -/
theorem exerciseOnPath (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    {sig : Bytes 64} {t : StateSnap} {all : List RunStep} {last : State} :
    let c := (entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)
    let env := imageEnv witnessLayout a witnessImage
    let addr := innerBase witnessLayout
    AtVerify env addr c r.main k xs u sig t →
    Prefix env r.main k s all last → last.regs._PC = a.ret →
    VerifyAccess env s t ∧ ∃ ys rest v out, 0 < ys.length ∧ all = xs ++ ys ++ rest ∧
      Prefix env r.main k s (xs ++ ys) v ∧ Prefix env r.main k u ys v ∧
      Prefix env r.main k v rest last ∧
      Run env ys.length u v ∧ At env (pcAt addr 114) v ∧
      atSnap s out v ∧ VerifyPost c.es c.a sig t out ∧
      v.regs.gpr[0] = if c.es.verifyKeyOk sk msg sig then 1#64 else 0#64 := by
  intro c env addr cut full ret
  obtain ⟨access,ys,v,out,pos,p,segment,run,active,snap,post,result⟩ := exercise hf hs ctx x core acc cut
  obtain ⟨rest,eq,tail⟩ := p.align full ret
  exact ⟨access,ys,rest,v,out,pos,eq,p,segment,tail,run,active,snap,post,result⟩

theorem onReturn (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (reach : ReachesSetup a s (Secp.spec hp cl ha hs) ctx sk msg nd)
    {all : List RunStep} {last : State}
    (full : Prefix (imageEnv witnessLayout a witnessImage) r.main k s all last)
    (ret : last.regs._PC = a.ret) :
    ContainsVerify a s (Secp.spec hp cl ha hs) ctx sk msg nd r k all last := by
  obtain ⟨_,u,t,b,run,active,snap,stable,buf⟩ := reach
  obtain ⟨xs,ks,os,path,_,each⟩ := run.path r.main k
  obtain ⟨_,_,cut⟩ := toVerify (entryE1 hs ctx x core acc).1.image
    (Envelope.innerStart _ (x.start core.facts acc rfl))
    (main := r.main) (k := k) (xs := xs) ⟨ks,os,path,each⟩ active snap stable buf
  exact ⟨_,_,_,_,cut,exerciseOnPath hf hs ctx x core acc cut full ret⟩

/-- Use the linked bodies to produce the full returning execution for this entry. -/
theorem returning (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (bodies : Bodies (imageEnv witnessLayout a witnessImage) (innerBase witnessLayout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout))) :
    ∃ n t, Run (imageEnv witnessLayout a witnessImage) n s t ∧ t.regs._PC = a.ret := by
  obtain ⟨inner,valid⟩ := entryE1 hs ctx x core acc
  have pr := witnessPlacement.program (c := entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd)
    x.system.disjoint inner
  have atPC := x.atEntry core.facts (witnessPlacement.text (a := a)) x.system.btype x.system.os.dataBacked
  have pc : witnessLayout.textBase + BitVec.ofNat 64 witnessLayout.envOff =
      Gen.CtEcdsaSignEnvelopeBlocks.pcAt (envBase witnessLayout) 0 := by
    simp [Gen.CtEcdsaSignEnvelopeBlocks.pcAt,envPlace]
  rw [pc] at atPC
  have low : s.regs.gpr[30].toNat < 2^55 := by rw [x.user.link]; exact a.ret_low
  obtain ⟨n,t,run,done,_⟩ :=
    Envelope.run pr (x.start core.facts acc rfl) valid bodies low s atPC (entrySnap_at s)
  exact ⟨n,t,run,done.trans x.user.link⟩

theorem execute (hf : Secp.FermatP) (hs : Secp.VerifyKeySound hp cl ha) (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s)
    (core : OnCore s) (acc : EntryY.AccessOK (ctFullScope witnessLayout a) k s)
    (bodies : Bodies (imageEnv witnessLayout a witnessImage) (innerBase witnessLayout)
      ((entryCall s (Secp.spec hp cl ha hs) ctx sk msg nd).inner (envBase witnessLayout)))
    (reach : ReachesSetup a s (Secp.spec hp cl ha hs) ctx sk msg nd) :
    Executed a s (Secp.spec hp cl ha hs) ctx sk msg nd r k := by
  obtain ⟨n,t,run,ret⟩ := returning hs ctx x core acc bodies
  obtain ⟨all,ks,os,path,len,each⟩ := run.path r.main k
  have p : Prefix (imageEnv witnessLayout a witnessImage) r.main k s all t :=
    ⟨ks,os,path,each⟩
  exact ⟨all,t,len.symm ▸ run,ret,p,onReturn hf hs ctx x core acc reach p ret⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
