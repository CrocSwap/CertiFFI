/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableScanWP
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TablePrologue
public import CertiFFI.Card.Walk.TimedPath
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 700000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open CtTableSelectBlocks CertiFFI.Programs.Signer.Function.CTKernel.EC
open CT0Recorded CT0Route CT0Plan CT0ScIsZero CT0Decode CtTableSelectRecorded
variable {i : Nat} {s t : State}

theorem reachScan (child : GroupProof) (key : Fin 2) (hi : i < 15) :
    ∃ t, Run env (15 + i * 86) (start key) t ∧ At env (pcAt base 15) t ∧ ScanInv i t := by
  have c := tableCode (c := context key) rfl
  have w := world (tablePlan (context key)) scope
  induction i with
  | zero =>
    obtain ⟨t,r,a,inv,_⟩ := blockSound0 w c.code c.put (ScanInv 0) _ (initial key)
      (prologue key (fun _ h => h))
    exact ⟨t,r,a,inv⟩
  | succ i ih =>
    obtain ⟨s,r,a,h⟩ := ih (by omega)
    have pre := oneScan (Q:=ScanInv (i+1)) child h (by omega) (fun _ b => b)
    rw [ite_eq_left hi] at pre
    obtain ⟨t,b,atT,inv,_⟩ := scanSound w c 15 (by decide) _ _ a pre
    refine ⟨t,?_,atT,inv⟩
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact r.append b

theorem compareAt (child : GroupProof) (key : Fin 2) (hi : i < 15)
    (tr : Trace (CT0Table.resume i + 3) (start key) t) :
    flagsMatch (some (CT0Table.cmp i)) t := by
  have c := tableCode (c := context key) rfl
  have w := world (tablePlan (context key)) scope
  obtain ⟨s,r,a,h⟩ := reachScan child key hi
  have prep : Sound env (tablePlan (context key)) scope 82 (pcAt base 15) (pcAt base 22) prepare :=
    (blockSound1 w c.code c.put).chain
      ((link w c.call (c.put 21 (by decide)) (by decide)).chain (groupSound w c.child c.resume))
  obtain ⟨u,b,z,inv,_⟩ := prep (ScanInv i) _ a (prepareWP child h hi (fun _ g => g))
  obtain ⟨v,d,_,fl,_⟩ := blockSound2 w c.code c.put (flagsMatch (some (CT0Table.cmp i))) _ z
    (updated inv (fun _ _ f => f))
  obtain ⟨xs,_,_,path,len,_⟩ := ((r.append b).append d).path 0 Shared.k
  have front := (pathPrefix path tr (Nat.le_of_eq len)).1
  rw [len] at front
  exact (CT0Table.unique front tr) ▸ fl

def entries (s : State) := ∃ key : Fin 2, s = start key

theorem sharedFlags (child : GroupProof) (hi : i < 15)
    (a : CT0KernelEnv.reached entries (CT0Table.resume i+3) s)
    (b : CT0KernelEnv.reached entries (CT0Table.resume i+3) t) : flags s.regs = flags t.regs := by
  obtain ⟨_,⟨key,rfl⟩,x⟩ := a
  obtain ⟨_,⟨other,rfl⟩,y⟩ := b
  obtain ⟨n,z,c,v⟩ := compareAt child key hi x
  obtain ⟨n',z',c',v'⟩ := compareAt child other hi y
  unfold flags
  rw [n,z,c,v,n',z',c',v']

/-- The actual generated branch label contains both redirected entries.
No caller has to postulate a common branch decision for those executions. -/
theorem fixedAtTest (child : GroupProof) (hi : i < 15)
    (a : CT0KernelEnv.reached entries (CT0Table.resume i+3) s) :
    Fixed (CtTableSelectRoute.labels.point (CT0KernelEnv.reached entries)
      (CT0Table.resume i+3) 25) s :=
  ⟨⟨s,a⟩,fun _ b => sharedFlags child hi a b⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
