/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableBlocks

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel Gen CtTableSelect CtTableSelectBlocks EC
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CT0Route CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

variable {c : Context} {E : Env} {P : State → Prop} {b : Public}

/-- The fourth load pair restores the public return address from the
stack. No other loaded value is shared between runs. -/
def ExitAccess (E : Env) (c : Context) (s : State) :=
  ∃ a b d e f g h i j k l m n o : BitVec 64,
    Block3Ok E s (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s)
      a b d e f g c.ret h i j k l m n o

theorem exitSegment (im : Image E c) (ret : E.code (c.pc listing 40) 0xd65f03c0#32)
    (back : ∃ w, E.code c.ret w) (exit : ∀ s, reached P 1305 s → ExitAccess E c s)
    (entry : ∀ s, reached P 1305 s → Region.At E (c.pc listing 26) s) :
    Segment E c P 1305 26 15 (fun j t => j = 4 → t.regs.gpr[30] = c.ret) := by
  refine ⟨entry,?_⟩
  intro s hs j pos bound
  have atS := entry s hs
  rw [addr _ _ (by decide)] at atS ret
  obtain ⟨a,b,d,e,f,g,h,i,x,k,l,m,n,o,ok⟩ := exit s hs
  have snap := atState_of_walk (Walks.refl (seeReset s))
  by_cases last : j = 15
  · subst j
    obtain ⟨w,hw⟩ := back
    have timed := block3Timed E im.good im.det s _ _ _ _ _ a b d e f g c.ret h i x k l m n o im.code ok
    have lr : (block3_out (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s)
        a b d e f g c.ret h i x k l m n o).g[30] = c.ret := by
      simp only [block3_out,b3_g_39,b3_g_37,b3_g_34,b3_g_32,b3_g_30]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      rw [getElem_setIfInBounds_eq _ (by decide)]
    obtain ⟨t,r,_,ht,_⟩ := CT0TimedLeaf.returnRun (a := s) (out := block3_out (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s) a b d e f g c.ret h i x k l m n o) im.good im.det timed ret hw lr atS snap
    exact ⟨t,r,ht,fun eq => False.elim ((by decide : (15 : Nat) ≠ 4) eq)⟩
  obtain ⟨t,r,_,ht,st⟩ := block3Prefix E im.good im.det s _ _ _ _ _ a b d e f g c.ret h i x k l m n o
    im.code ok j pos (by omega) s atS snap
  rw [addr _ _ (by omega)]
  refine ⟨t,r,ht,?_⟩
  rintro rfl
  simp only [block3State] at st
  rw [st.2.1]
  simp only [b3_g_30,getElem_setIfInBounds_eq]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
