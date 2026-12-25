/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Config
public import CertiFFI.Card.Interrupt.Mirrors
public import CertiFFI.Card.Interrupt.Effect

/-! Recover the logical view of a changed byte even through a tagged
alias. Only the low-address tag mode must agree across the two runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

variable {P : VA → Prop} {k l : LinuxK} {s t r z : State} {p : RunStep}

theorem UpperBlocked.after (block : UpperBlocked s) (walk : WalkFrame s t) : UpperBlocked t :=
  fun v c cfg => block v c ((walk.cfg v).symm.trans cfg)

theorem Mirrors.mapping {n : Memory} (m : Mirrors P s r s.mem t.mem n)
    (pre : EntryY.AccessOK (TagClosed P) l s) (block : UpperBlocked s)
    (walk : WalkFrame s t) : Mapping P s t := by
  refine ⟨walk.read,walk.fetch,walk.write,fun _ _ _ tr => block.low tr,
    fun _ _ _ mp dev => walk.mapped mp dev,?_,?_,walk.tables pre.tables⟩
  · intro v a _ tr back
    by_cases eq : s.mem.get? a = t.mem.get? a
    · rwa [← eq]
    obtain ⟨_,_,_,_,_,_,_,val,_⟩ := m a ⟨v,block.low tr,tr⟩ eq
    rw [val]; rfl
  · intro w a _ tr diff
    obtain ⟨v,hv,_,write,_⟩ := m a ⟨w,block.low tr,tr⟩ diff
    exact readAlias block (pre.aliases v w a (.inl (closedOfP hv)) write (block.low tr) tr) write tr

theorem Mirrors.value (m : Mirrors P s r s.mem t.mem z.mem)
    (pre : Access P l s) (block : UpperBlocked s) (mode : TagMode s r)
    (other : WalkFrame r z) (post : Access P k z)
    {v : VA} {a : Nat} (hv : TagClosed P v) (tr : translated s v a)
    (diff : s.mem.get? a ≠ t.mem.get? a) : t.mem.get? a = content k z v := by
  obtain ⟨x,hx,_,write,q,b,wr,left,right⟩ := m a ⟨v,block.low tr,tr⟩ diff
  have alias := pre.alias x v a (closedOfP hx) write (block.low tr) tr
  have read := mode.readOther block alias write tr wr
  exact left.trans (right.symm.trans (post.backed v q hv
    (.inl ((other.read v).trans read))).symm)

theorem Mirrors.effect (m : Mirrors P s p.pre s.mem t.mem p.post.mem)
    (pre : EntryY.AccessOK (TagClosed P) l s) (block : UpperBlocked s) (mode : TagMode s p.pre)
    (walk : WalkFrame s t) (other : WalkFrame p.pre p.post) (post : Access P k p.post) :
    Effect P k p l s t := by
  have a := accessOfY pre
  have out := accessOfY ((m.mapping pre block walk).preserve pre)
  refine ⟨a,readFrameOfPA (Tables.sep pre.tables) (walk.tables pre.tables).sep
    (fun v _ => walk.read v),?_,fun _ _ hv tr diff => m.value a block mode other post hv tr diff,
    fun v q hv read _ => out.backed v q hv (.inl ((walk.read v).trans read)),?_⟩
  · intro w q lo tr diff
    obtain ⟨v,hv,_,write,_⟩ := m q ⟨w,lo,tr⟩ diff
    exact ⟨v,closedOfP hv,write⟩
  · intro v _ hi
    rw [block.none hi,(block.after walk).none hi]

theorem PairedBytes.commit (m : PairedBytes P p.pre s p.post.mem t.mem)
    (pre : EntryY.AccessOK (TagClosed P) l s) (ref : EntryY.AccessOK (TagClosed P) k p.pre)
    (block : UpperBlocked s) (upper : UpperBlocked p.pre) (mode : TagMode s p.pre)
    (walk : WalkFrame s t) (other : WalkFrame p.pre p.post)
    (start : OpenStart P k p l s) (regs : userRegs p.post = userRegs t) : Commit P k p l s t := by
  have post := accessOfY ((m.left.mapping ref upper other).preserve ref)
  have out := accessOfY ((m.right.mapping pre block walk).preserve pre)
  apply (m.right.effect pre block mode walk other post).commit start regs
  intro v hv diff
  have lo : v.getLsbD 55 = false := Bool.eq_false_iff.mpr fun hi =>
    diff ((upper.none hi).trans ((upper.after other).none hi).symm)
  obtain ⟨q,read,changed⟩ := readFrameOfPA (Tables.sep ref.tables)
    (other.tables ref.tables).sep (fun x _ => other.read x) v lo diff
  exact (m.left.value (accessOfY ref) upper mode.symm walk out hv (.inl read) changed).symm.trans
    (post.backed v q hv (.inl ((other.read v).trans read))).symm

end CertiFFI.Card.Interrupt
end
