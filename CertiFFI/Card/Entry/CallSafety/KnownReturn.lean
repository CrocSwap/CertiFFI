/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutEdge
public import CertiFFI.Card.Entry.CallSafety.LayoutOmit
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.RecordedScope
public import CertiFFI.Card.Entry.ReturnedAgreement
import OSWitness.Standard.V1CallLinuxDefs

/-! Calls that come back to a certified caller. `Stops` describes the callee up to
its RET by register values alone. `call` resumes the caller after the BL. The
public contract of the callee is used only for its model: hide the caller's next
instruction, so that the contract applies to the link address. Both runs then end
in the same state. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.KnownReturn
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open Versions (Effect)
open IsaWitness.Release.Export.KitMem (Untagged)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base childBase next : BitVec 64}
  {t child : Listing.Text} {width childWidth : Nat → Nat} {i k n size : Nat}
  {s u dst : State} {out : StateSnap} {b : BitVec 64} {Q : Vector (BitVec 64) 31 → Prop}

abbrev bytes (s : State) : Bytes := Translate.el0ReadByte? (seeReset s)

/-- A run of `n` instructions, stopped one step early, at the RET. SP is back at its
entry value. Bytes outside `[b, b + size)` are unchanged. -/
def Stops (plan : AccessPlan) (E : Env) (scope : VA → Prop) (n : Nat) (s : State)
    (b : BitVec 64) (size : Nat) (Q : Vector (BitVec 64) 31 → Prop) : Prop :=
  ∃ stop m u g V, Return.RetRow plan E stop ∧ m + 1 = n ∧ Run E m s u ∧
    Recorded plan E scope m s u ∧ At E stop u ∧
    atState s g s.regs.SP_EL0 none V u ∧ Effect (bytes s) V b size ∧ Q g

theorem Stops.at {c : BitVec 64} (h : Stops plan E scope n s b size Q) (eq : b = c) :
    Stops plan E scope n s c size Q := eq ▸ h

theorem Stops.widen {larger : VA → Prop} (h : Stops plan E scope n s b size Q)
    (sub : ∀ q, scope q → larger q) : Stops plan E larger n s b size Q := by
  obtain ⟨stop,m,u,g,V,ret,len,run,log,rest⟩ := h
  exact ⟨stop,m,u,g,V,ret,len,run,log.widen sub,rest⟩

/-- Take the RET to the external return address. -/
theorem Stops.finish (h : Stops plan E scope n s b size Q) (good : E.Safe)
    (det : CodeDet E.code) (low : E.ret.toNat < 2^55) (lr : ∀ g, Q g → g[30] = E.ret) :
    ∃ dst g V, Run E n s dst ∧ Recorded plan E scope n s dst ∧ dst.regs._PC = E.ret ∧
      atState s g s.regs.SP_EL0 none V dst ∧ Effect (bytes s) V b size ∧ Q g := by
  obtain ⟨stop,m,u,g,V,ret,len,run,log,cursor,snap,effect,post⟩ := h
  subst len
  have before : Return.Prefix E m stop s ⟨g,s.regs.SP_EL0,none,V⟩ u :=
    ⟨run.toSysRun,cursor,snap⟩
  obtain ⟨dst,_,pc,after,last,trace⟩ :=
    Return.terminal (scope := scope) good det ret before low (lr g post)
  exact ⟨dst,g,V,run.append last,log.append trace,pc,after,effect,post⟩

/-- A function stays placed when an address outside it is hidden. -/
theorem stopped (h : Layout.Placed plan E base t width)
    (away : Layout.outside base t next = true) :
    Layout.Placed plan (stopAt E next) base t width :=
  ⟨fun i hi => ⟨h.code i hi, Layout.outside_ne away i hi⟩, h.planAt, h.positive, h.valid⟩

/-- Permissions do not mention the code, so hiding an instruction keeps them. -/
theorem budget (h : ByteBudget E s b size) : ByteBudget (stopAt E next) s b size :=
  ⟨⟨h.alignBot,h.alignBits,h.normal,h.w16,h.low,h.inW⟩,h.byte⟩

/-- A contract that ends at the hidden address ends in the state of our own run. -/
theorem Stops.registers (h : Stops plan (stopAt E next) scope n s b size Q)
    (good : E.Safe) (det : CodeDet E.code) (low : next.toNat < 2^55)
    (lr : ∀ g, Q g → g[30] = next) (run : Run (stopAt E next) k s dst)
    (done : dst.regs._PC = next) : Q dst.regs.gpr := by
  obtain ⟨own,g,V,mine,_,pc,snap,_,post⟩ :=
    h.finish (stopAt_safe good next) (stopAt_det det next) low lr
  have same : own = dst :=
    (terminalAgreement (OSWitness.Standard.v1QuietK 0 0) mine run pc done).1
  rw [← same, snap.2.1]
  exact post

/-- What a callee knows at its entry. -/
structure Entry (E : Env) (target next : BitVec 64) (s : State) (out : StateSnap)
    (v : State) : Prop where
  cursor : At E target v
  walks : Walks (seeReset s) (seeReset v)
  sp : v.regs.SP_EL0 = out.sp
  link : v.regs.gpr[30] = next
  regs : ∀ j (hj : j < 31), j ≠ 30 → v.regs.gpr[j] = out.g[j]

/-- Run the BL, the callee and its RET. The caller continues in a new snapshot, whose
registers satisfy the callee's result and whose bytes differ only in the callee's stack. -/
theorem call (caller : Layout.Placed plan E base t width)
    (callee : Layout.Placed plan E childBase child childWidth) (live : 0 < child.count)
    (good : E.Safe) (det : CodeDet E.code)
    (ok : Layout.callOK base t i (childBase + child.entry) = true)
    (path : Run E k s u) (cursor : At E (Layout.pc base t i) u) (snap : atSnap s out u)
    {R : State → Vector (BitVec 64) 31 → Prop}
    (body : ∀ v, Entry E (Layout.pc childBase child 0) (Layout.pc base t i + 4#64) s out v →
      Stops plan E scope n v b size (R v))
    (lr : ∀ v g, R v g → g[30] = v.regs.gpr[30]) :
    ∃ v d w, Entry E (Layout.pc childBase child 0) (Layout.pc base t i + 4#64) s out v ∧
      R v w.g ∧ Run E (n+1) u d ∧ Recorded plan E scope (n+1) u d ∧
      At E (Layout.pc base t i + 4#64) d ∧ atSnap s w d ∧ w.sp = out.sp ∧
      Effect out.V w.V b size := by
  obtain ⟨row,fetch⟩ := Layout.checkedCall caller callee good ok live
  obtain ⟨v,ent⟩ := Return.enter (scope := scope) good det row ⟨path.toSysRun,cursor,snap⟩
  have first : childBase + child.entry = Layout.pc childBase child 0 := by simp [Layout.pc]
  have enter : Entry E (Layout.pc childBase child 0) (Layout.pc base t i + 4#64) s out v := by
    refine ⟨first ▸ ent.cursor,ent.snap.1,ent.snap.2.2.1,?_,?_⟩
    · rw [ent.snap.2.1]
      exact Return.link_lr _ _
    · intro j hj ne
      rw [ent.snap.2.1]
      exact Return.link_arg _ _ ⟨j,hj⟩ ne
  obtain ⟨stop,m,z,g,V,ret,len,run,log,atRet,last,effect,post⟩ := body v enter
  subst len
  obtain ⟨d,step,atNext,after,trace⟩ := Return.internal (scope := scope)
    (out := ⟨g,v.regs.SP_EL0,none,V⟩) good det ret fetch
    atRet last ((lr v g post).trans enter.link)
  classical
  refine ⟨v,d,⟨g,out.sp,none,fun q => if Untagged q then V q else out.V q⟩,enter,post,
    ?_,?_,atNext,?_,rfl,?_⟩
  · rw [Nat.add_comm (m+1) 1]
    exact ent.run.append (run.append step)
  · rw [Nat.add_comm (m+1) 1]
    exact ent.log.append (log.append trace)
  · refine ⟨ent.snap.1.trans after.1,after.2.1,after.2.2.1.trans enter.sp,trivial,?_⟩
    intro q plain
    rw [after.2.2.2.2 q plain]
    exact (ite_eq_left plain).symm
  · intro q far
    by_cases plain : Untagged q
    · change (if Untagged q then V q else out.V q) = out.V q
      rw [ite_eq_left plain, effect q far]
      exact ent.snap.2.2.2.2 q plain
    · exact ite_eq_right plain

/-! The callee's stack lies below the caller's live slots, in one allocation
`[b, b + n)`. The offset `16*j` is the bottom of the callee's part. -/
section Frames
variable {V U W : Bytes} {sp x : BitVec 64} {N j m : Nat}

theorem calleeBottom (h : sp = b + BitVec.ofNat 64 k) (eq : 16*j + m = k) :
    sp - BitVec.ofNat 64 m = b + BitVec.ofNat 64 (16*j) := by
  rw [h, ← eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem calleeGrant {v : State} (h : ByteBudget E s b N) (walks : Walks (seeReset s) (seeReset v))
    (sp' : v.regs.SP_EL0 = b + BitVec.ofNat 64 k) (eq : 16*j + m = k) (fit : k ≤ N) :
    ByteBudget E v (v.regs.SP_EL0 - BitVec.ofNat 64 m) m := by
  rw [calleeBottom sp' eq]
  exact (h.slice j m (by omega)).carry walks

/-- The callee's entry conditions on SP follow from those of the caller. -/
theorem calleeEntry (h : ByteBudget E s b N) (sp' : sp = b + BitVec.ofNat 64 k)
    (fit : k ≤ N) (lane : k % 16 = 0) (room : m ≤ k) :
    m ≤ sp.toNat ∧ sp.toNat ≤ 2^55 ∧ sp.toNat % 16 = 0 := by
  have low := h.low
  have bot := h.alignBot
  unfold Mem.Store.isAligned at bot
  rw [beq_iff_eq] at bot
  rw [sp', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : b.toNat + k < 2^64)]
  omega

/-- The callee may touch only its own part of the caller's allocation. -/
theorem calleeScope (eq : sp - BitVec.ofNat 64 m = b + BitVec.ofNat 64 (16*j)) (fit : 16*j + m ≤ N) :
    ∀ q, IsaWitness.Release.Export.KitMem.InFootX (sp - BitVec.ofNat 64 m) m q → IsaWitness.Release.Export.KitMem.InFootX b N q := by
  rw [eq]
  rintro q ⟨a,lt,at'⟩
  exact ⟨16*j + a, by omega, by rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]⟩

/-- A slot above the callee's stack survives the call. -/
theorem slot (h : Saved.Spill V (b + BitVec.ofNat 64 k) 8 x)
    (effect : Effect V U (b + BitVec.ofNat 64 (16*j)) m) (above : 16*j + m ≤ k)
    (small : k + 8 ≤ 2^55) : Saved.Spill U (b + BitVec.ofNat 64 k) 8 x := by
  apply h.carry
  intro a lt
  apply effect
  have eq : b + BitVec.ofNat 64 k + BitVec.ofNat 64 a - (b + BitVec.ofNat 64 (16*j)) =
      BitVec.ofNat 64 (k + a) - BitVec.ofNat 64 (16*j) := by
    rw [← BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm b,
      BitVec.add_sub_cancel]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Bytes outside the caller's allocation also survive the call. -/
theorem outside (old : Effect V U b N) (effect : Effect U W (b + BitVec.ofNat 64 (16*j)) m)
    (fit : 16*j + m ≤ N) : Effect V W b N := by
  intro q far
  refine (effect q ?_).trans (old q far)
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (q - b).isLt
  omega

end Frames
end CertiFFI.Card.Entry.CallSafety.KnownReturn
end
