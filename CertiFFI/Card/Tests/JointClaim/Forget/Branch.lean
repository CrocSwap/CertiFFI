/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Frame

/-! Paths 4–7 share the instructions through the load of prev. Each pair of branch choices leads to the two patches in Unlink and to one of the call sites. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
variable {plan : AccessPlan} {E : Env} {s : State} {own : Own} {m : H.Held} {i j k : Nat}
  {t : StateSnap} {a b : BitVec 64} {V : Bytes}

variable {x y d : BitVec 64}
def preserved (s : State) (g : G) : Prop :=
  ∀ j (hj : j < 31), 19 ≤ j → j ≠ 29 → j ≠ 30 → g[j] = s.regs.gpr[j]

structure Ready (s : State) (m : H.Held) (k : Nat) (z : StateSnap) : Prop where
  sp : z.sp = frame s
  mem : z.V = edited s m k
  x0 : z.g[0] = ptr s k
  rest : preserved s z.g

structure Mid (s : State) (m : H.Held) (k : Nat) (z : StateSnap) : Prop where
  sp : z.sp = frame s
  mem : z.V = spill s
  x0 : z.g[0] = ptr s k
  x1 : z.g[1] = beforeK m k
  x2 : z.g[2] = afterK m k
  x4 : z.g[4] = ends.base s
  rest : preserved s z.g

abbrev offset9 := LoadStore.StpPre.offset ⟨1,126,30,31,29⟩
abbrev mid (t : StateSnap) (x y d : BitVec 64) := path4.after11 image t x y d
abbrev pre (t : StateSnap) (x y : BitVec 64) := path4.after10 image t x y
abbrev at9 (t : StateSnap) (x y : BitVec 64) := path4.after8 image t x y

theorem preRegs (t : StateSnap) (x y : BitVec 64) :
    ∃ v, (pre t x y).g = (iterG t x y).setIfInBounds 29 v := by
  have e : (path4.after9 image t x y).g = (at9 t x y).g := by
    rw [path4.after9,ByteAccess.savePair]
  dsimp only [pre,path4.after10]
  rw [e,show (at9 t x y).g = iterG t x y from bodyG ..]
  exact ⟨_,rfl⟩

theorem preBase (t : StateSnap) (x y : BitVec 64) :
    baseOf (pre t x y).g (pre t x y).sp 0 = t.g[2] := by
  obtain ⟨v,e⟩ := preRegs t x y
  change (pre t x y).g[0] = _
  rw [e]; simp [iterG]

theorem preMem (t : StateSnap) (x y : BitVec 64) :
    (pre t x y).V = put t.V (t.sp + offset9) 16 (pair (at9 t x y).g[29] (at9 t x y).g[30]) := by
  rw [pre,path4.after10,path4.after9,ByteAccess.savePair]
  rfl

theorem Inv.preMemEq (r : Inv s m k t) (x y : BitVec 64) :
    (pre t x y).V = spill s := by
  rw [preMem,show (at9 t x y).g = iterG t x y from bodyG ..,
      r.mem,r.sp, show s.regs.SP_EL0 + offset9 = frame s from frame_off s,
      (r.keep x y) 29 (by decide) (by decide),(r.keep x y) 30 (by decide) (by decide)]

theorem Inv.midEq (r : Inv s m k t) (y : BitVec 64) :
    Mid s m k (mid t (afterK m k) y (beforeK m k)) := by
  let x := afterK m k
  let d := beforeK m k
  obtain ⟨v,hv⟩ := preRegs t x y
  have e : (mid t x y d).g = (pre t x y).g.setIfInBounds 1 d := by rfl
  rw [hv] at e
  refine ⟨?_,r.preMemEq x y,?_,?_,?_,?_,?_⟩
  · change t.sp + offset9 = _
    rw [r.sp]; exact frame_off s
  all_goals rw [e]
  · simpa [iterG] using r.x2
  · simp [d]
  · simp [iterG,x]
  · simpa [iterG] using r.x4
  · intro j hj ge ne _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega),Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact r.keep x y j hj (by omega)

abbrev addrR (z : StateSnap) (n : BitVec 5) (off : Int) := baseOf z.g z.sp n + BitVec.ofInt 64 off
structure PrefixOK (E : Env) (s : State) (m : H.Held) (t : StateSnap) (x y d : BitVec 64) : Prop where
  span6 : SpanAt (scope s m []) (addrR (path2.after5 image t) 2 8) 16 8
  perm6 : ReadOK s (path2.after5 image t).V (addrR (path2.after5 image t) 2 8) 16 (pair x y)
  test : ∃ fl, (path2.after7 image t x y).fl = some fl ∧ condHolds 1 fl = false
  span9 : SpanAt (scope s m []) ((at9 t x y).sp + offset9) 16 16
  stk : stackOK (at9 t x y).sp 31
  perm9 : WriteNormalOK E s ((at9 t x y).sp + offset9) 16
  span11 : SpanAt (scope s m []) (addrR (pre t x y) 0 0) 8 8
  perm11 : ReadOK s (pre t x y).V (addrR (pre t x y) 0 0) 8 d

theorem prefixOK (c : Facts E s own m) (r : Inv s m k t) (eq : ((nodes m)[k]'r.lt).data = key s) :
    PrefixOK E s m t (afterK m k) (key s) (beforeK m k) := by
  have h := r.load c
  rw [← c.succ r.lt,eq] at h
  have e : (at9 t (afterK m k) (key s)).sp = s.regs.SP_EL0 := r.sp
  have p : addrR (pre t (afterK m k) (key s)) 0 0 = ptr s k + 0#64 := by
    rw [addrR,preBase,r.x2]; rfl
  refine ⟨h.1,h.2,?_,?_,?_,?_,?_,?_⟩
  · have z : decide (key s ≠ t.g[1]) = false := decide_eq_false (fun h => h r.x1.symm)
    exact z ▸ guard8 t (afterK m k) (key s)
  · rw [e,show s.regs.SP_EL0 + offset9 = frame s from frame_off s]; exact c.spillPerm.1
  · rw [e]; exact c.spillPerm.2.1
  · rw [e,show s.regs.SP_EL0 + offset9 = frame s from frame_off s]; exact c.spillPerm.2.2
  · rw [p]; exact (c.readPrev r.lt).1
  · rw [p,r.preMemEq]; exact (c.readPrev r.lt).2

theorem Facts.prevZero (c : Facts E s own m) (hk : k < (nodes m).length) :
    beforeK m k = 0#64 ↔ k = 0 := by
  rw [c.prev hk]
  by_cases z : k = 0
  · rw [ite_eq_left z]; exact iff_of_true rfl z
  · rw [ite_eq_right z]; exact iff_of_false (c.list.ends.1 _ (by omega)) z

theorem Facts.nextZero (c : Facts E s own m) (hk : k < (nodes m).length) :
    afterK m k = 0#64 ↔ k+1 = (nodes m).length := by
  rw [c.succ hk]
  constructor
  · intro z; have l : ¬ k+1 < (nodes m).length := fun h => c.list.ends.1 _ h z
    omega
  · intro z; rw [z]; exact c.list.ends.2


variable {z : StateSnap}
abbrev a22 (z : StateSnap) := addrR z 4 0
abbrev a13 (z : StateSnap) := addrR z 1 8
abbrev a24 (z : StateSnap) := addrR z 4 8
abbrev a15 (z : StateSnap) := addrR z 2 0

theorem Mid.f0 (h : Mid s m k z) (e : k = 0) : a22 z = fw s m k := by
  change z.g[4] + 0#64 = _
  rw [h.x4,fw,ite_eq_left e]
theorem Mid.f1 (h : Mid s m k z) (e : k ≠ 0) : a13 z = fw s m k := by
  change z.g[1] + 8#64 = _
  rw [h.x1,fw,ite_eq_right e]
theorem Mid.b0 (h : Mid s m k z) (e : k+1 = (nodes m).length) : a24 z = bw s m k := by
  change z.g[4] + 8#64 = _
  rw [h.x4,bw,ite_eq_left e]
theorem Mid.b1 (h : Mid s m k z) (e : k+1 ≠ (nodes m).length) : a15 z = bw s m k := by
  change z.g[2] + 0#64 = _
  rw [h.x2,bw,ite_eq_right e]

theorem Mid.ready (h : Mid s m k z) {u : StateSnap}
    (g : u.g = z.g) (sp : u.sp = z.sp)
    (f : a = fw s m k) (b' : b = bw s m k)
    (mem : u.V = put (put z.V a 8 z.g[2]) b 8 z.g[1]) : Ready s m k u := by
  refine ⟨sp.trans h.sp,?_,by rw [g,h.x0],g.symm ▸ h.rest⟩
  rw [mem,h.mem,h.x1,h.x2,f,b']

def MayWrite (E : Env) (s : State) (m : H.Held) (p : BitVec 64) :=
  SpanAt (scope s m []) p 8 8 ∧ WriteNormalOK E s p 8

theorem Facts.fwOK (c : Facts E s own m) (hk : k < (nodes m).length) (e : a = fw s m k) :
    MayWrite E s m a := e.symm ▸ (c.forward hk).2
theorem Facts.bwOK (c : Facts E s own m) (hk : k < (nodes m).length) (e : a = bw s m k) :
    MayWrite E s m a := e.symm ▸ (c.backward hk).2

theorem Mid.test1 (h : Mid s m k z) (c : Facts E s own m) (hk : k < (nodes m).length) :
    cbzIsZero 1 1 z.g = decide (k = 0) := by
  change (z.g[1] == 0#64) = _
  rw [h.x1]
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_iff]; exact c.prevZero hk
theorem Mid.test2 (h : Mid s m k z) (c : Facts E s own m) (hk : k < (nodes m).length) :
    cbzIsZero 1 2 z.g = decide (k+1 = (nodes m).length) := by
  rw [cbz2,h.x2]
  apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq,decide_eq_true_iff]; exact c.nextZero hk

def ToCall (plan : AccessPlan) (E : Env) (s : State) (m : H.Held) (k : Nat) (t : StateSnap) :=
  ∃ pc u, (pc = 16 ∨ pc = 25) ∧ Ready s m k u ∧
    RecordedContractN plan E (scope s m []) 11 (site image 5) (site image pc) (atSnap s t) (atSnap s u)

theorem branch4 (c : Context plan E s own m) (hk : k < (nodes m).length)
    (p : PrefixOK E s m t x y d) (h : Mid s m k (mid t x y d))
    (e : k = 0) (l : k+1 ≠ (nodes m).length) :
    ToCall plan E s m k t := by
  have u := c.toFacts.fwOK hk (h.f0 e)
  have v := c.toFacts.bwOK hk (h.b1 l)
  have z1 : cbzIsZero 1 1 (mid t x y d).g = true := by
    rw [h.test1 c.toFacts hk,decide_eq_true e]
  have z2 : (!cbzIsZero 1 2 (mid t x y d).g) = true := by
    rw [h.test2 c.toFacts hk,decide_eq_false l]
    rfl
  have r := path4.body c.placed c.good c.det s (scope s m []) t x y d
    p.span6 p.perm6 p.test p.span9 p.stk p.perm9 p.span11 p.perm11 z1 u.1 u.2 z2 v.1 v.2
  refine ⟨16,path4.out image t x y d,.inl rfl,?_,r⟩
  exact h.ready rfl rfl (h.f0 e) (h.b1 l) rfl

theorem branch5 (c : Context plan E s own m) (hk : k < (nodes m).length)
    (p : PrefixOK E s m t x y d) (h : Mid s m k (mid t x y d))
    (e : k = 0) (l : k+1 = (nodes m).length) :
    ToCall plan E s m k t := by
  have u := c.toFacts.fwOK hk (h.f0 e)
  have v := c.toFacts.bwOK hk (h.b0 l)
  have z1 : cbzIsZero 1 1 (mid t x y d).g = true := by
    rw [h.test1 c.toFacts hk,decide_eq_true e]
  have z2 : (!cbzIsZero 1 2 (mid t x y d).g) = false := by
    rw [h.test2 c.toFacts hk,decide_eq_true l]
    rfl
  have r := path5.body c.placed c.good c.det s (scope s m []) t x y d
    p.span6 p.perm6 p.test p.span9 p.stk p.perm9 p.span11 p.perm11 z1 u.1 u.2 z2 v.1 v.2
  refine ⟨25,path5.out image t x y d,.inr rfl,?_,r⟩
  exact h.ready rfl rfl (h.f0 e) (h.b0 l) rfl

theorem branch6 (c : Context plan E s own m) (hk : k < (nodes m).length)
    (p : PrefixOK E s m t x y d) (h : Mid s m k (mid t x y d))
    (e : k ≠ 0) (l : k+1 = (nodes m).length) :
    ToCall plan E s m k t := by
  have u := c.toFacts.fwOK hk (h.f1 e)
  have v := c.toFacts.bwOK hk (h.b0 l)
  have z1 : cbzIsZero 1 1 (mid t x y d).g = false := by
    rw [h.test1 c.toFacts hk,decide_eq_false e]
  have z2 : cbzIsZero 1 2 (mid t x y d).g = true := by
    rw [h.test2 c.toFacts hk,decide_eq_true l]

  have r := path6.body c.placed c.good c.det s (scope s m []) t x y d
    p.span6 p.perm6 p.test p.span9 p.stk p.perm9 p.span11 p.perm11 z1 u.1 u.2 z2 v.1 v.2
  refine ⟨25,path6.out image t x y d,.inr rfl,?_,r⟩
  exact h.ready rfl rfl (h.f1 e) (h.b0 l) rfl

theorem branch7 (c : Context plan E s own m) (hk : k < (nodes m).length)
    (p : PrefixOK E s m t x y d) (h : Mid s m k (mid t x y d))
    (e : k ≠ 0) (l : k+1 ≠ (nodes m).length) :
    ToCall plan E s m k t := by
  have u := c.toFacts.fwOK hk (h.f1 e)
  have v := c.toFacts.bwOK hk (h.b1 l)
  have z1 : cbzIsZero 1 1 (mid t x y d).g = false := by
    rw [h.test1 c.toFacts hk,decide_eq_false e]
  have z2 : cbzIsZero 1 2 (mid t x y d).g = false := by
    rw [h.test2 c.toFacts hk,decide_eq_false l]

  have r := path7.body c.placed c.good c.det s (scope s m []) t x y d
    p.span6 p.perm6 p.test p.span9 p.stk p.perm9 p.span11 p.perm11 z1 u.1 u.2 z2 v.1 v.2
  refine ⟨16,path7.out image t x y d,.inl rfl,?_,r⟩
  exact h.ready rfl rfl (h.f1 e) (h.b1 l) rfl

theorem toCall (c : Context plan E s own m) (r : Inv s m k t) (eq : ((nodes m)[k]'r.lt).data = key s) :
    ToCall plan E s m k t := by
  have p := prefixOK c.toFacts r eq
  have h := r.midEq (key s)
  by_cases e : k = 0
  · by_cases l : k+1 = (nodes m).length
    · exact branch5 c r.lt p h e l
    · exact branch4 c r.lt p h e l
  · by_cases l : k+1 = (nodes m).length
    · exact branch6 c r.lt p h e l
    · exact branch7 c r.lt p h e l
