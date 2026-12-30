import CertiFFI.Card.Tests.JointClaim.SetText.Wrong1.Paths
import CertiFFI.Card.Tests.JointClaim.SetText.Wrong2.Paths
import CertiFFI.Card.Tests.JointClaim.SetText.Narrow.Paths
import CertiFFI.Card.Tests.JointClaim.SetText.Example
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace CertiFFI.Card.Tests.SetText
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.set_text
set_option maxHeartbeats 1500000
open IsaWitness.Release.Export.Entry.CallSafety
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}

namespace Wrong
open Example (held first)
def custom (b : Blocks) (z := false) : Assumption :=
  { alloc with outside := .system b, says := .library (.allocator b z) }
def test (b : Blocks) (z := false) : Header :=
  { header with assumed := [custom b z, release] }

def otherFamily : Assumption :=
  { release with outside := .system (.gives (.reg 0)), says := .library .malloc }
def mixed : Header := { header with assumed := [alloc, otherFamily] }

theorem bothLocal : mixed.assumed.all (Assumption.sound mixed) = true := by decide +kernel
theorem twoFamilies : mixed.oneFamily = false := by decide +kernel
theorem mixedRejected : mixed.sound 112 = false := by decide +kernel
theorem takesRejected : (test (.takes 1)).sound 112 = false := by decide +kernel
theorem cRejected : (test (.gives (.reg 1))).sound 112 = false := by decide +kernel
theorem largeRejected : (test (.gives (.reg 1) (.every 32))).sound 112 = false := by decide +kernel
theorem regRejected : (test (.gives (.reg 8) (.every 1))).sound 112 = false := by decide +kernel
theorem widthRejected : (test (.gives (.reg 1 16) (.every 1))).sound 112 = false := by decide +kernel
theorem duplicateRejected : (test (.gives (.times 1 1) (.every 1))).sound 112 = false := by decide +kernel
theorem aliasRejected : (test (.moves 1 (.times 1 2) (.every 1))).sound 112 = false := by decide +kernel
theorem moveZeroRejected : (test (.moves 0 (.reg 1) (.every 1)) true).sound 112 = false := by decide +kernel
theorem moveAccepted : (test (.moves 0 (.reg 1) (.every 1))).sound 112 = true := by decide +kernel

abbrev regs (x y z : BitVec 64) :=
  (((Vector.replicate 31 (0#64)).setIfInBounds 0 x).setIfInBounds 1 y).setIfInBounds 2 z
abbrev sample (x y z : BitVec 64) : State :=
  @Platform.Linked.state ⟨Example.page,regs x y z,0x1000000d0,false,0#2⟩ Example.mapping 0x80000310#64

theorem overflow : ¬ (Size.times 1 2 32 32).fits (sample 0 65536 65536) := by
  change ¬ ((arg 32 (sample 0 65536 65536) 1).toNat * (arg 32 (sample 0 65536 65536) 2).toNat <
    2^(if 32 = 32 ∨ 32 = 32 then 32 else 64 : Nat))
  decide +kernel
theorem zeroRejected : ¬ (getContract base own).Owes 64 E (sample 42 0 0) :=
  fun due => due.1.1 (by decide +kernel : (Size.reg 1).of (sample 42 0 0) = 0)

/- The first call is at 0x338. A consistent x0 declaration passes the header.
The allocator then has one argument and a different size. -/
def wrongRegister := test (.gives (.reg 0) (.every 1))
theorem x0Sound : wrongRegister.sound 112 = true := by decide +kernel
theorem wrongAsk : ¬ (Known.allocator (.gives (.reg 0) (.every 1)) false).Asks v
    [some (pool.base s), some (size s)] := fun h => by cases h.1
theorem x0Size (e : Through.Came E (alloc.entry.start base first) (site img 10)
    first (beforeGet img first held) v) : (Size.reg 0).of v ≠ (size first).toNat := by
  rw [Size.reg64, (cameGet e).1, Example.pool_base, Example.size_]; decide

theorem outsideAreas {q : BitVec 64} (outside : q.toNat < 0x100000000 ∨ 0x1000000d0 ≤ q.toNat) :
    ¬ Memory.InAreas (regions first) q := by
  unfold regions
  rw [Example.below_, Example.holder_base, Example.pool_base]
  rintro ⟨a, mem, hit⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · have := Example.lies (a := 0x100000060) (n := 112) (by decide) hit; omega
  · have := Example.lies (a := 0x100000000) (n := 16) (by decide) hit; omega
  · have := Example.lies (a := 0x100000010) (n := 16) (by decide) hit; omega

theorem offScope {H : Header} {q : BitVec 64} (on_ : H.allocates = true)
    (outside : ¬ Memory.InAreas (regions first) q) (no : ¬ InBlocks (H.news h) q) :
    ¬ SpanAt (H.scope (regions first) (block held) h) q 1 1 := by
  intro span
  have hit := span.covers 0 (by decide)
  rw [BitVec.add_zero, Header.scope, on_] at hit
  rcases hit with ⟨b,_⟩ | ⟨b,mem,inside⟩
  · exact outside b
  rcases List.mem_append.mp mem with m | m
  · exact no ⟨b,m,inside⟩
  · exact block_empty held q ⟨b,(List.mem_filter.mp m).1,inside⟩

/- Wrong1, 0x344. The two copies leave the return pointer in x22. -/
def uncheckedAddress (i : Wrong1.Image) (w : StateSnap) :=
  let out := Wrong1.Steps.set_text.path1.after12 i w
  baseOf out.g out.sp 22 + BitVec.ofInt 64 0
theorem uncheckedEq (i : Wrong1.Image) (w : StateSnap) : uncheckedAddress i w = w.g[0] := by
  change ((w.g.setIfInBounds 22 _).setIfInBounds 0 _)[22] + 0#64 = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne,Vector.getElem_setIfInBounds_self,BitVec.add_zero]
  exact Transfer.copyX _ 0 22 (by decide)
theorem unchecked (i : Wrong1.Image) (null : resultPtr t = 0#64) (back : w.g[0] = resultPtr t) :
    ¬ SpanAt (touch first held (getH v t)) (uncheckedAddress i w) 1 1 := by
  rw [uncheckedEq,back,null]
  refine offScope (H := header) rfl (outsideAreas (by decide)) ?_
  have news : header.news (getH v t) = [] := by
    change (if resultPtr t = 0#64 then [] else [(resultPtr t,(arg 64 v 1).toNat)]) ++ [] = _
    rw [ite_eq_left null]; rfl
  rw [news]; rintro ⟨_,m,_⟩; cases m

/- Wrong2, 0x354. The load of the old text overwrites x0. -/
theorem poolArg (i : Wrong2.Image) (a b : BitVec 64) :
    (Wrong2.Steps.set_text.path2.out i w a b).g[1] = w.g[19] := by
  change (((w.g.setIfInBounds 20 _).setIfInBounds 1 _).setIfInBounds 0 _ |>.setIfInBounds 2 _)[1] = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne,Vector.getElem_setIfInBounds_self]
  rw [Transfer.copyX _ 19 1 (by decide)]
  change (w.g.setIfInBounds 20 _)[19] = _
  simp

theorem wrongRelease (a : Facts E s own m) (tidy : own.Tidy h) (poolIn : arg 64 u 1 = pool.base s) :
    ¬ (putContract base own h).Owes 64 E u := by
  intro due
  have b : arg 64 u 1 = 0 ∨ own.Ours h (arg 64 u 1) := due.2
  rw [poolIn] at b
  obtain ⟨j, given, whole⟩ := b.resolve_left a.ptr.some
  exact a.poolAway _ (heap_first _ (by decide)) (whole _ (heap_first _ (tidy.pos _ _ given).2))

theorem swapped (a : Facts E s own m) (tidy : own.Tidy h) (i : Wrong2.Image)
    (poolReg : w.g[19] = pool.base s)
    (ent : Through.Came E p (Wrong2.Steps.set_text.site i 17) t
       (Wrong2.Steps.set_text.path2.out i w (old m) (putPtr m)) u) :
    ¬ (putContract base own h).Owes 64 E u := by
  apply wrongRelease a tidy
  rw [arg_of u 1 (by decide),ent.reg 1 (by decide) (by decide),poolArg,poolReg]

/- Narrow, 0x34c. W1 has been zero extended while x20 retains all of n. -/
def small := test (.gives (.reg 1 32) (.every 1))
abbrev count := 0x100000001#64
abbrev ptr := 0x100000050#64
abbrev inSnap : StateSnap := ⟨(regs 0x100000000 0x100000010 count),0x1000000d0,none,fun _ => none⟩
abbrev outSnap : StateSnap := ⟨(regs ptr 0 0).setIfInBounds 20 count,0x1000000a0,none,fun _ => none⟩
def narrowAddress : BitVec 64 :=
  let out := Narrow.Steps.set_text.path2.after14 (Narrow.image 0) outSnap
  baseOf out.g out.sp 1 + BitVec.ofInt 64 (-1)
theorem smallSound : small.sound 112 = true := by decide +kernel
theorem copiedN :
    let out := Narrow.Steps.set_text.path0.out (Narrow.image 0) inSnap 0x80030000
    out.g[1] = 1#64 ∧ out.g[20] = count := by decide +kernel
theorem narrowAddr : narrowAddress = 0x200000050#64 := by decide +kernel
theorem lowerOnly : (Size.reg 1 32).of (sample 0 count 0) = 1 := by decide +kernel
theorem narrow (x1 : arg 32 v 1 = 1#32) (x0 : arg 64 t 0 = ptr) :
    ¬ SpanAt (small.scope (regions first) (block held) (getH v t)) narrowAddress 1 1 := by
  rw [narrowAddr]
  refine offScope (H := small) rfl (outsideAreas (by decide)) ?_
  have news : small.news (getH v t) = [(ptr,1)] := by
    change (if arg 64 t 0 = 0#64 then [] else [(arg 64 t 0, (arg 32 v 1).toNat)]) ++ [] = _
    rw [x0,x1]; rfl
  rw [news]
  rintro ⟨b,mem,j,hj,eq⟩
  cases List.mem_singleton.mp mem
  change j < 1 at hj
  cases Nat.lt_one_iff.mp hj
  exact absurd eq (by decide)

/- Alignment 1 permits this usable odd address. -/
abbrev oddPtr := 0x100000051#64
def tiny : Own := { Example.begin_ with
  bytes := fun _ _ => False, given := fun _ p n => p = oddPtr ∧ n = 1 }
theorem oddNew : tiny.New [] (bytes oddPtr 1) (fun _ _ => False) first oddPtr 1 1 (.every 1) := by
  have b := Example.budget.slice 5 16 (by decide)
  refine ⟨by decide, by decide, Nat.mod_one _, fun _ h => h, ?_, ?_, ?_,
    Example.readable (a := 0x100000051) (n := 1) (by decide) (by decide), ?_⟩
  · intro q h e
    have := Example.lies (a := 0x100000051) (n := 1) (by decide) h
    have := Example.lies (a := 0x100000040) (n := 4) (by decide) e
    omega
  · exact fun _ => ⟨False.elim,fun h => h.2 h.1⟩
  · exact fun _ _ => ⟨Or.inr, fun z => z.elim False.elim id⟩
  · intro j hj
    cases Nat.lt_one_iff.mp hj
    exact b.byte 1 (by decide)
theorem notEven : ¬ (∀ p : BitVec 64, tiny.New [] (bytes p 1) (fun _ _ => False) first p 1 1 (.every 1) →
    p.toNat % 2 = 0) := fun h => absurd (h _ oddNew) (by decide)

end Wrong
end CertiFFI.Card.Tests.SetText
end
