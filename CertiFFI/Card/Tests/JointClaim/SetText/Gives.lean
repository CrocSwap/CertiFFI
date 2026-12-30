/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SetText.Example
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! On a request for one byte, `set_text` reaches `alloc` and a block fits at `0x100000050`.
`both` gives one library model in which `alloc` can return either NULL or that new block.
Neither theorem says that a real allocator gives a block here. -/
noncomputable section
namespace CertiFFI.Card.Tests.SetText.Gives
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

open Example (base first machine held loaded_ safe det entered link room_
  holder_given pool_given allowed_ apart_ only distinct available
  block_ fits Fits)

theorem ready {own : Own} (f : Fits own) :
    header.Ready allowed (fun _ _ => 112) (header.handed (handed (header.seen first) held))
      base (accessPlan base) machine first own () held := by
  refine ⟨⟨by decide, by decide⟩, loaded_, safe, det, entered, by decide, link,
    nofun, nofun, nofun, ?_, ?_,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]),
      ⟨holder_given, pool_given, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    allowed_, room_.aligned, fun _ => room_, apart_,
    by rw [handed_eq]; exact f.starts, ?_, ?_, by rw [handed_eq]; exact f.heap,
    only, nofun, distinct⟩
  · intro a mem nz
    apply available a mem _ nz
    rcases List.mem_cons.mp mem with rfl | h
    · exact nofun
    · cases List.mem_singleton.mp h; exact nofun
  · intro a mem no
    rcases List.mem_cons.mp mem with rfl | h
    · cases no
    · cases List.mem_singleton.mp h; cases no
  · rw [handed_eq]
    change AwayOr own 112 first (block held) (regions first)
    rw [block_]
    refine ⟨?_, fun a mem => .inl (f.away a mem)⟩
    intro a mem
    cases List.mem_singleton.mp mem
    exact f.away _ List.mem_cons_self
  · intro i hi
    rw [f.bytes_, f.errno]
    exact ⟨i, by omega, rfl⟩

/-- At instruction 10, `set_text` calls `alloc` asking for one byte and a block fits at `0x100000050`. -/
theorem gives : header.ExampleGives 0 models allowed (fun _ _ => 112) handed := by
  obtain ⟨own, f⟩ := fits
  let calm := own.calm own.comes
  have t := f.heap.tidy
  have heapCalm : HeapGiven calm machine (block held) :=
    ⟨⟨t.pos, t.one, t.out, t.apart⟩, f.heap.given, f.heap.once, f.heap.reach⟩
  have a : Facts machine first calm held :=
    ⟨f.facts.box, f.facts.ptr, f.facts.stack, f.facts.starts, heapCalm,
      f.facts.away, f.facts.apart, f.facts.nz, f.facts.get, f.facts.put⟩
  have nf : NoFar (accessPlan base) (calls base first calm) := by
    have nf0 := noFar f.facts (by decide) only f.ag f.ap
    intro g mem x
    rcases List.mem_cons.mp mem with rfl | h
    · exact nf0 _ List.mem_cons_self x
    · cases List.mem_singleton.mp h
      exact nf0 _ (List.mem_cons_of_mem _ List.mem_cons_self) x
  obtain ⟨u, _, cursor, snap, log⟩ := pathGet a loaded_ safe det first entered (startSnap first)
  have site' := siteGet (base := base) a loaded_
  obtain ⟨v, jump, walk, regs, height, mem⟩ :=
    Through.stepBlr safe det site'.code (f.ag (a.hasGet base)).1 site'.hrn site'.reg cursor snap
  let out := beforeGet (SetText.image base) first held
  have e : Through.Came machine (alloc.entry.start base first) (Steps.set_text.site (SetText.image base) 10) first out v :=
    ⟨jump.there, walk, regs, height, mem⟩
  have st : StaysFor calm.leaves first v := .ofWalks walk
  have passed := nf.passed (.start (s := first)) log
  have comes : Comes header.outside (calls base first calm) calm machine first alloc.entry .call
      (base + BitVec.ofNat 64 0x338) (alloc.entry.start base first) [] v :=
    ⟨u, passed, by rw [← at_get]; exact cursor, jump, st⟩
  have owed : Owed machine first alloc.entry .call (alloc.entry.start base first) 64 v :=
    ⟨jump.there, by change ∃ w, machine.code v.regs.gpr[30] w; rw [e.link]; exact site'.resume,
      by rw [height]; exact st.budget site'.stack fun q b => .inl (a.clear q (Library.lent_in (getFrame a _).sp b)),
      by rw [height]; exact site'.level⟩
  have due : (alloc.contract () header.caller base calm []).Owes 64 machine v :=
    owesGet (base := base) a (cameGet e).2
  have fit : Fitting machine (own.bytes []) own.errno v 0x100000050#64 ((Size.reg 1).of v) (.every 1) :=
    fitsAtGet f.facts f.space e
  exact ⟨base, accessPlan base, machine, first, own, (), held, ready f,
    alloc, (), .call, [], v, .reg 1, .every 1, 0x100000050#64,
    ⟨.here, a.hasGet base, ⟨0x338, List.mem_singleton_self _, comes⟩, owed, due⟩,
    (fun _ h => nomatch h), rfl, fit⟩

/-- The same call and library memory admit both a null return and a new block. -/
theorem both :
    ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (lib : Own)
      (hid : Hidden header.guard) (m : header.Held),
      header.Ready allowed (fun _ _ => 112) (header.handed (handed (header.seen s) m)) base plan E s lib hid m ∧
      (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet →
        a.Holds value header.caller base lib E s (header.code base :: header.reaches base)
          (header.fars base lib s) touch k) 0 header.assumed models) ∧
      ∃ a x how h v z al p, header.ComesTo models base E s lib 0 a x how h v ∧
        header.AsDescribed models base E lib h ∧ a.outside = .system (.gives z al) ∧
        (∃ t r, Returns a.outside E v t r lib h ∧ arg 64 t 0 = 0#64) ∧
        ∃ t r n, Returns a.outside E v t r lib h ∧ arg 64 t 0 = p ∧
          lib.New (⟨0, v, t, r⟩ :: h) (lib.bytes h) (lib.given h) t p (z.of v) n al := by
  have assumed : ∀ a ∈ header.assumed, Assumption.sound header a = true := by
    intro a mem
    rcases List.mem_cons.mp mem with rfl | h
    · decide +kernel
    · cases List.mem_singleton.mp h; decide +kernel
  obtain ⟨⟨fa, _⟩, ⟨fr, _⟩, rest⟩ := result.fair ()
  exact both_answers header 0 models allowed (fun _ _ => 112) handed
    assumed ⟨fa, fr, rest⟩ gives

end CertiFFI.Card.Tests.SetText.Gives
end
