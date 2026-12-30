import CertiFFI.Card.Tests.JointClaim.SetText.Finish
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

/-! We assume that alloc returns NULL or a fresh block of the requested size.
It changes only its own memory, never the pool pointers. We assume that release
belongs to the same allocator. Nobody has checked their code against this contract. -/
abbrev assumesGet (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  alloc.Holds () header.caller base own E s [code base] (calls base s own) (touch s m) 0
abbrev assumesPut (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  release.Holds user header.caller base own E s [code base] (calls base s own) (touch s m) 1
abbrev getContract (base : BitVec 64) (own : Own) := alloc.contract () header.caller base own []
abbrev putContract (base : BitVec 64) (own : Own) (h : History) := release.contract user header.caller base own h

theorem Facts.hasGet (a : Facts E s own m) (base : BitVec 64) : alloc.entry.start base s ≠ 0#64 :=
  (a.getEq base).symm ▸ a.get
theorem Facts.hasPut (a : Facts E s own m) (base : BitVec 64) : release.entry.start base s ≠ 0#64 :=
  (a.putEq base).symm ▸ a.put

theorem noFar (a : Facts E s own m) (low : base.toNat < 2^54)
    (only : OnlyThese plan [code base]) (ag : assumesGet base E s own m)
    (ap : assumesPut base E s own m) : NoFar plan (calls base s own) := by
  refine .of only (fun f mem => ?_) fun f mem => ?_
  · cases List.mem_singleton.mp mem
    change (Layout.pc (base + 0x310#64) SetText.listing 0).toNat + 4 * 29 ≤ 2^64
    rw [SignedCall.pc_shift, show Layout.pc 0x310#64 SetText.listing 0 = 0x310#64 from by decide +kernel,
      BitVec.toNat_add]
    change (base.toNat + 0x310) % 2^64 + 4 * 29 ≤ 2^64
    omega
  · rcases List.mem_cons.mp mem with e | e
    · subst f; exact (ag (a.hasGet base)).2.1 rfl
    · cases List.mem_singleton.mp e; exact (ap (a.hasPut base)).2.1 rfl

theorem nextPC (img : Image) (i : Nat) : site img i + 4#64 = site img (i+1) := by
  unfold site Layout.pc
  rw [BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]

theorem owesGet (a : Facts E s own m) (x1 : arg 64 v 1 = size s) :
    (getContract base own).Owes 64 E v :=
  ⟨⟨by change (arg 64 v 1).toNat ≠ 0; rw [x1]; exact (Nat.ne_of_gt a.pos), trivial⟩, trivial⟩

variable {k : Nat}
theorem owesPut (a : Facts E s own m) (g : Got img s m own v t k w)
    (e : Through.Came E (release.entry.start base s) (site img 17) t (beforePut img w m) u) :
    (putContract base own (getH v t)).Owes 64 E u := by
  refine ⟨⟨fun w mem => .inl (by rw [List.mem_singleton.mp mem]), nofun, _, finds base own (getH v t) E u, ?_, ?_⟩, ?_⟩
  · intro i j hi hj lt
    have : j < 1 := hj
    omega
  · intro _ area mem q inside mine
    cases (List.mem_singleton.mp mem : area = _)
    apply a.clear q _ (a.lib g.new q mine)
    apply Library.lent_in (putFrame a g).sp
    change bytes (below u 64) 64 q at inside
    rw [below, e.sp] at inside
    exact inside
  · change arg 64 u 1 = 0 ∨ own.Ours (getH v t) (arg 64 u 1)
    rw [(camePut a g e).2]
    exact a.now g.new

theorem putChanges : ∀ v q, (putContract base own h).Changes v q → own.bytes h q ∨ own.Taken h v release.outside q := by
  rintro _ _ ((⟨_, mine⟩ | ⟨_, _, _, b, mem, _⟩) | taken)
  · exact .inl mine
  · exact nomatch (show b ∈ ([] : List Memory.Area) from mem)
  · exact .inr taken

theorem successBranch (a : Facts E s own m) (r : RunFacts plan base E s own)
    (ap : assumesPut base E s own m) (g : Got (SetText.image base) s m own v t k w) :
    RestAt plan base E s own m t (getH v t) (site (SetText.image base) 11) w := by
  obtain ⟨there, _, assume⟩ := ap (a.hasPut base)
  refine HeapRest.path r.apart (pathPut a r.l r.good r.det g) ?_
  refine HeapRest.takes (k := 1) (f := release.far base own s) (ptr := .stored (.reg 1) 8)
    (r := 1) (p := old m) (c := putContract base own (getH v t)) r.good r.det
    (sitePut (base := base) a r.l g) there rfl rfl rfl rfl rfl
    (by rw [at_put]; exact List.mem_singleton_self _)
    (fun q l => a.clear q (Library.lent_in (putFrame a g).sp l)) (g.new.tidy a.heap.tidy)
    (a.lib g.new) (fun _ e => owesPut a g e) putChanges ?_ (fun _ e => (camePut a g e).2) (a.now g.new) ?_
  · intro u came owed due ch
    rw [at_put] at came
    have b := assume .call 0x354 (List.mem_singleton_self _) _ u came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro u y z e mem _ after stay
    rw [nextPC]
    exact okBranch a r g (camePut a g e).2 mem after stay

theorem program (a : Facts E s own m) (r : RunFacts plan base E s own)
    (ag : assumesGet base E s own m) (ap : assumesPut base E s own m) :
    RestAt plan base E s own m s [] (site (SetText.image base) 0) (initial s) := by
  obtain ⟨there, _, assume⟩ := ag (a.hasGet base)
  refine HeapRest.path r.apart (pathGet a r.l r.good r.det) ?_
  refine HeapRest.allocator (k := 0) (f := alloc.far base own s) (ptr := .stored (.reg 1) 0)
    (z := .reg 1) (al := .every 1) (zeros := false) (sz := (size s).toNat)
    (c := getContract base own) r.good r.det (siteGet (base := base) a r.l) there rfl rfl rfl rfl rfl
    (by rw [at_get]; exact List.mem_singleton_self _)
    (fun q l => a.clear q (Library.lent_in (getFrame a _).sp l)) a.heap.tidy a.starts.within
    (Says.IsWith.ofAssumption (a := alloc) () header.caller base own []) ?_
    (fun v e => ⟨congrArg BitVec.toNat (cameGet e).2, trivial⟩) (Nat.ne_of_gt a.pos) ?_ ?_
  · intro v came owed due ch
    rw [at_get] at came
    have b := assume .call 0x338 (List.mem_singleton_self _) _ v came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v t w e zero null _ after _
    rw [nextPC]
    exact nullBranch a r (cameGet e) zero null after
  · intro v t w k e reg new _ mem after _
    rw [nextPC]
    exact HeapRest.stays fun st =>
      successBranch (k := k) a r ap ⟨(cameGet e).1, (cameGet e).2, new, reg, mem, after, st⟩

theorem works (base : BitVec 64) (low : base.toNat < 2^54) :
    WorksJoint header models base allowed (fun _ _ => 112) none (exactly value) handed := by
  rw [handed_same]
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det here own hid m hs prem
  obtain ⟨_, each, _, given, permitted, lent, apart, lasting, away, heap, _⟩ := prem
  obtain ⟨_, _, _, _, _, blocks, _⟩ := given
  obtain ⟨heap, only⟩ := heap rfl
  have a : Facts E s own m := ⟨blocks.1, blocks.2.1, lent (by show 112 ≠ 0; decide), (lasting rfl).2,
    heap, awayOf (away rfl), apart, permitted.1, permitted.2.1, permitted.2.2⟩
  have ag : assumesGet base E s own m := each.1
  have ap : assumesPut base E s own m := each.2.1
  refine HeapRest.ends own (out := initial s) here (startSnap s) fun ret link => ?_
  exact program a ⟨loaded, good, det, noFar a low only ag ap, ret, link⟩ ag ap
end CertiFFI.Card.Tests.SetText
end
