/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointQuietVariable
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Tests.JointClaim.Hook.Paths
import CertiFFI.Card.Tests.JointClaim.Hook.Code

/-! The assumed function is the pointer read from hook at entry.
Its answer depends on w0 at the call. The two arguments agree by regs_before. -/
noncomputable section
namespace CertiFFI.Card.Tests.Hook
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

abbrev Choice := BitVec 32 → BitVec 32
def hook : Variable := ⟨"hook", 0x20000, 8, [⟨0, 8, 1, []⟩], false⟩
abbrev desc : Described :=
  { inputs := [⟨0, 0, 32, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True, library := true }
abbrev callback : Assumption :=
  { entry := .behindVar 0x20000, room := 512, calls := [0x230], says := .described desc }
abbrev header : Header :=
  { code, vars := [hook], inputs := [⟨0, 0, 32, []⟩], assumed := [callback],
    free18 := true, kept := 18, answer := .bits 0 0 32 }

def model (f : Choice) : desc.Model := fun a _ out =>
  out = ⟨f ((a.x 0).extractLsb' 0 32), (), ⟨(), (), (), (), (), ()⟩, []⟩
abbrev models (f : Choice) : Models header.assumed := (model f, ())
def pointer (m : header.Held) : BitVec 64 := m.vars.1.1[0]
def left : header.Left := ⟨(), (), ((), ()), (), (), ()⟩
def value (f : Choice) (x : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  e = .returns ⟨f ((x.x 0).extractLsb' 0 32) + 1, (), left, []⟩
/-- Somebody has set the variable. -/
def allowed (_ : header.Seen) (m : header.Held) : Prop := pointer m ≠ 0#64
theorem header_sound : header.sound 528 = true := by decide +kernel

/-! ## The proof -/
open IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.run
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable {base : BitVec 64} {E : Env} {s t : State} {m : header.Held} {own : Own} {plan : AccessPlan} {w : StateSnap}

theorem site_ (base : BitVec 64) (i : Nat) : site (image base) i = base + BitVec.ofNat 64 (0x220 + 4 * i) := pc_moved rfl
abbrev target (base : BitVec 64) (s : State) : BitVec 64 := callback.entry.start base s
abbrev calls (base : BitVec 64) (s : State) (own : Own) := [callback.far base own s]
abbrev areas (base : BitVec 64) (s : State) : List Memory.Area :=
  [⟨true, below s 528, 528⟩, ⟨false, hook.start base, 8⟩]
abbrev contract (f : Choice) (base : BitVec 64) (own : Own) :=
  callback.contract (model f) header.caller base own []
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 16
abbrev before (base : BitVec 64) (s : State) (m : header.Held) := path0.out (image base) (initial s) (pointer m)

/-! ### Registers up to the call -/
theorem pc_shift (base addr : BitVec 64) (t : Listing.Text) (i : Nat) : Layout.pc (base + addr) t i = base + Layout.pc addr t i := by
  simp only [Layout.pc, BitVec.add_assoc]
theorem start_toNat {v : Variable} (low : base.toNat + v.at_ + v.size ≤ 2^55) : (v.start base).toNat = base.toNat + v.at_ := by
  rw [Variable.start, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : v.at_ < 2^64), Nat.mod_eq_of_lt (by omega)]
theorem load_at (page : base.toNat % 4096 = 0) (t : StateSnap) :
    baseOf (path0.after2 (image base) t).g (path0.after2 (image base) t).sp 1 + BitVec.ofInt 64 0 = base + 0x20000#64 := by
  have p : site (image base) 1 = base + BitVec.ofNat 64 0x224 := site_ base 1
  have e : (path0.after2 (image base) t).g[1] = KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨0, 8, 1⟩) (snapRegs (site (image base) 1) (path0.after0 (image base) t).g (path0.after0 (image base) t).sp 0#4) := by
    unfold path0.after2 path0.after1
    exact (Vector.getElem_setIfInBounds_ne _ (by decide)).trans (Vector.getElem_setIfInBounds_self (by decide))
  show (path0.after2 (image base) t).g[1] + BitVec.ofInt 64 0 = _
  rw [e, p]
  exact adrp_off_moved page _ _ 0x224 _ 0 (by decide +kernel)

theorem regs_before (base : BitVec 64) (s : State) (m : header.Held) :
    (before base s m).g[0] = s.regs.gpr[0] ∧ (before base s m).g[1] = pointer m ∧
    ∀ j (hj : j < 31), 19 ≤ j → j < 29 → (before base s m).g[j] = s.regs.gpr[j] := by
  let img := image base
  have e2 : ∃ a b, (path0.after2 img (initial s)).g = (s.regs.gpr.setIfInBounds 1 a).setIfInBounds 29 b := ⟨_, _, rfl⟩
  obtain ⟨a, b, e2⟩ := e2
  have eq : (before base s m).g = ((s.regs.gpr.setIfInBounds 1 a).setIfInBounds 29 b).setIfInBounds 1 (pointer m) := by
    show (path0.after2 img (initial s)).g.setIfInBounds 1 _ = _
    rw [e2, Transfer.loadX]
  rw [eq]
  refine ⟨by simp, by simp, ?_⟩
  intro j hj lo hi
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-! ### The frame -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 16) (by decide +kernel)
theorem stack_at (base : BitVec 64) (s : State) (m : header.Held) : (before base s m).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)
theorem first_store (base : BitVec 64) (s : State) :
    (Saved.Spill (path0.after2 (image base) (initial s)).V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧
      Saved.Spill (path0.after2 (image base) (initial s)).V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]) ∧
    Versions.Effect (memory s) (path0.after2 (image base) (initial s)).V (frameBase s) 16 := by
  have v : (path0.after2 (image base) (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact ⟨FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s),
    FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _⟩

/-- Instruction 4, `blr x1`: the address in x1 is the one in the variable, and 512 bytes of stack are left. -/
theorem callSite (l : Loaded (image base) plan E) (stack : StackGiven (16 + 512) E s) (aim : target base s = pointer m) :
    Through.Site E [target base s] s (site (image base) 4) (target base s) 1 512 (before base s m) := by
  have room : 528 ≤ s.regs.SP_EL0.toNat := stack.room
  have level := stack.aligned
  have height := stack_at base s m
  refine ⟨l.code 4 (by decide), by decide, (regs_before base s m).2.1.trans aim.symm, List.mem_singleton_self _, l.resume (i := 4) (by decide), ?_, ?_, ?_⟩
  · have g := stack.bytes.slice 0 512 (by decide)
    have e : below s (16 + 512) + BitVec.ofNat 64 (16 * 0) = (before base s m).sp - BitVec.ofNat 64 512 := by
      rw [height]
      unfold below frameBase
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rwa [e] at g
  · rw [height]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [height]
    simp only [frameBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

theorem stack_scope {p : BitVec 64} {n a : Nat} (span : SpanAt (InFootX (frameBase s) 16) p n a) :
    SpanAt (InAreas (areas base s)) p n a :=
  ⟨span.low, span.aligned, fun i hi =>
    ⟨_, List.mem_cons_self, Library.frame_stack (s := s) (F := 16) (room := 512) (span.covers i hi)⟩⟩

def Clear (own : Own) (s : State) := ∀ q, Library.Stack 528 s q → ¬ own.bytes [] q
theorem owes (f : Choice) {v : State} (clear : Clear own s) (height : v.regs.SP_EL0 = frameBase s) :
    (contract f base own).Owes 512 E v := by
  refine ⟨⟨fun w mem => .inl (by rw [List.mem_singleton.mp mem]), nofun,
    ⟨(), (), (), (), (), (), ()⟩, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_⟩, trivial⟩
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
  · intro _ a ha q hit
    obtain rfl := List.mem_singleton.mp ha
    change Claim.bytes (below v 512) 512 q at hit
    have eq : below v 512 = below s 528 := by
      unfold below
      rw [height, frameBase, BitVec.sub_sub, ← BitVec.ofNat_add]
    rw [eq] at hit
    obtain ⟨i, hi, eq'⟩ := hit
    exact clear q ⟨i, by omega, eq'⟩

theorem changed {f : Choice} {v : State} {q : BitVec 64} (ch : (contract f base own).Changes v q) :
    own.bytes [] q := by
  rcases ch with ((h | ⟨_, _, _, a, mem, _, _⟩) | h)
  · exact h.2
  · cases mem
  · cases h

theorem answer (E : Env) {v d : State} {f : Choice} (input : v.regs.gpr[0] = s.regs.gpr[0])
    (gives : (contract f base own).Gives v d) :
    d.regs.gpr[0].extractLsb' 0 32 = f (s.regs.gpr[0].extractLsb' 0 32) := by
  obtain ⟨out, eq, result, _⟩ := gives.1.2 E ⟨(), (), (), (), (), (), ()⟩
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  unfold model at eq
  subst out
  rw [← input]
  exact result

abbrev finalSnap (base : BitVec 64) (s : State) (w : StateSnap) :=
  path1.out (image base) w s.regs.gpr[29] s.regs.gpr[30]

/-- ADD W0, W0, #1 ignores the high half even if the callee left it nonzero. -/
theorem increment (base : BitVec 64) (s : State) (w : StateSnap) :
    reg 32 (finalSnap base s w).g 0 = w.g[0].extractLsb' 0 32 + 1 := by
  let a := path1.after5 (image base) w
  have eq : a.g[0] = (w.g[0].setWidth 32 + (1 : BitVec 32)).setWidth 64 := by
    unfold a path1.after5
    rw [Vector.getElem_setIfInBounds_self (by decide), KitL1.addSubImmU_val32 _ _ _ (by decide)]
    rfl
  show (((a.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30])[0]).extractLsb' 0 32 = _
  simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, eq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_add, Nat.shiftRight_zero]
  omega

theorem restored (base : BitVec 64) (saved : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]) :
    ∀ j (hj : j < 31), 19 ≤ j → (finalSnap base s w).g[j] = s.regs.gpr[j] := by
  intro j hj lo
  unfold finalSnap path1.out path1.after6 path1.after5
  by_cases h29 : j = 29; · subst j; simp
  by_cases h30 : j = 30; · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact saved j hj lo (by omega)

theorem varFar (apart : ApartAll [] (areas base s)) :
    ∀ q, Claim.bytes (hook.start base) 8 q → ¬ Library.Stack 528 s q := by
  rintro q ⟨i, hi, rfl⟩ ⟨j, hj, e⟩
  rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
  · exact absurd (show true = false from h.1) (by decide)
  · have n : 528 ≤ (hook.start base + BitVec.ofNat 64 i - below s 528).toNat := h i hi
    rw [e, below, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at n
    omega
  · exact absurd h.1 (by simp)
  · exact absurd h (by simp)

/-- Read the preservation of all eight bytes directly from the postcondition.
The stack and the callback's private memory both exclude the variable. -/
theorem hook_unchanged {h : History} {r : BitVec 32}
    (var : VariableGiven base hook E s m.vars.1)
    (apart : ApartAll [] (areas base s)) (away : AwayFrom own (areas base s))
    (post : header.Holds base s own m 528 (areas base s) [] h t (.returns ⟨r, (), left, []⟩)) :
    Versions.SameOn (memory s) (memory t) (hook.start base) 8 := by
  obtain ⟨_, V, _, ⟨_, _, _, _, mem⟩, _, _, _, _, _, _, others, _⟩ := post
  intro i hi
  have hit : Claim.bytes (hook.start base) 8 (hook.start base + BitVec.ofNat 64 i) := ⟨i, hi, rfl⟩
  refine (mem _ (Library.untagged_at (n := 8) var.read.1.low hi)).trans (others _ ?_
    (away _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hit))
  intro a ha written
  rcases List.mem_cons.mp ha with rfl | tail
  · exact varFar apart _ hit
  · obtain rfl := List.mem_singleton.mp tail
    cases written

/-- Instructions 0 through 3, shared by the proof and the concrete call. -/
theorem enter (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) (stack : StackGiven (16 + 512) E s)
    (var : VariableGiven base hook E s m.vars.1) (apart : ApartAll [] (areas base s)) :
    target base s = pointer m ∧
    RecordedContractN plan E (InAreas (areas base s)) 4 (site (image base) 0) (site (image base) 4)
      (atSnap s (initial s)) (atSnap s (before base s m)) := by
  have grant : ByteBudget E s (frameBase s) 16 := Library.StackGiven.frame stack (by decide) (by decide)
  -- The variable: it holds `pointer m`, it lies outside the stack, and the load of instruction 3 may read it.
  have start_ : hook.start base = base + 0x20000#64 := rfl
  have view : Versions.wordView (memory s) (hook.start base) 8 (pointer m) := by
    have v := var.read.2.1 0 (by decide)
    rwa [show hook.start base + BitVec.ofNat 64 (0 + 8 * 0) = hook.start base from BitVec.add_zero _] at v
  have aim : target base s = pointer m := number_of_view view
  have varLow : (hook.start base).toNat = base.toNat + 0x20000 := start_toNat var.low
  have span3 : SpanAt (InAreas (areas base s)) (base + 0x20000#64) 8 8 := by
    refine ⟨by rw [← start_, varLow]; omega, by rw [← start_, varLow]; omega,
      fun i hi => ⟨⟨false, hook.start base, 8⟩, List.mem_cons_of_mem _ List.mem_cons_self, i, hi, rfl⟩⟩
  have read3 : ReadOK s (path0.after2 (image base) (initial s)).V (base + 0x20000#64) 8 (pointer m) := by
    refine ⟨fun j hj => ?_, var.read.1.normal, by rw [← start_, varLow]; omega⟩
    exact (Library.outside_frame (room := 512) (first_store base s).2 _ (varFar apart _ ⟨j, hj, rfl⟩)).trans (view j hj)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  exact ⟨aim, path0.body (img := image base) l good det s _ (initial s) (pointer m)
    (stack_scope a0.1) (FrameSlots.aligned grant 1 (by decide) (FrameSlots.top _ 16)) a0.2
    (by rw [load_at page]; exact span3) (by rw [load_at page]; exact read3)⟩

/-- For every function on 32-bit words and every permitted load address. -/
theorem works : ∀ f : Choice, Load.All .anywhere fun base =>
    WorksJoint header (models f) base allowed (fun _ _ => 528) none (value f) := by
  intro f base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, ⟨ask, _⟩, _, ⟨_, _, _, _, _, _, _, _, ⟨var, _⟩, _⟩, okAllowed, lent, apart, library, away, _⟩ := prem
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (areas base s) := away rfl
  have clear : Clear own s := fun q hit b => awayFrom _ List.mem_cons_self q hit ((st q).mpr b)
  have stack : StackGiven (16 + 512) E s := lent (by decide : (528 : Nat) ≠ 0)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  obtain ⟨aim, path⟩ := enter (m := m) l good det page low54 stack var apart
  obtain ⟨there, _, call⟩ := ask (show target base s ≠ 0#64 by rw [aim]; exact okAllowed)
  refine Rest.ends (all := areas base s) (far := callback.far base own s) (more := []) (lands := [])
    start (startSnap s) fun low link => ?_
  refine Rest.own path ?_
  have pc4 : site (image base) 4 = base + BitVec.ofNat 64 0x230 := site_ base 4
  have sp := stack_at base s m
  refine Rest.blrThrough (k := 0) (e := .behindVar 0x20000) (f := callback.far base own s)
    (c := contract f base own) (own := own) (signs := false) good det (callSite l stack aim) there
    rfl rfl rfl rfl rfl (by rw [pc4]; exact List.mem_singleton_self _)
    (fun v came due owe => (call .call 0x230 (List.mem_singleton_self _) [] v (pc4 ▸ came) due owe nofun).1)
    (fun v ev => owes f clear (ev.sp.trans sp)) ?_
  intro v d w ev gives regs _ behind
  have x0 := (ev.reg 0 (by decide) (by decide)).trans (regs_before base s m).1
  have result := answer E x0 gives
  have off : ∀ q, (contract f base own).Changes v q →
      ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q :=
    fun q ch hit => clear q (Library.frame_stack (room := 512) hit) (changed ch)
  obtain ⟨⟨fp, lr⟩, effect⟩ := first_store base s
  have fp' := behind.slot sp (by decide) off (by decide) fp
  have lr' := behind.slot sp (by decide) off (by decide) lr
  have sp0 : w.sp = frameBase s + BitVec.ofNat 64 0 := (behind.sp.trans sp).trans (BitVec.add_zero _).symm
  have b0 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp0
  have al := FrameSlots.aligned grant 0 (by decide) sp0
  rw [show site (image base) 4 + 4#64 = site (image base) 5 by rw [site_, site_, BitVec.add_assoc]; rfl]
  refine Rest.own (path1.body (img := image base) l good det s _ w _ _
    (stack_scope b0.1) al (FrameSlots.readPair grant (by decide) sp0 fp' lr')) ?_
  have saved := restored (s := s) (w := w) base fun j hj lo hi =>
    (behind.saved j hj lo (by omega)).trans ((regs_before base s m).2.2 j hj lo hi)
  refine Rest.finish good det (Layout.checkedRet l (i := 7) (by decide +kernel)) low link
    (saved 30 (by decide) (by decide)) ?_
  intro t stop floats snap
  refine ⟨fun _ => trivial, _, rfl, fun _ => ⟨stop, floats⟩, (finalSnap base s w).g, w.V, rfl,
    ⟨snap.1, snap.2.1, ?_, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_,
    trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial⟩
  · exact snap.2.2.1.trans (show w.sp + BitVec.ofInt 64 16 = s.regs.SP_EL0 by
      rw [behind.sp, sp]; exact BitVec.sub_add_cancel _ _)
  · intro j hj ge ne
    exact saved j hj (by have : 18 ≤ j := ge; have : j ≠ 18 := ne; omega)
  · show reg 32 (finalSnap base s w).g 0 = f (s.regs.gpr[0].extractLsb' 0 32) + 1
    rw [increment, regs, result]
  · intro q outside no
    have far : ¬ Library.Stack 528 s q := outside _ List.mem_cons_self rfl
    exact (behind.same q (fun ch => no ((st q).mpr (changed ch)))
      (fun hit => far (Library.lent_in sp hit))).trans (Library.outside_frame (room := 512) effect q far)
end CertiFFI.Card.Tests.Hook
end
