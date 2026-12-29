module
public import OpenDoor.unset
public import OpenDoor.unset.Paths
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.MemoryValues

/-! A function of a program that Linux may load at any address, built with flags of Ubuntu packages. It signs its return address
and reads a number behind a pointer. -/
@[expose] public noncomputable section
namespace OpenDoor.unset
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Saved
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk (stp_pair)
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.unset

/-! ## 1. The claim: the library's words, the numbers of this function -/

/-- x0 points to a struct of 8 bytes at a multiple of 8, with one number. It is only read, and the pointer is never NULL. -/
abbrev Ticket : Block := ⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩
/-- 1 for the number -1, 0 for every other one. -/
def model (number : BitVec 64) : BitVec 32 := if number = -1 then 1 else 0
def value : State → Ins [Ticket] → Rows [] → (.bits 0 0 32 : Answer).Value × Outs [Ticket] × Results [] :=
  fun _ x _ => (model x.1.1[0], ((), ()), ())

/-! ## 2. From instructions to registers -/

theorem down : LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = -16#64 := by decide +kernel
theorem up : BitVec.ofInt 64 16 = 16#64 := by decide

theorem answer (img : Image) (t : StateSnap) (lr d x y back : BitVec 64) :
    (path0.out img t lr d x y back).g[0] = if d = -1 then 1#64 else 0#64 := by
  have a5 : (path0.after5 img t lr d x y back).g[0] = d := by
    simp only [path0.after5, path0.after4, path0.after3]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact Transfer.loadX d
  have flags : (path0.after6 img t lr d x y back).fl.getD 0#4 = FlagValue.arithmetic false d 1#64 := by
    show FlagValue.arithmetic false ((path0.after5 img t lr d x y back).g[0]) 1#64 = _
    rw [a5]
  have test : condHolds 0#4 (FlagValue.arithmetic false d 1#64) = decide (d = -1) := by
    rw [CompareValue.add_eq (.inr rfl), decide_eq_decide]
    constructor <;> intro h <;> bv_omega
  show ((path0.after6 img t lr d x y back).g.setIfInBounds 0 _)[0] = _
  rw [Vector.getElem_setIfInBounds_self]
  rw [flags]
  exact (FlagValue.select_eq _ _ _ true false _ _).trans (CompareValue.cset test (by decide) false)

theorem others (img : Image) (t : StateSnap) (lr d x y back : BitVec 64) (j : Nat) (hj : j < 31) (from1 : 1 ≤ j) (n29 : j ≠ 29) (n30 : j ≠ 30) :
    (path0.out img t lr d x y back).g[j] = t.g[j] := by
  have a7 : (path0.out img t lr d x y back).g[j] = (path0.after6 img t lr d x y back).g[j] :=
    Vector.getElem_setIfInBounds_ne hj (show 0 ≠ j by omega)
  rw [a7]
  simp only [path0.after6, path0.after5, path0.after4, path0.after3, path0.after2, path0.after1, path0.after0, ByteAccess.savePair]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-! ## 3. The proof -/

/-- The bytes that the function may touch: 16 bytes of stack and the struct. -/
abbrev touched (s : State) : List Area := [⟨true, below s 16, 16⟩, ⟨false, Ticket.base s, 8⟩]

theorem result : Claim.Anywhere fun base => Claim.Memory.WorksSigned (code base) [] [Ticket] [] [] [] false 1 (.bits 0 0 32) []
    (fun _ _ _ => True) (fun _ _ _ => 16) (some fun _ _ _ => 9) value := by
  intro place page small plan E s l good det start ⟨sign, user⟩ _ x given _ _ _ _ _ room apart low lr
  have room : StackGiven 16 E s := room (show 16 ≠ 0 by decide)
  have grant := room.bytes
  have id : BlockGiven Ticket E s x.1 := given.1
  let d : BitVec 64 := x.1.1[0]
  have field : Versions.wordView (memory s) (Ticket.base s + BitVec.ofNat 64 0) 8 d := (id.holds (.inl rfl)).1 0 (by decide)
  have clear : Versions.Apart (below s 16) 16 (Ticket.base s) 8 := by
    rcases apart 0 1 (show 0 < 2 by decide) (show 1 < 2 by decide) (by decide) with ⟨no, _⟩ | yes | ⟨no, _⟩ | no
    · exact absurd (show true = false from no) (by decide)
    · exact yes
    · exact absurd no List.not_mem_nil
    · exact absurd no List.not_mem_nil
  let t := initial s
  let mark := Pac.linkAt s t.g[30] t.sp
  have wide {p : BitVec 64} {n al : Nat} (h : SpanAt (KitMem.InFootX (below s 16) 16) p n al) : SpanAt (InAreas (touched s)) p n al :=
    ⟨h.low, h.aligned, fun i hi => ⟨_, List.Mem.head _, h.covers i hi⟩⟩
  -- the stack
  have base : t.sp + -16#64 = below s 16 + BitVec.ofNat 64 0 := by
    show s.regs.SP_EL0 + -16#64 = s.regs.SP_EL0 - 16#64 + 0#64
    rw [BitVec.add_zero, BitVec.sub_eq_add_neg]
  have again : t.sp + -16#64 + 16#64 = t.sp := by rw [BitVec.add_assoc]; simp
  have spStart : (path0.after0 (image place) t mark).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = t.sp + -16#64 := by rw [down]; rfl
  have spEnd : (path0.after3 (image place) t mark d).sp = t.sp + -16#64 := spStart
  have store := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) base
  have load := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) base
  have stack : stackOK (path0.after0 (image place) t mark).sp 31 :=
    FrameSlots.aligned grant 1 (by decide) (FrameSlots.top s.regs.SP_EL0 16)
  have stack' : stackOK (path0.after3 (image place) t mark d).sp 31 := by
    rw [spEnd]; exact FrameSlots.aligned grant 0 (by decide) base
  have mem : (path0.after3 (image place) t mark d).V = CertiFFI.Card.Walk.patch t.V (t.sp + -16#64) 16
      (fun i => (SvebM1b.pair16 t.g[29] mark).extractLsb' (8 * i) 8) := by
    simp only [path0.after3, path0.after2, path0.after1, ByteAccess.savePair, stp_pair]
    rw [spStart]
    have low : IsaWitness.Forms.Impl.LdstKit.storeData 64 29#5 (KitL1.onGpr (path0.after0 (image place) t mark).g) = t.g[29] := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Sail.BitVec.castWidth, path0.after0]
    have high : IsaWitness.Forms.Impl.LdstKit.storeData 64 30#5 (KitL1.onGpr (path0.after0 (image place) t mark).g) = mark := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Sail.BitVec.castWidth, path0.after0]
    exact congrArg (CertiFFI.Card.Walk.patch t.V (t.sp + -16#64) 16)
      (funext fun j => congrArg (fun x : BitVec (16 * 8) => x.extractLsb' (8 * j) 8) (congr (congrArg SvebM1b.pair16 low) high))
  have changed : Versions.Effect (memory s) (path0.after3 (image place) t mark d).V (below s 16) 16 := by
    rw [mem, base.trans (BitVec.add_zero _)]
    exact Versions.Effect.ofPatch _ _ _ _
  -- the number behind the pointer: the store on the stack did not touch it
  have at3 : baseOf (path0.after2 (image place) t mark).g (path0.after2 (image place) t mark).sp 0 + BitVec.ofInt 64 0
      = Ticket.base s + BitVec.ofNat 64 0 := by
    refine congrArg (fun z => z + BitVec.ofNat 64 0) ?_
    show (path0.after2 (image place) t mark).g[0] = s.regs.gpr[0]
    simp only [path0.after2, path0.after1, path0.after0, ByteAccess.savePair]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  have still : Versions.wordView (path0.after2 (image place) t mark).V (Ticket.base s + BitVec.ofNat 64 0) 8 d := by
    have same := changed.keep clear
    intro i hi
    have here := field i hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at here ⊢
    exact (same i hi).trans here
  obtain ⟨u, path, here, ⟨snap, -⟩, log⟩ := path0.body (img := image place) l good det s (InAreas (touched s)) sign t mark d t.g[29] mark t.g[30] rfl user
    (by rw [spStart]; exact wide store.1) stack (by rw [spStart]; exact store.2)
    (by rw [at3]; exact id.span (.tail _ (.head _)) (by decide) (by decide) (by decide))
    (by rw [at3]; exact id.loadNow (.inl rfl) (by decide) still)
    (by rw [spEnd]; exact wide load.1) stack'
    (by rw [spEnd, mem]; exact (Spill.store _ _ 16 _ (by decide)).read store.2.normal store.2.access.low)
    (by
      show ((_ : Vector (BitVec 64) 31).setIfInBounds 30 mark)[30] = Pac.linkAt s t.g[30] ((path0.after3 (image place) t mark d).sp + BitVec.ofInt 64 16)
      rw [spEnd, up, again]; simp [mark])
    user s start ⟨startSnap s, Pac.SameKey.refl s⟩
  have kept : Kept 1 s (path0.out (image place) t mark d t.g[29] mark t.g[30]).g := by
    intro j hj from1
    by_cases h30 : j = 30
    · subst h30; simp [path0.out, path0.after7, path0.after6, path0.after5, t, initial, Conditional.Csinc.operands]
    by_cases h29 : j = 29
    · subst h29; simp [path0.out, path0.after7, path0.after6, path0.after5, path0.after4, t, initial, Conditional.Csinc.operands]
    exact others (image place) t mark d t.g[29] mark t.g[30] j hj from1 h29 h30
  refine Finish.atRet (i := 8) (out := path0.out (image place) t mark d t.g[29] mark t.g[30]) l good det
    (show Layout.retOK Steps.unset.listing 8 = true by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun e h => ?_) rfl
  have sp : (path0.out (image place) t mark d t.g[29] mark t.g[30]).sp = s.regs.SP_EL0 := by
    show (path0.after3 (image place) t mark d).sp + BitVec.ofInt 64 16 = t.sp
    rw [spEnd, up, again]
  refine ⟨_, (path0.out (image place) t mark d t.g[29] mark t.g[30]).V, ⟨h.1, h.2.1, h.2.2.1.trans sp, trivial, h.2.2.2.2⟩, kept, ?_,
    (fun _ no => nomatch no), ?_, ⟨.inl rfl, trivial⟩, trivial⟩
  · show slice _ 0 32 0 = model d
    rw [slice_reg _ 0 32 (.inr (.inl rfl))]
    have word : (path0.out (image place) t mark d t.g[29] mark t.g[30]).g[0] = _ := answer (image place) t mark d t.g[29] mark t.g[30]
    simp only [reg, dite_true, show (0 : Nat) < 31 by decide, word, model]
    by_cases h : d = -1
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · intro q far
    refine changed q (Nat.le_of_not_lt fun near => far ⟨true, below s 16, 16⟩ (List.Mem.head _) rfl ⟨(q - below s 16).toNat, near, ?_⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (BitVec.sub_add_cancel q _).symm.trans (BitVec.add_comm _ _)

end OpenDoor.unset
end

#print axioms OpenDoor.unset.result
