/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.ExactCheck
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.FirstCandidate
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptAccepted
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InnerContract
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Return

/-! The retry loop, from the first instruction of `ecdsa_sign_inner` to its return, with the values fixed by `Fate`. The loop
invariant is the one of `Retry`: an unusable attempt has a status other than 1, and `Completes` gives status 1 for a usable one. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- Today's exit condition, and the two values. -/
def ExitAt (c : Call) (ret : BitVec 64) (out : Bytes 65) (t : StateSnap) : Prop :=
  Exit c t ∧ t.g[0] = ret ∧ SHA.Buffer t.V c.dst out
def PostAt (c : Call) (ret : BitVec 64) (out : Bytes 65) (t : StateSnap) : Prop :=
  Post c t ∧ t.g[0] = ret ∧ SHA.Buffer t.V c.dst out

/-- `Tried`, and the status byte is 1. -/
def Hit (c : Call) (i : Nat) (t : StateSnap) : Prop :=
  Tried c i t ∧ ∃ res : Bytes 66, SHA.Buffer t.V (c.sp + 4#64) res ∧ res.val.get! 0 = 1

/-- What the attempt call must give besides `Sites.attempt`: status 1 whenever the attempt is usable. -/
def Completes (E : Env) (base : BitVec 64) (c : Call) : Prop :=
  ∀ nonce v b, AttemptArgs c nonce v → c.es.attemptValid c.a.ctx c.a.sk c.a.msg nonce b →
    Contract E (pcAt base 35) (pcAt base 36) (atSnap c.s₀ v) (holds c.s₀ (A.Tagged c nonce v))

variable {E : Env} {base scalar : BitVec 64} {c : Call} {tab : Table} {i : Nat} {t : StateSnap}
  {ret : BitVec 64} {out : Bytes 65}

/-- Two readings of one buffer have the same status byte. -/
theorem sameStatus {V : Walk.Bytes} {p : BitVec 64} {x y : Bytes 66} (hx : SHA.Buffer V p x)
    (hy : SHA.Buffer V p y) (one : y.val.get! 0 = 1) : x.val.get! 0 = 1 :=
  (UInt8.toBitVec_inj.mp (Option.some.inj ((status hx).symm.trans (status hy)))).trans one

/-- The refusal block 41, reached from an invalid key and from an exhausted loop. -/
theorem failAt (im : Image E base) (a : Start E c) (h : Stable c t) :
    Contract E (pcAt base 41) (pcAt base 122) (atSnap c.s₀ t)
      (holds c.s₀ (ExitAt c 0#64 (zeroBytes 65))) := by
  have run := Zero.failure base im { c.es with secretValid := fun _ => false } c.a t
    (by rw [h.dst]; exact a.write)
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨u,v,hu⟩
  obtain ⟨b,buf,fin⟩ := v.output
  obtain ⟨x0,e⟩ := fin.refused rfl
  subst e
  exact ⟨u,⟨h.finish a ⟨v.sp,v.regs,v.frame,_,buf,by rw [x0]; exact .failed⟩,x0,
    Eq.mp (congrArg (fun p => SHA.Buffer u.V p (zeroBytes 65)) h.dst) buf⟩,hu⟩

/-- As `accepted`. -/
theorem acceptedAt {b : Bytes 65} (im : Image E base) (a : Start E c) (hi : i < 256)
    (site : ∀ sig v, VerifyArgs c sig v → VerifyCall E (pcAt base 113) c.s₀ c.es c.a sig v)
    (h : Stable c t) (key : c.es.secretValid c.a.sk = true)
    (buf : SHA.Buffer t.V (c.sp + 5#64) b)
    (attempt : c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b) :
    Contract E (pcAt base 108) (pcAt base 122) (atSnap c.s₀ t) (holds c.s₀
      (ExitAt c (if c.es.verifyKeyOk c.a.sk c.a.msg (sig64Of65 b) then 1#64 else 0#64)
        (maskBytes (c.es.verifyKeyOk c.a.sk c.a.msg (sig64Of65 b)) b))) := by
  have call := site _ _ (verifyPre base a h buf)
  have run := verifyAt im (by rw [h.sp]; exact a.aligned)
    (by rw [h.sp,h.dst]; exact copyAccess a) (by rw [h.sp]; exact buf) hi key attempt call
  refine Contract.conseq (fun _ p => p) run ?_
  rintro z ⟨u,⟨v,x0,bytes⟩,hu⟩
  exact ⟨u,⟨h.finish a v,x0,by rw [← h.dst]; exact bytes⟩,hu⟩

/-- The first half of `retry`: back to the head of the loop. -/
theorem againAt (im : Image E base) (yes : i+1 < 256) (h : Tried c i t) :
    Contract E (pcAt base 39) (pcAt base 28) (atSnap c.s₀ t) (holds c.s₀ (Round c (i+1))) := by
  obtain ⟨cnt,flag⟩ := countdown base t.g t.sp t.fl t.V (255 - i) (by have := h.count; omega)
  have st := countStable base h.toStable
  have post : Round c (i+1) (block8_out base t.g t.sp t.fl t.V) := by
    refine ⟨st,h.keyOK,?_,h.state⟩
    rw [cnt,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  exact establish (block8_taken E im.good im.det c.s₀ base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩ (branchLow im 28 (by decide) (by decide +kernel))
    (flag.trans (by simp; omega))) post

/-- The second half of `retry`: after attempt 255 the program refuses. -/
theorem lastAt (im : Image E base) (a : Start E c) (h : Tried c 255 t) :
    Contract E (pcAt base 39) (pcAt base 122) (atSnap c.s₀ t)
      (holds c.s₀ (ExitAt c 0#64 (zeroBytes 65))) := by
  obtain ⟨_,flag⟩ := countdown base t.g t.sp t.fl t.V 0 (by have := h.count; omega)
  exact Contract.seq (block8_fall E im.good im.det c.s₀ base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩ (branchLow im 28 (by decide) (by decide +kernel)) (flag.trans rfl))
    (failAt im a (countStable base h.toStable))

/-- The fall-through edge of `checkStatus`. An unusable attempt has a status other than 1: this is the direction
that `Tried.result` already states. -/
theorem rejectedAt (im : Image E base) (a : Start E c) (h : Tried c i t) (no : ¬ c.a.Acceptable c.es i) :
    Contract E (pcAt base 36) (pcAt base 39) (atSnap c.s₀ t) (holds c.s₀ (Tried c i)) := by
  obtain ⟨res,buf,sound⟩ := h.result
  let d := (res.val.get! 0).toBitVec
  have rd := statusRead base a h.toStable buf
  have iff := statusEq base t.g t.sp t.fl t.V (res.val.get! 0)
  have post : Tried c i (block7_out base t.g t.sp t.fl t.V d) := by
    refine ⟨statusStable base d h.toStable,h.keyOK,?_,h.state,h.result⟩
    rw [show (block7_out base t.g t.sp t.fl t.V d).g[22] = t.g[22] from
      statusRegs base t.g t.sp t.fl t.V d 22 (by decide)]
    exact h.count
  exact establish (block7_fall E im.good im.det c.s₀ base t.g t.sp t.fl t.V d
    im.code rd (branchLow im 108 (by decide) (by decide +kernel))
    (Bool.eq_false_iff.mpr (mt iff.mp fun one => no ⟨_,sound one⟩))) post

theorem bodyAt (im : Image E base) (a : Start E c) (s : NextSite E base c tab) (sites : Sites E base c) :
    Contract E (pcAt base 28) (pcAt base 36) (holds c.s₀ (Round c i)) (holds c.s₀ (Tried c i)) :=
  Contract.seq (generate im a s) (attempt im a sites.attempt)

theorem reach (im : Image E base) (a : Start E c) (s : NextSite E base c tab) (sites : Sites E base c) :
    ∀ n, n < 256 → (∀ m < n, ¬ c.a.Acceptable c.es m) →
      Contract E (pcAt base 28) (pcAt base 28) (holds c.s₀ (Round c 0)) (holds c.s₀ (Round c n)) := by
  intro n
  induction n with
  | zero => intro _ _; exact Contract.refl E _ _
  | succ n ih =>
    intro hn no
    refine Contract.seq (ih (by omega) fun m hm => no m (by omega)) (Contract.seq (bodyAt im a s sites) ?_)
    apply fromHolds
    intro v h
    refine Contract.seq (rejectedAt im a h (no n (by omega))) ?_
    apply fromHolds
    exact fun _ k => againAt im hn k

theorem exhaustedAt (im : Image E base) (a : Start E c) (s : NextSite E base c tab) (sites : Sites E base c)
    (none : ∀ i < 256, ¬ c.a.Acceptable c.es i) :
    Contract E (pcAt base 28) (pcAt base 122) (holds c.s₀ (Round c 0))
      (holds c.s₀ (ExitAt c 0#64 (zeroBytes 65))) := by
  refine Contract.seq (reach im a s sites 255 (by decide) fun m hm => none m (by omega))
    (Contract.seq (bodyAt im a s sites) ?_)
  apply fromHolds
  intro v h
  refine Contract.seq (rejectedAt im a h (none 255 (by decide))) ?_
  apply fromHolds
  exact fun _ k => lastAt im a k

/-- As `attempt`, for a usable nonce. -/
theorem hitAt {b : Bytes 65} (im : Image E base) (a : Start E c) (comp : Completes E base c)
    (valid : c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b) :
    Contract E (pcAt base 31) (pcAt base 36) (holds c.s₀ (Generated c i)) (holds c.s₀ (Hit c i)) := by
  apply fromHolds
  intro v h
  have pre := attemptPre base a h
  refine Contract.seq (block6 E im.good im.det c.s₀ base v.g v.sp v.fl v.V im.code ⟨trivial⟩)
    (Contract.conseq (fun _ p => p) (comp _ _ b pre valid) ?_)
  rintro z ⟨w,⟨post,res,buf,one⟩,hw⟩
  exact ⟨w,⟨attemptPost base a h post,res,
    Eq.mp (congrArg (fun p => SHA.Buffer w.V p res) pre.dst) buf,one⟩,hw⟩

theorem wonAt {b : Bytes 65} (u : PayloadUnique c.es) (im : Image E base) (a : Start E c)
    (s : NextSite E base c tab) (sites : Sites E base c) (comp : Completes E base c)
    (hi : i < 256) (earlier : ∀ m < i, ¬ c.a.Acceptable c.es m)
    (valid : c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce i) b) :
    Contract E (pcAt base 28) (pcAt base 122) (holds c.s₀ (Round c 0)) (holds c.s₀
      (ExitAt c (if c.es.verifyKeyOk c.a.sk c.a.msg (sig64Of65 b) then 1#64 else 0#64)
        (maskBytes (c.es.verifyKeyOk c.a.sk c.a.msg (sig64Of65 b)) b))) := by
  refine Contract.seq (reach im a s sites i hi earlier)
    (Contract.seq (generate im a s) (Contract.seq (hitAt im a comp valid) ?_))
  apply fromHolds
  rintro v ⟨h,res',buf',one'⟩
  obtain ⟨res,buf,sound⟩ := h.result
  have one : res.val.get! 0 = 1 := sameStatus buf buf' one'
  have eq : payload65Of66 res = b := u _ _ _ _ _ _ (sound one) valid
  refine Contract.seq (A.toSetup im a h.toStable buf one) ?_
  apply fromHolds
  rintro w ⟨st,pay⟩
  rw [eq] at pay
  exact acceptedAt im a hi sites.verify st h.keyOK pay valid

/-- The refusal edge of `Key.branch`. -/
theorem Key.refuseAt (im : Image E base) (a : Start E c)
    (range : c.es.secretValid c.a.sk = true ↔ Key.InRange c) (no : ¬ Key.InRange c) :
    Contract E (pcAt base 18) (pcAt base 122) (holds c.s₀ (Key.Tested c))
      (holds c.s₀ (ExitAt c 0#64 (zeroBytes 65))) := by
  apply fromHolds
  intro t h
  obtain ⟨ov,z,val,one,ok,valid,_⟩ := h.result
  have flag := Key.reject base t.g t.sp t.fl t.V ov z val one ok
  have k : Key.Kept c (block2_out base t.g t.sp t.fl t.V) :=
    h.toKept.pass rfl rfl (fun j lo _ _ => Key.branchRegs base t.g t.sp t.fl t.V j lo)
  have e : (ov || z) = true := by
    cases e : ov || z with
    | true => rfl
    | false => exact absurd (range.mp (valid e)) no
  exact Contract.seq (block2_taken E im.good im.det c.s₀ base t.g t.sp t.fl t.V
    im.code ⟨trivial⟩ (branchLow im 41 (by decide) (by decide +kernel)) (flag.trans e))
    (failAt im a k.toStable)

/-- **The loop with its reason.** As `contract`. -/
theorem contractAt (u : PayloadUnique c.es) (pr : Program E base scalar c tab) (a : Start E c)
    (p : Permissions E c) (range : c.es.secretValid c.a.sk = true ↔ Key.InRange c)
    (bodies : Bodies E base c) (comp : Completes E base c) :
    ∃ ret out, Fate c.es c.a ret out ∧
      Contract E (pcAt base 0) (pcAt base 122) (atSnap c.s₀ c.init) (holds c.s₀ (ExitAt c ret out)) := by
  have valid : Key.Valid c := fun lo hi => range.mpr ⟨lo,hi⟩
  have test := keyTest pr a p valid
  have sites := composed pr.image p pr.links bodies
  by_cases inside : Key.InRange c
  · have front : Contract E (pcAt base 0) (pcAt base 28) (atSnap c.s₀ c.init) (holds c.s₀ (Round c 0)) :=
      Contract.seq test (Contract.seq (Key.accept pr.image inside)
        (Key.seedRound pr.image a pr.init fun _ v => Key.initialCalls p pr.init pr.leaves v))
    rcases firstBelow (c.a.Acceptable c.es) 256 with ⟨j,hj,⟨b,ok⟩,earlier⟩ | none
    · exact ⟨_,_,.checked j hj b (range.mpr inside) earlier ok,
        Contract.seq front (wonAt u pr.image a pr.next sites comp hj earlier ok)⟩
    · exact ⟨_,_,.exhausted none,Contract.seq front (exhaustedAt pr.image a pr.next sites none)⟩
  · exact ⟨_,_,.key (Bool.eq_false_iff.mpr (mt range.mp inside)),
      Contract.seq test (Key.refuseAt pr.image a range inside)⟩

/-- As `restore` and `resume`. -/
theorem resumeAt {w : BitVec 32} (im : Image E base) (ok : stackOK c.sp 31#5)
    (last : E.code (pcAt base 128) (Gen.CtEcdsaSignInner.words 128))
    (next : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 122) c.init.g[30] (holds c.s₀ (ExitAt c ret out)) (holds c.s₀ (PostAt c ret out)) := by
  have restored : Contract E (pcAt base 122) (pcAt base 128)
      (holds c.s₀ (ExitAt c ret out)) (holds c.s₀ (PostAt c ret out)) := by
    apply fromHolds
    rintro v ⟨h,x0,bytes⟩
    let r := c.init.g
    have mem : (Inner.out base v.g v.sp v.fl v.V c.init.g).V = v.V := by
      simp only [Inner.out,block13_out]
    exact establish (block13 E im.good im.det c.s₀ base v.g v.sp v.fl v.V r[20] r[19] r[22]
      r[21] r[24] r[23] r[28] r[25] r[29] r[30] im.code
      (exit base v.g v.sp v.fl v.V r (by rw [h.sp]; exact ok) (by rw [h.sp]; exact h.saved)))
      ⟨post base h,(retValue base v.g v.sp v.fl v.V c.init.g).trans x0,
        Eq.mp (congrArg (fun m => SHA.Buffer m c.dst out) mem.symm) bytes⟩
  rw [show Gen.CtEcdsaSignInner.words 128 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at last
  refine Contract.seq restored (returnThroughLR im.good im.det last next low ?_ ?_)
  · exact fun _ h => h.1.regs 30 (by decide)
  · exact fun _ h => ⟨⟨h.1.sp,h.1.regs,h.1.frame,h.1.output⟩,h.2.1,h.2.2⟩

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
