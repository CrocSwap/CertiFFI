/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Route
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.AllCT1

/-! The signer envelope through RET. Index 41 is a speculation barrier after
RET and is classified by CT1 but does not retire on this path. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtEcdsaSignEnvelope CertiFFI.Card.Walk
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.RegionRelLoop CT0Route
set_option autoImplicit false

variable {c : Context} {p q r : Point} {n m : Nat}

structure Exact (c : Context) (n : Nat) (p q : Point) where
  lock : LockstepCert Rat fullInventory eraseValue (p.lab c) (q.lab c)
  steps : lock.steps = n

def Exact.seq (a : Exact c n p q) (b : Exact c m q r) : Exact c (n + m) p r :=
  ⟨a.lock.seq b.lock, by
    change a.lock.steps + b.lock.steps = _
    rw [a.steps, b.steps]⟩

def Exact.loop (S : Nat → Point) (l : Nat)
    (h : ∀ a, a < l → Exact c n (S (a+1)) (S a)) : Exact c (n*l) (S l) (S 0) :=
  ⟨LockstepCert.loop (fun a => (S a).lab c) l (fun a ha => (h a ha).lock), by
    induction l with
    | zero => rfl
    | succ l ih =>
      rw [LockstepCert.loop, Nat.mul_succ]
      change (h l _).lock.steps +
        (LockstepCert.loop (fun a => (S a).lab c) l
          (fun a ha => (h a (Nat.lt_succ_of_lt ha)).lock)).steps = _
      rw [(h l _).steps, ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), Nat.add_comm]⟩

def Exact.chain (S : Nat → Point) : ∀ l : Nat,
    (∀ a, a < l → Exact c 1 (S a) (S (a+1))) → Exact c l (S 0) (S l)
  | 0, _ => ⟨.refl _, rfl⟩
  | l+1, h => (chain S l (fun a ha => h a (Nat.lt_succ_of_lt ha))).seq (h l (by omega))

/-- No call cost is hidden in these spans. Each position requires the
shared decode, fetch, update and progress facts for its actual listed word. -/
structure Words (c : Context) (i len dest : Nat) (p q : Point) where
  S : Nat → Point
  start : S 0 = p
  finish : S len = q
  pc : ∀ a, a < len → At (S a) (c.pc listing (i+a))
  next : At q (c.pc listing dest)
  /-- DIT and SSBS updates can change the walk baseline. The label, memory
  policy, return PC and code placement are unchanged. -/
  baseline : Nat → Regs
  step : ∀ a, a < len → Word {c with r0 := baseline a} (words (i+a)) (S a) (S (a+1))

def Words.run {i dest : Nat} (h : Words c i n dest p q) : Exact c n p q := by
  have z := Exact.chain (c := c) h.S n fun a ha => ⟨(h.step a ha).one.lock, rfl⟩
  rw [h.start, h.finish] at z
  exact z

/-- Check the split against the listing, including the system opcodes. -/
theorem envelopeLayout :
    check listing 0 6 7 = true ∧ (match successors 7 with | .call _ 8 => true | _ => false) = true ∧
    check listing 8 10 11 = true ∧ check listing 11 13 11 = true ∧
    check listing 11 13 14 = true ∧ check listing 14 40 count = true ∧
    successors 40 = .indirect 30 ∧
    words 2 = (Listing.Op.mrs ⟨1, 3, 4, 2, 5, 16⟩).encode ∧
    words 4 = (Listing.Op.msrImm ⟨3, 1, 2⟩).encode ∧
    words 5 = (Listing.Op.msrImm ⟨3, 0, 1⟩).encode ∧
    words 6 = Listing.Op.sb.encode ∧
    words 11 = (Listing.Op.stpPost ⟨1, 2, 31, 1, 31⟩).encode ∧
    words 12 = (Listing.Op.subsImm ⟨1, 2, 2, 16, 0⟩).encode ∧
    words 35 = (Listing.Op.msr ⟨1, 3, 4, 2, 5, 16⟩).encode ∧
    words 37 = (Listing.Op.msrImm ⟨3, 1, 1⟩).encode ∧
    words 38 = Listing.Op.sb.encode := by
  decide +kernel

structure Scrub (c : Context) (p q : Point) where
  head : Nat → Point
  start : head 255 = p
  back : ∀ k, k < 255 → Words c 11 3 11 (head (k+1)) (head k)
  exit : Words c 11 3 14 (head 0) q

def Scrub.run (h : Scrub c p q) : Exact c 768 p q := by
  have z := (Exact.loop h.head 255 (fun k hk => (h.back k hk).run)).seq h.exit.run
  rw [h.start] at z
  exact z

/-- Explicit interface at the linked call. The caller resumes at word 8. -/
structure Inputs (c : Context) (p entry resume q : Point) where
  site : Point
  first : Point
  last : Point
  prologue : Words c 0 7 7 p site
  callBaseline : Regs
  bl : CT0Route.Call {c with r0 := callBaseline} listing 7 CtEcdsaSignInner.listing site entry
  setup : Words c 8 3 11 resume first
  scrub : Scrub c first last
  epilogue : Words c 14 27 count last q

variable {entry resume : Point}

def envelopeRun (h : Inputs c p entry resume q)
    (inner : CT0FnCert [CtEcdsaSignInner.listing] (entry.lab c) (resume.lab c)) :
    Exact c (806 + inner.lock.steps) p q := by
  let bl : Exact c 1 h.site entry := ⟨h.bl.step.one.lock, rfl⟩
  let body : Exact c inner.lock.steps entry resume := ⟨inner.lock, rfl⟩
  have run := ((((h.prologue.run.seq bl).seq body).seq h.setup.run).seq
    h.scrub.run).seq h.epilogue.run
  exact ⟨run.lock, run.steps.trans (by omega)⟩

def envelopeCert (h : Inputs c p entry resume q)
    (inner : CT0FnCert [CtEcdsaSignInner.listing] (entry.lab c) (resume.lab c)) :
    CT0FnCert AllCT1.allListings (p.lab c) (q.lab c) :=
  ⟨AllCT1.all_ct1_cert, (envelopeRun h inner).lock⟩

theorem envelopeCert_steps (h : Inputs c p entry resume q)
    (inner : CT0FnCert [CtEcdsaSignInner.listing] (entry.lab c) (resume.lab c)) :
    (envelopeCert h inner).lock.steps = 806 + inner.lock.steps :=
  (envelopeRun h inner).steps

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope
end
