/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Events
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PublicStore
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeRoute

/-! Assemble the envelope from reached visits. Three saves use equal payloads.
The remaining instructions use the ordinary generated label and decode checks. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope
open Sail
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.TwoRun CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0LabelPlan CT0KernelEnv CT0Decode CT0PublicStore CT0ScIsZero
open CtEcdsaSignEnvelope
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace Rows
open CtEcdsaSignEnvelopeRoute

/-- The values are fixed by the common entry baseline, independently of
the per-visit register mask and of changes to the walk baseline. -/
def special (r : Regs) (k : Nat) : (op : Op) → Rule op.encode
  | .stpPre x =>
    if h : k = 0 ∧ x.Rt.toNat = 29 ∧ x.Rt2.toNat = 30 ∧ x.sf = 1#1 ∧ IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.ovST x = false ∧
        x.Rn.toNat = 31 then
      savePair x h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 r.gpr[29] r.gpr[30]
    else reject _
  | .strU x =>
    if k = 3 ∧ x.Rt.toNat = 16 then saveScalar x (0#39 +++ r.PSTATE.DIT +++ 0#24)
    else if k = 34 ∧ x.Rt.toNat = 31 then saveScalar x 0 else reject _
  | _ => reject _

def selected (c : Context) (k : Nat) (p : Point) : Rule (operands k).encode :=
  if k = 0 ∨ k = 3 ∨ k = 34 then special c.r0 k (operands k)
  else rule p (operands k)

variable {c : Context} {k : Nat} {p q : Point}

private theorem checkedFor (p : Point) (op : Op) (f : Mask)
    (ok : CT0Decode.check f op = true) : (rule p op).check f = true := by
  cases op <;> exact ok

theorem checks (c : Context) (p : Point) (k : Nat) (hk : k < count)
    (label : p.secret = mask (pubAt k)) :
    (selected c k p).before p.secret = true ∧
      (selected c k p).check (mask (during k)) = true := by
  by_cases specialPC : k = 0 ∨ k = 3 ∨ k = 34
  · rcases specialPC with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  rw [selected,ite_eq_right specialPC]
  constructor
  · rw [before_eq,label]
    exact List.all_eq_true.mp pre k (List.mem_range.mpr hk)
  have ok := checkedAt decode k (Nat.zero_le _) hk
  exact checkedFor p (operands k) (mask (during k)) ok

/-- The actual cursor is at the listed PC. All decode-side facts refer to
its reached state. The successor evidence includes one complete user cycle. -/
structure Visit (c : Context) (r : Regs) (k : Nat) (p q : Point) : Prop where
  label : p.secret = mask (pubAt k)
  site : ∀ s, p.holds s → ∃ E : Region.Env,
    Cursor E.code s (c.pc listing k) (words k) ∧
    Physical c.sec r (seeReset s) ∧ (selected c k p).view {c with r0 := r} E s
  step : ∀ s, p.holds s → ∃ u, UserCycle Rat fullInventory s u ∧ q.holds u
  recover : ∀ i : Fin 31, mask (during k) i.val = true → q.secret i.val = false →
    ∀ s u, q.holds s → q.holds u → Low (kernelLab (mask (during k)) c.sec) s u →
      s.regs.gpr[i] = u.regs.gpr[i]

variable {r : Regs}

theorem Visit.pc (h : Visit c r k p q) : At p (c.pc listing k) := by
  intro s hs
  obtain ⟨_,cur,_⟩ := h.site s hs
  exact cur.ready.atPC

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

def Visit.word (h : Visit c r k p q) (hk : k < count) :
    Word {c with r0 := r} (words k) p q := by
  have enc := CtEcdsaSignEnvelopeDecode.span0_42_encoded k (Nat.zero_le _) hk
  obtain ⟨base,ok⟩ := checks c p k hk h.label
  rw [← enc]
  refine (selected c k p).word CT0Decode.memoryEvents ok ⟨?_,?_,?_,?_,h.recover,base⟩
  · have validAt := List.all_eq_true.mp valid k (List.mem_range.mpr hk)
    simp only [checkAt,Bool.and_eq_true] at validAt
    intro i hidden
    rw [h.label] at hidden
    simp only [mask,Bool.not_eq_true'] at hidden ⊢
    cases bit : (during k).testBit i with
    | false => rfl
    | true => exact (subsetAt (a := during k) (b := pubAt k) validAt.1.1 bit).symm.trans hidden
  · intro s hs
    obtain ⟨E,cur,phys,v⟩ := h.site s hs
    rw [← enc] at cur
    exact ⟨E,c.pc listing k,cur,phys,v⟩
  · intro s hs
    obtain ⟨u,cy,_⟩ := h.step s hs
    exact ⟨u,cy⟩
  intro s u hs cy
  obtain ⟨t,st,ht⟩ := h.step s hs
  cases userCycle_det cy st
  exact ht

structure Segment (c : Context) (i len dest : Nat) (p q : Point) where
  S : Nat → Point
  baseline : Nat → Regs
  start : S 0 = p
  finish : S len = q
  next : At q (c.pc listing dest)
  row : ∀ a, a < len → Visit c (baseline a) (i+a) (S a) (S (a+1))

def Segment.words {i len dest : Nat} (h : Segment c i len dest p q) (bound : i + len ≤ count) :
    Words c i len dest p q :=
  ⟨h.S,h.start,h.finish,fun a ha => (h.row a ha).pc,h.next,h.baseline,
    fun a ha => (h.row a ha).word (by omega)⟩

structure Body (c : Context) (p entry resume q : Point) where
  site : Point
  first : Point
  last : Point
  head : Nat → Point
  front : Segment c 0 7 7 p site
  atCall : Regs
  bl : Visit c atCall 7 site entry
  entryPC : At entry (c.pc CtEcdsaSignInner.listing 0)
  setup : Segment c 8 3 11 resume first
  start : head 255 = first
  back : ∀ k, k < 255 → Segment c 11 3 11 (head (k+1)) (head k)
  exit : Segment c 11 3 14 (head 0) last
  tail : Segment c 14 27 count last q

variable {entry resume : Point}

def Body.inputs (h : Body c p entry resume q) (base : c.base = Shared.base) :
    CT0Envelope.Inputs c p entry resume q := by
  refine ⟨h.site,h.first,h.last,h.front.words (by decide),h.atCall,?_,
    h.setup.words (by decide),⟨h.head,h.start,fun a ha => (h.back a ha).words (by decide),
    h.exit.words (by decide)⟩,h.tail.words (by decide)⟩
  have ok := List.all_eq_true.mp valid 7 (List.mem_range.mpr (by decide))
  simp only [checkAt,Bool.and_eq_true] at ok
  have flow : listing.flow 7 = .call (target (listing.flow 7)) 8 := rfl
  have info := callInfo (L := labels) (t := listing) (k := 7) ok.2 flow
  let imm := info.2.2.2.choose
  have spec := info.2.2.2.choose_spec
  have linked := linkedOfCheck (c := c) placed base 7 (by decide) rfl
  have dst := link (c := c) (t := listing) (k := 7) (callee := CtEcdsaSignInner.listing)
    (by decide) spec.2 linked
  refine ⟨imm,dst,h.bl.pc,h.entryPC,?_⟩
  have word := h.bl.word (by decide)
  have enc : (Op.bl imm).encode = words 7 :=
    (congrArg Op.encode spec.1.symm).trans (CtEcdsaSignEnvelopeDecode.span0_42_encoded 7 (by decide) (by decide))
  rw [enc]
  exact word

end Rows
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Envelope
end
