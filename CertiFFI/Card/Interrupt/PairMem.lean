/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Stores
public import CertiFFI.Card.Interrupt.Loaded
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export

/-! Memory relation at any decoder program point. Keep each walk
relative to its own cycle input, with a two-way match for changed bytes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

structure PairMem (P : VA → Prop) (s t : State) (m n : Memory) : Prop where
  left : WalkFrame s {s with mem := m}
  right : WalkFrame t {t with mem := n}
  bytes : PairedBytes P s t m n

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s t r a u b : State}
  {m n : Memory} {v : VA} {x y : Nat}

theorem WalkFrame.toMem (f : WalkFrame s t) : WalkFrame s {s with mem := t.mem} :=
  ⟨fun v => IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s _ v rfl,f.reads,f.attrs,f.gp,f.present,f.clean⟩

theorem walkOfMem (f : WalkFrame s {s with mem := t.mem})
    (cfg : ∀ v, cfgAt t v = cfgAt s v) : WalkFrame s t :=
  ⟨cfg,f.reads,f.attrs,f.gp,f.present,f.clean⟩

theorem PairMem.start (left : InputFrame s r) (right : InputFrame t a) :
    PairMem P s t r.mem a.mem :=
  ⟨left.walks.toMem,right.walks.toMem,PairedBytes.start
    (by rintro q ⟨v,h,tr⟩; exact left.dataByte v q h tr)
    (by rintro q ⟨v,h,tr⟩; exact right.dataByte v q h tr)⟩

theorem Mirrors.read (h : Mirrors P s t s.mem m n) (acc : Access P k s)
    (low : v.toNat < 2^55) (rx : el0ReadPA? s v = some x) (ry : el0ReadPA? t v = some y)
    (diff : s.mem.get? x ≠ m.get? x) : m.get? x = n.get? y := by
  obtain ⟨w,hw,lw,wr,z,j,wr',ex,ey⟩ := h x ⟨v,lowOfNat low,.inl rx⟩ diff
  have tag := acc.alias w v x (closedOfP hw) wr (lowOfNat low) (.inl rx)
  have eq : w = v := by
    unfold TagAlias at tag
    apply BitVec.eq_of_toNat_eq
    omega
  subst w
  obtain rfl := Option.some.inj (ry.symm.trans (el0ReadPA_of_el0WritePA t v wr'))
  exact ex.trans ey.symm

theorem PairMem.clean (h : PairMem P p.pre s r.mem a.mem)
    (left : Access P k p.pre) (right : Access P l s) (start : OpenStart P k p l s)
    (cr : ∀ u, cfgAt r u = cfgAt p.pre u) (ca : ∀ u, cfgAt a u = cfgAt s u)
    (hv : P v) (low : v.toNat < 2^55) (clean : userMem p.pre v = userMem p.post v)
    (rx : el0ReadPA? r v = some x) (ay : el0ReadPA? a v = some y) :
    r.mem.get? x = a.mem.get? y := by
  rw [(walkOfMem h.left cr).read] at rx
  rw [(walkOfMem h.right ca).read] at ay
  by_cases dr : p.pre.mem.get? x = r.mem.get? x
  · by_cases da : s.mem.get? y = a.mem.get? y
    · rw [← dr,← da,right.readback start (closedOfP hv) clean (.inl ay)]
      exact (left.backed v x (closedOfP hv) (.inl rx)).symm
    · exact (h.bytes.right.read right low ay rx da).symm
  · exact h.bytes.left.read left low rx ay dr

theorem PairMem.advance (h : PairMem P s t r.mem a.mem)
    (left : Access P k s) (right : Access P l t)
    (cr : ∀ v, cfgAt r v = cfgAt s v) (ca : ∀ v, cfgAt a v = cfgAt t v)
    (fr : WalkFrame r u) (fa : WalkFrame a b)
    (forward : Mirrors P s t r.mem u.mem b.mem)
    (backward : Mirrors P t s a.mem b.mem u.mem) : PairMem P s t u.mem b.mem :=
  ⟨((walkOfMem h.left cr).trans fr).toMem,((walkOfMem h.right ca).trans fa).toMem,
    h.bytes.advance left right forward backward⟩

end CertiFFI.Card.Interrupt
end
