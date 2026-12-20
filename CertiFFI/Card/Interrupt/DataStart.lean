/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.PairMem
public import CertiFFI.Card.Interrupt.Allowed

/-! Reuse the one-quantity steps at each half of a split access. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate hiding Access
open IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunCallNodes
set_option autoImplicit false
set_option maxRecDepth 20000

structure DataStart (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK)
    (s r a : State) : Prop where
  start : Start P k p l s
  left : Access P k p.pre
  right : Access P l s
  refTables : Tables p.pre
  actTables : Tables s
  cr : ∀ v, cfgAt r v = cfgAt p.pre v
  ca : ∀ v, cfgAt a v = cfgAt s v
  mem : PairMem P p.pre s r.mem a.mem

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s r a u b : State}
  {v : VA} {n al : Nat} {c d : Cfg} {acc acc' : ArmFull.AccessDescriptor}

theorem DataStart.refWalk (h : DataStart P k p l s r a) : WalkFrame p.pre r :=
  walkOfMem h.mem.left h.cr

theorem DataStart.actWalk (h : DataStart P k p l s r a) : WalkFrame s a :=
  walkOfMem h.mem.right h.ca

theorem DataStart.advance (h : DataStart P k p l s r a)
    (fr : WalkFrame r u) (fa : WalkFrame a b)
    (forward : Mirrors P p.pre s r.mem u.mem b.mem)
    (backward : Mirrors P s p.pre a.mem b.mem u.mem) : DataStart P k p l s u b :=
  ⟨h.start,h.left,h.right,h.refTables,h.actTables,(h.refWalk.trans fr).cfg,
    (h.actWalk.trans fa).cfg,h.mem.advance h.left h.right h.cr h.ca fr fa forward backward⟩

theorem DataStart.read {x y : BitVec (n * 8)} (h : DataStart P k p l s r a)
    (span : SpanAt P v n al) (clean : Replay.CleanSpan p v n)
    (pr : Profile r v n acc c) (pa : Profile a v n acc' d)
    (lr : DataLoadAcc acc) (la : DataLoadAcc acc')
    (ref : ReadPost r (translate c (memOf r) (accessOf acc true) v) c.ee n x u)
    (act : ReadPost a (translate d (memOf a) (accessOf acc' true) v) d.ee n y b) :
    y = x ∧ DataStart P k p l s u b := by
  have tr := h.refWalk.tables h.refTables
  have ta := h.actWalk.tables h.actTables
  obtain ⟨fr,er⟩ := readEffects tr pr.scope.cfg (by rw [pr.gpr]; rfl) ref
  obtain ⟨fa,ea⟩ := readEffects ta pa.scope.cfg (by rw [pa.gpr]; rfl) act
  refine ⟨(sameLoad span tr ta pr pa lr la ref act ?_).symm,h.advance fr fa ?_ ?_⟩
  · intro i hi q z qr za
    apply h.mem.clean h.left h.right h.start h.cr h.ca (span.covers i hi) _ (clean i hi) qr za
    have := span.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rintro q ⟨w,lo,obs⟩ diff
    exact (diff (er q ⟨w,lo,(h.refWalk.translated_iff w q).mpr obs⟩).symm).elim
  · rintro q ⟨w,lo,obs⟩ diff
    exact (diff (ea q ⟨w,lo,(h.actWalk.translated_iff w q).mpr obs⟩).symm).elim

theorem DataStart.write {x y : BitVec (8 * n)} (h : DataStart P k p l s r a)
    (span : SpanAt P v n al) (pr : Profile r v n acc c) (pa : Profile a v n acc' d)
    (sr : StoreAcc acc) (sa : StoreAcc acc')
    (ref : StorePost r (translate c (memOf r) (accessOf acc true) v) c.ee n x u)
    (act : StorePost a (translate d (memOf a) (accessOf acc' true) v) d.ee n y b)
    (eq : ∀ i < n, x.extractLsb' (8 * i) 8 = y.extractLsb' (8 * i) 8) :
    DataStart P k p l s u b := by
  obtain ⟨fr,wr⟩ := storeEffects span (h.refWalk.tables h.refTables) pr sr ref
  obtain ⟨fa,wa⟩ := storeEffects span (h.actWalk.tables h.actTables) pa sa act
  have left := wr.back h.refWalk
  have right := wa.back h.actWalk
  exact h.advance fr fa (left.mirror right span eq)
    (right.mirror left span fun i hi => (eq i hi).symm)

end CertiFFI.Card.Interrupt
end
