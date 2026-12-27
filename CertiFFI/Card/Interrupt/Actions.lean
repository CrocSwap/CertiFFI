/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.InputFrame
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import CertiFFI.Card.Interrupt.Stored
public import IsaWitness.Release.Export.TwoRunActionFrame

/-! One real memory action preserves walks. Only physical bytes reached
by low user translations can be excluded from its descriptor frame. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.Export.TwoRunActionFrame
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

def UserByte (s : State) (q : Nat) : Prop :=
  ∃ v : VA, v.getLsbD 55 = false ∧ translated s v q

variable {s t : State} {c : Cfg} {v : VA} {acc : ArmFull.AccessDescriptor}
  {pa n q : Nat}

theorem walkOfAction (f : ActionFrame s t c v acc pa n) (tables : Tables s)
    (present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome)
    (writes : ∀ i < n, UserByte s (pa + i)) : WalkFrame s t := by
  obtain ⟨alt,_,_,plan⟩ := f.plan
  apply WalkFrame.ofUpdates f.control present
  intro x d cfg
  obtain ⟨valid,frame⟩ := plan cfg
  refine ⟨_,valid,?_⟩
  intro a y rd j hj
  apply frame
  intro i hi
  obtain ⟨u,lo,tr⟩ := writes i hi
  exact tables u _ lo tr x d cfg a y rd j hj

theorem walkOfNoStore (f : ActionFrame s t c v acc 0 0) (tables : Tables s)
    (present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome) :
    WalkFrame s t :=
  walkOfAction f tables present (fun _ hi => False.elim (Nat.not_lt_zero _ hi))

theorem UserByte.outside {a : IsaWitness.Std.Translate.Access} {alt : Alt}
    (byte : UserByte s q) (tables : Tables s) (cfg : cfgAt s v = some c)
    (chosen : alt ∈ (translate c (memOf s) a v).alts) : ¬ descOf alt q := by
  obtain ⟨x,low,tr⟩ := byte
  rintro ⟨u,hu,lo,hi⟩
  have rd := (IsaWitness.Export.C3.walkUpdateIsFlags _ _ _ _ _ _ chosen hu).2.1
  have dis := tables x q low tr v c cfg a u.addr rd (q - u.addr) (by omega)
  omega

theorem readEffects {value : BitVec (n * 8)}
    (tables : Tables s) (cfg : cfgAt s v = some c)
    (data : (acc.acctype == .AccessType_IFETCH) = false)
    (post : ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee n value t) :
    WalkFrame s t ∧ ∀ q, UserByte s q → t.mem.get? q = s.mem.get? q := by
  refine ⟨walkOfNoStore (readFrame cfg data post) tables ?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := post
    intro q hq
    rw [mem]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) _ _ _ _ hq
  obtain ⟨alt,chosen,_,_,_,_,_,_,frame⟩ := IsaWitness.ModelIface.Step.Export.CardAbort.readPost_physFrame post
  intro x byte
  exact frame x fun u hu range => byte.outside tables cfg chosen ⟨u,hu,range⟩

end CertiFFI.Card.Interrupt
end
