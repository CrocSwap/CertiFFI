/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Splice
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNC

public section
namespace CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Contract OSWitness.Standard OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- One spliced view supplies all family entries. The raw suffix record
at a given SegStart is forced by the whole view's record at the shifted
index. The prefix and suffix are used before any body facts are assumed. -/
theorem entries_of_splice {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main : Nat} {x : RealRun} {s0 : State}
    {k0 kS : LinuxK} {seq : List RunStep} {ys : List State} {kp ks vs : List LinuxK}
    (hx : D.Executes x)
    (hp : PrefixView (linuxOS vvar vdso fa) real D tidOf main x s0 k0 ys kp)
    (hk : kp.getLast? = some kS)
    (hl : ys.length + (threadStates seq main).length = (x.states main).length)
    (hv : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs) :
    ∃ ws : List LinuxK,
      Card.LessThanBit.SeqViewV1Data (linuxOS vvar vdso fa) real D tidOf main x k0
        (ys ++ threadStates seq main) ws ∧
      ∀ {E : Type} (Entry : E → UserSide → Prop) lb sealOff i s k e,
        sufPrev main s0 seq i = some s → s.regs.PSTATE.EL = 0#2 →
        SegStart main seq ks i k → Entry e (userSide s) → Sealed lb sealOff (userSide s) →
        GEntryAt vvar vdso fa real D tidOf main lb sealOff Entry x
          (ys ++ threadStates seq main) ws (ys.length + i) s k e := by
  obtain ⟨ws, view, start, _⟩ := splice_at_seal hp hk hl hv
  refine ⟨ws, view, ?_⟩
  intro E Entry lb sealOff i s k e hs el seg entry sealed
  have prev := (prev_suf (seq := seq) hp.2.2.2.2.2 i).trans hs
  have pos := (List.getElem?_eq_some_iff.mp (History.segStart_record hv seg)).choose
  rw [hv.2.2.1] at pos
  have len := view.2.2.1
  rw [List.length_append] at len
  have lt : ys.length + i < ws.length := by omega
  have hw : ws[ys.length + i]? = some ws[ys.length + i] :=
    List.getElem?_eq_some_iff.mpr ⟨lt, rfl⟩
  have eq := History.segStart_unique (start _ _ hw) seg
  exact ⟨hx, ⟨k0, view⟩, prev, el, hw.trans (congrArg some eq), entry, sealed⟩

end CertiFFI.Programs.Signer.Function.Deploy
end
