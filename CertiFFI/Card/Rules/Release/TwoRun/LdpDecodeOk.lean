/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebLdp
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.InstructionFacts.FormsStep.LoadStorePair

/-!
# `Release.TwoRun.LdpDecodeOk`: the signed-offset `LDP` decode returns normally (D2122 E3)

`ldp_decode_ok`: the 64-bit signed-offset `LDP` (`Xn ≠ SP`, `Xt ≠ Xt2`) decodes and runs to a
normal return from a `UserReady` state with no branch-target fault after the `SEE` write and
`FEAT_LSE2`, when its paired read call returns normally from the post-prefix state (`hcall`). The
read raises on a faulting translation, so the rule's `hnoerr` needs `hcall`. Through
`step_LdpOffset` (the case whose `FEAT_BTI` context holds) and `SvebM1b.ldp_case_run`.
Not a CT0 claim.
-/

@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Forms.Impl
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpDecodeOk
set_option autoImplicit false

variable {real : Type} [SailReal real]

/-- **E3-LDP.** The signed-offset 64-bit `LDP` returns normally when its paired read does. -/
theorem ldp_decode_ok (x : Forms.LoadStore.LdpOffset.Fields) (hsf : x.sf = 1#1)
    (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn : x.Rn.toNat ≠ 31) (pc : Int)
    {s : State} (hu : UserReady Forms.LoadStore.LdpOffset.form s)
    (hbti : btiFault { s with regs :=
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } = false)
    (hlse : featureAt s.regs .FEAT_LSE2 = true)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
          Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .ok v t) :
    ∃ t, (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpOffset.data.encode x) :
      SailM Unit) s = .ok () t := by
  have hcov : ∃ c ∈ Forms.LoadStore.LdpOffset.data.cases, c.ctx.Holds s.regs := by
    cases hb : featureAt s.regs .FEAT_BTI
    · exact ⟨_, List.mem_cons_self .., by
        simp [IsaWitness.Forms.Impl.EodCases.caseB, Ctx.Holds, Atom.holds, hb]⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by
        simp [IsaWitness.Forms.Impl.EodCases.caseB, Ctx.Holds, Atom.holds, hb]⟩
  obtain ⟨c, hc, hctx⟩ := hcov
  have hstep := IsaWitness.Release.FormsStep.LoadStorePair.step_LdpOffset
  have e : (__DecodeA64 (real := real) pc (Forms.LoadStore.LdpOffset.data.encode x) :
      SailM Unit) s = (c.prog real x).run s := by
    exact hstep c hc real x pc s hu hctx
  rw [e]
  obtain ⟨_, _, _, t, -, -, -, hok, -, -⟩ :=
    CertiFFI.Card.Rules.Release.Export.SvebM1b.ldp_case_run real x hRn _
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.ldp_shape x hsf hne real c hc) s hbti hlse
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun _ _ _ => True) (fun st D h1 h2 => by
        obtain ⟨v, t, hr⟩ := hcall st D h1 h2
        exact ⟨v, t, hr, trivial⟩)
  exact ⟨t, hok⟩

end CertiFFI.Card.Rules.Release.TwoRun.LdpDecodeOk
