/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
public import CertiFFI.Card.Entry.Replayed.Register
public import CertiFFI.Card.Entry.Replayed.Branch
public import CertiFFI.Card.Entry.Replayed.Memory
/-! One table says which instructions may be cut off and started again, at which alignment of the data. A program needs only this
test on its list of instructions, which the kernel computes. An instruction that is not in the table is refused by name. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry CertiFFI.Card.Entry.Interrupted
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore IsaWitness.Forms.Impl.LdstKit
set_option autoImplicit false
/-- The instruction may be cut off and started again, if its data is aligned as `d` says. -/
def retryOk : Listing.Op → Nat → Bool
  | .addImm _, _ => true
  | .addsImm _, _ => true
  | .subImm _, _ => true
  | .subsImm _, _ => true
  | .addShift _, _ => true
  | .addsShift _, _ => true
  | .subShift _, _ => true
  | .subsShift _, _ => true
  | .movz _, _ => true
  | .movn _, _ => true
  | .movk _, _ => true
  | .orn _, _ => true
  | .bic _, _ => true
  | .andShift _, _ => true
  | .orr _, _ => true
  | .eorShift _, _ => true
  | .andsShift _, _ => true
  | .bicsShift _, _ => true
  | .andImm _, _ => true
  | .andsImm _, _ => true
  | .orrImm _, _ => true
  | .eorImm _, _ => true
  | .ubfm _, _ => true
  | .sbfm _, _ => true
  | .bfm _, _ => true
  | .adc _, _ => true
  | .adcs _, _ => true
  | .sbc _, _ => true
  | .sbcs _, _ => true
  | .madd _, _ => true
  | .msub _, _ => true
  | .umaddl _, _ => true
  | .smaddl _, _ => true
  | .umulh _, _ => true
  | .lslv _, _ => true
  | .lsrv _, _ => true
  | .asrv _, _ => true
  | .rorv _, _ => true
  | .addExtend _, _ => true
  | .addsExtend _, _ => true
  | .subsExtend _, _ => true
  | .extr _, _ => true
  | .rev _, _ => true
  | .rbit _, _ => true
  | .rev16 _, _ => true
  | .adr _, _ => true
  | .adrp _, _ => true
  | .csel _, _ => true
  | .csinc _, _ => true
  | .csinv _, _ => true
  | .csneg _, _ => true
  | .ccmpReg _, _ => true
  | .ccmpImm _, _ => true
  | .ccmnImm _, _ => true
  | .jump _, _ => true
  | .bl _, _ => true
  | .ret _, _ => true
  | .cbz _, _ => true
  | .cbnz _, _ => true
  | .tbz _, _ => true
  | .tbnz _, _ => true
  | .condBranch _, _ => true
  | .ldrU _, _ => true
  | .strU x, d => decide (dbytes (StrImmU.dsz x) ∣ d)
  | .ldrbU _, _ => true
  | .strbU x, d => decide (dbytes (StrbImmU.dsz x) ∣ d)
  | .ldrhU x, d => decide (2 ∣ d)
  | .strhU x, d => decide (dbytes (StrhImmU.dsz x) ∣ d)
  | .ldrsbU _, _ => true
  | .ldrshU x, d => decide (2 ∣ d)
  | .ldrswU _, _ => true
  | .ldur _, _ => true
  | .stur x, d => decide (dbytes (Stur.dsz x) ∣ d)
  | .sturb x, d => decide (dbytes (Sturb.dsz x) ∣ d)
  | .ldursb _, _ => true
  | .ldursh x, d => decide (2 ∣ d)
  | .ldursw _, _ => true
  | .ldrPost x, _ => decide (LdrImmPost.overlap x = false)
  | .ldrbPost x, _ => decide (LdrbImmPost.overlap x = false)
  | .ldrhPost x, d => decide (2 ∣ d) && decide (LdrhImmPost.overlap x = false)
  | .ldrsbPost x, _ => decide (LdrsbImmPost.overlap x = false)
  | .ldrshPost x, d => decide (2 ∣ d) && decide (LdrshImmPost.overlap x = false)
  | .ldrswPost x, _ => decide (LdrswImmPost.overlap x = false)
  | .strPost x, d => decide (dbytes (StrImmPost.dsz x) ∣ d) && decide (StrImmPost.overlap x = false)
  | .strbPost x, d => decide (dbytes (StrbImmPost.dsz x) ∣ d) && decide (StrbImmPost.overlap x = false)
  | .strPre x, d => decide (dbytes (StrImmPre.dsz x) ∣ d) && decide (StrImmPre.overlap x = false)
  | .ldrReg x, _ => decide (x.opt.getLsbD 1 = true)
  | .ldrhReg x, d => decide (2 ∣ d) && decide (x.opt.getLsbD 1 = true)
  | .ldrsbReg x, _ => decide (x.opt.getLsbD 1 = true)
  | .ldrshReg x, d => decide (2 ∣ d) && decide (x.opt.getLsbD 1 = true)
  | .ldrswReg x, _ => decide (x.opt.getLsbD 1 = true)
  | .strReg x, d => decide (dbytes (StrReg.dsz x) ∣ d) && decide (x.opt.getLsbD 1 = true)
  | .strhReg x, d => decide (dbytes (StrhReg.dsz x) ∣ d) && decide (x.opt.getLsbD 1 = true)
  | .ldrbReg _, _ => true
  | .strbReg x, d => decide (dbytes (StrbReg.dsz x) ∣ d)
  | .ldp x, d => decide (dbytes (LdpOffset.dsz x) = 4 → 4 ∣ d) && decide (LdpOffset.ovLDP x = false)
  | .ldpPost x, d => decide (dbytes (LdpPost.dsz x) = 4 → 4 ∣ d) && decide (LdpPost.ovWB x = false) && decide (LdpPost.ovLDP x = false)
  | .stp x, d => decide (dbytes (StpOffset.dsz x) ∣ d)
  | .stpPre x, d => decide (dbytes (StpPre.dsz x) ∣ d) && decide (StpPre.ovST x = false)
  | .stpPost x, d => decide (dbytes (StpPost.dsz x) ∣ d) && decide (StpPost.ovST x = false)
  | .subExtend _, _ => true
  | .smulh _, _ => true
  | .eonShift _, _ => true
  | .udiv _, _ => true
  | .sdiv _, _ => true
  | .ldurb _, _ => true
  | .ldurh x, d => decide (2 ∣ d)
  | .sturh x, d => decide (dbytes (Sturh.dsz x) ∣ d)
  | .strhPost x, d => decide (dbytes (StrhImmPost.dsz x) ∣ d) && decide (StrhImmPost.overlap x = false)
  | .strbPre x, d => decide (dbytes (StrbImmPre.dsz x) ∣ d) && decide (StrbImmPre.overlap x = false)
  | .strhPre x, d => decide (dbytes (StrhImmPre.dsz x) ∣ d) && decide (StrhImmPre.overlap x = false)
  | .ldrPre x, _ => decide (LdrImmPre.overlap x = false)
  | .ldrbPre x, _ => decide (LdrbImmPre.overlap x = false)
  | .ldrhPre x, d => decide (2 ∣ d) && decide (LdrhImmPre.overlap x = false)
  | .ldpPre x, d => decide (dbytes (LdpPre.dsz x) = 4 → 4 ∣ d) && decide (LdpPre.ovWB x = false) && decide (LdpPre.ovLDP x = false)
  | .nop, _ => true
  | _, _ => false

theorem retryOf {op : Listing.Op} {d : Nat} (h : retryOk op d = true) : Retry op d := by
  suffices q : Replayable op d from fun {_ _ _} r => q r
  cases op with
  | addImm x => exact Replayed.addImm x
  | addsImm x => exact Replayed.addsImm x
  | subImm x => exact Replayed.subImm x
  | subsImm x => exact Replayed.subsImm x
  | addShift x => exact Replayed.addShift x
  | addsShift x => exact Replayed.addsShift x
  | subShift x => exact Replayed.subShift x
  | subsShift x => exact Replayed.subsShift x
  | movz x => exact Replayed.movz x
  | movn x => exact Replayed.movn x
  | movk x => exact Replayed.movk x
  | orn x => exact Replayed.orn x
  | bic x => exact Replayed.bic x
  | andShift x => exact Replayed.andShift x
  | orr x => exact Replayed.orr x
  | eorShift x => exact Replayed.eorShift x
  | andsShift x => exact Replayed.andsShift x
  | bicsShift x => exact Replayed.bicsShift x
  | andImm x => exact Replayed.andImm x
  | andsImm x => exact Replayed.andsImm x
  | orrImm x => exact Replayed.orrImm x
  | eorImm x => exact Replayed.eorImm x
  | ubfm x => exact Replayed.ubfm x
  | sbfm x => exact Replayed.sbfm x
  | bfm x => exact Replayed.bfm x
  | adc x => exact Replayed.adc x
  | adcs x => exact Replayed.adcs x
  | sbc x => exact Replayed.sbc x
  | sbcs x => exact Replayed.sbcs x
  | madd x => exact Replayed.madd x
  | msub x => exact Replayed.msub x
  | umaddl x => exact Replayed.umaddl x
  | smaddl x => exact Replayed.smaddl x
  | umulh x => exact Replayed.umulh x
  | lslv x => exact Replayed.lslv x
  | lsrv x => exact Replayed.lsrv x
  | asrv x => exact Replayed.asrv x
  | rorv x => exact Replayed.rorv x
  | addExtend x => exact Replayed.addExtend x
  | addsExtend x => exact Replayed.addsExtend x
  | subsExtend x => exact Replayed.subsExtend x
  | extr x => exact Replayed.extr x
  | rev x => exact Replayed.rev x
  | rbit x => exact Replayed.rbit x
  | rev16 x => exact Replayed.rev16 x
  | adr x => exact Replayed.adr x
  | adrp x => exact Replayed.adrp x
  | csel x => exact Replayed.csel x
  | csinc x => exact Replayed.csinc x
  | csinv x => exact Replayed.csinv x
  | csneg x => exact Replayed.csneg x
  | ccmpReg x => exact Replayed.ccmpReg x
  | ccmpImm x => exact Replayed.ccmpImm x
  | ccmnImm x => exact Replayed.ccmnImm x
  | jump x => exact Replayed.jump x
  | bl x => exact Replayed.bl x
  | ret x => exact Replayed.ret x
  | cbz x => exact Replayed.cbz x
  | cbnz x => exact Replayed.cbnz x
  | tbz x => exact Replayed.tbz x
  | tbnz x => exact Replayed.tbnz x
  | condBranch x => exact Replayed.condBranch x
  | ldrU x => exact Replayed.ldrU x
  | strU x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strU x h
  | ldrbU x => exact Replayed.ldrbU x
  | strbU x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strbU x h
  | ldrhU x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrhU x h
  | strhU x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strhU x h
  | ldrsbU x => exact Replayed.ldrsbU x
  | ldrshU x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrshU x h
  | ldrswU x => exact Replayed.ldrswU x
  | ldur x => exact Replayed.ldur x
  | stur x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.stur x h
  | sturb x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.sturb x h
  | ldursb x => exact Replayed.ldursb x
  | ldursh x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldursh x h
  | ldursw x => exact Replayed.ldursw x
  | ldrPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrPost x h
  | ldrbPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrbPost x h
  | ldrhPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrhPost x h.1 h.2
  | ldrsbPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrsbPost x h
  | ldrshPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrshPost x h.1 h.2
  | ldrswPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrswPost x h
  | strPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strPost x h.1 h.2
  | strbPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strbPost x h.1 h.2
  | strPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strPre x h.1 h.2
  | ldrReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrReg x h
  | ldrhReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrhReg x h.1 h.2
  | ldrsbReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrsbReg x h
  | ldrshReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrshReg x h.1 h.2
  | ldrswReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrswReg x h
  | strReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strReg x h.1 h.2
  | strhReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strhReg x h.1 h.2
  | ldrbReg x => exact Replayed.ldrbReg x
  | strbReg x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strbReg x h
  | ldp x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldp x h.1 h.2
  | ldpPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldpPost x h.1.1 h.1.2 h.2
  | stp x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.stp x h
  | stpPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.stpPre x h.1 h.2
  | stpPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.stpPost x h.1 h.2
  | subExtend x => exact Replayed.subExtend x
  | smulh x => exact Replayed.smulh x
  | eonShift x => exact Replayed.eonShift x
  | udiv x => exact Replayed.udiv x
  | sdiv x => exact Replayed.sdiv x
  | ldurb x => exact Replayed.ldurb x
  | ldurh x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldurh x h
  | sturh x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.sturh x h
  | strhPost x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strhPost x h.1 h.2
  | strbPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strbPre x h.1 h.2
  | strhPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.strhPre x h.1 h.2
  | ldrPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrPre x h
  | ldrbPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrbPre x h
  | ldrhPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldrhPre x h.1 h.2
  | ldpPre x =>
    simp only [retryOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Replayed.ldpPre x h.1.1 h.1.2 h.2
  | nop => exact nopReplayable
  | _ => exact absurd h (by simp [retryOk])

/-- The retry facts of a function, from the test on its list of instructions. -/
theorem ofTable {base : BitVec 64} {t : Listing.Text} {width : Nat → Nat}
    (ok : (List.range t.count).all (fun i => retryOk (t.op i) (width i)) = true) :
    Retries (Layout.plan (fun _ => base) (fun _ => width) [t]) :=
  ofRows fun i hi => retryOf (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
end CertiFFI.Card.Entry.CallSafety.RetryPlan
end
