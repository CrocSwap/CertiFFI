/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecPair

open IsaWitness.Release.Export.SvebM1b (run_call)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Release.Export.SvebM1b (run_choose run_peek run_skip)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine
open IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open IsaWitness.Forms.Impl.LdstKit (ldrVectorPairProg pairPrefix readVectorPair pairUnknown vectorPairExit)
open IsaWitness.Release.Export.KitLdpPost (baseVal)

def QAddr (rn : BitVec 5) (off : BitVec 64) (r : Regs) (i : Int) :=
  Sail.BitVec.addInt (baseVal rn r + off) i

theorem runPairQ (rn : BitVec 5) (i j : Fin 32) (off : BitVec 64) (s : State)
    (rn' : rn.toNat ≠ 31) (g : VecConfig s.regs) (vl : vlQ s.regs = 128)
    (idle : Register.SPESampleInFlight.get s.regs = false) (v w : BitVec 128)
    (read : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∀ (k : Int) (val : BitVec 128), ((k = 0 ∧ val = v) ∨ (k = 16 ∧ val = w)) →
      ∃ t, (Call.mem (Mem.Call.read (QAddr rn off s.regs k) 16
        (IsaWitness.Forms.Impl.Mem.accASIMD0 .MemOp_LOAD false true D st.regs))).run st =
        .ok val t ∧ t.regs = st.regs ∧ t.mem = st.mem) :
    ∃ t z y, (ldrVectorPairProg .offset .quad rn i j off false).run s = .ok () t ∧
      t.mem = s.mem ∧ t.regs = putQ j w y (putQ i v z s.regs) := by
  unfold ldrVectorPairProg pairPrefix
  have pref (p : Prog) : Prefix (IsaWitness.Forms.Impl.SimdAccess.checkFpen p) p s :=
    vecFpen p s g
  suffices main : ∀ (u : State), u.regs = s.regs → u.mem = s.mem →
      ∃ t z y, (IsaWitness.Forms.Impl.BtiStep.bumps
        IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.sites
        (IsaWitness.Forms.Impl.Mem.accASIMDProg .MemOp_LOAD false true fun acc =>
          IsaWitness.Forms.Impl.LdstKit.baseProg rn fun base =>
            readVectorPair .quad (base + off) acc fun l r =>
              IsaWitness.Forms.Impl.LdstKit.writeVectorPair i j l r
                IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail)).run u = .ok () t ∧
        t.mem = s.mem ∧ t.regs = putQ j w y (putQ i v z s.regs) by
    have htag : (IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.writeback ||
        rn.toNat != 31) = true := by simp [rn']
    rw [htag]
    generalize hx : IsaWitness.Forms.Impl.BtiStep.bumps _ _ = p
    obtain ⟨u, hu, eu, mu⟩ := pref p
    rw [hu, ← hx]
    exact main u eu mu
  intro u eu mu
  obtain ⟨a,ha,ea,ma⟩ := IsaWitness.Release.Export.KitLoad.bumps_run
    IsaWitness.Forms.Impl.LdstKit.VectorPairAddressing.offset.sites u
  obtain ⟨D,b,hb,eb,mb⟩ := run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor a
  obtain ⟨c,hc,ec,mc⟩ := run_skip IsaWitness.Forms.Impl.Mem.accVectorSites b
  obtain ⟨d,hd,ed,md⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg rn c (fun h => False.elim (rn' h))
  have e : c.regs = s.regs := by rw [ec, eb, ea, eu]
  have m : c.mem = s.mem := by rw [mc, mb, ma, mu]
  obtain ⟨l,hl,el,ml⟩ := read d D (ed.trans e) (md.trans m) 0 v (.inl ⟨rfl,rfl⟩)
  obtain ⟨r,hr,er,mr⟩ := read l D (el.trans (ed.trans e)) (ml.trans (md.trans m)) 16 w (.inr ⟨rfl,rfl⟩)
  have eq : r.regs = s.regs := by rw [er, el, ed, e]
  obtain ⟨t,z,y,ht,mt,et⟩ := writePair i j v w r (by rw [eq]; exact vl) (by rw [eq]; exact idle)
  refine ⟨t,z,y,?_,by rw [mt, mr, ml, md, m], by rw [et, eq]⟩
  rw [ha]
  unfold IsaWitness.Forms.Impl.Mem.accASIMDProg
  rw [hb, hc, run_peek, hd, e]
  unfold readVectorPair
  rw [el, ed, e] at hr
  rw [ed, e] at hl
  rw [run_call _ _ _ (show BitVec (IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.quad.bytes * 8) from v) l (by exact hl)]
  rw [run_call _ _ _ (show BitVec (IsaWitness.Forms.Impl.LdstKit.VectorTransferSize.quad.bytes * 8) from w) r (by exact hr)]
  exact ht
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
