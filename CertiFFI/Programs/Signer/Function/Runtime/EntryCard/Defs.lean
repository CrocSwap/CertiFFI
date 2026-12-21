/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2
public import CertiFFI.Programs.Signer.Spec.Interface
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealX
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import OSWitness.Standard.V1SealStep

/-! D2710. Function entry is the cut. The kernel and machine state are
quantified together. Uninterrupted progress uses only user cycles. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- Raw source-labelled interface. The atomic alternative is a slot for
a separately signed property. It is unused in uninterrupted progress. -/
abbrev Edge := LinuxK → RunStep → OSWitness.Standard.V1ProcessFrame.Source → LinuxK → Prop

def user (main : Nat) : Edge := fun k st src l =>
  src = .user ∧ st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ k = l ∧
    SailCycleV42 Rat st.pre st.post ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2

def withAtomic (main : Nat) (atomic : Edge) : Edge := fun k st src l =>
  user main k st src l ∨ (src ≠ .user ∧ st.n = main ∧ atomic k st src l)

/-- Per-cycle user-visible byte changes at every low-half address,
including tagged twins. W is parameterized by the actual preceding steps. -/
def boundedWrites (W : List RunStep → VA → Prop) (xs : List RunStep) : Prop :=
  ∀ left st right, xs = left ++ st :: right →
    ∀ v : VA, v.getLsbD 55 = false → userMem st.pre v ≠ userMem st.post v → TagClosed (W left) v

def progress (main N : Nat) (ret : VA) (W : List RunStep → VA → Prop)
    (post : State → Prop) (k : LinuxK) (s : State) : Prop :=
  ∃ xs ks os t, PathOf (user main) k s xs ks os k t ∧ xs.length ≤ N ∧
    CardReturned ret t ∧ (∀ st ∈ xs, ¬ CardReturned ret st.pre) ∧ post t ∧ boundedWrites W xs

/-- Entry environment only. No launch history, lock or seal marker. -/
structure Environment (r : LaunchRecord) (P : VA → Prop) (k : LinuxK) (s : State) : Prop where
  level : s.regs.PSTATE.EL = 0#2
  pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs
  threads : k.threads = [r.tidOf r.main]
  signals : AllBlockableBlocked k (r.tidOf r.main)
  filter : r.fa = CertiFFI.Deploy.Seccomp.seccompFa
  installed : k.seccompFilters = [SignerV1Filter.v2Prog]
  mode : k.seccompStrict = false ∧ k.noNewPrivs = true
  quiet : LinuxQuiet (r.tidOf r.main) P k (userSide s)
  isolated : RseqCsIsolated (r.tidOf r.main) k
  registered : ∃ len sig, k.rseqReg (r.tidOf r.main) = some (r.rseqArea,len,sig) ∧
    32 ≤ len ∧ r.rseqArea.toNat % 2^56 + len ≤ 2^55
  flags : readLE (userMem s) (r.rseqArea + 16) 4 = some 0
  tagged : ∀ v, P v → ¬ InBuffersT [⟨r.vvar,vvarLen⟩] v ∧
    (∀ w, VvarByte k w → ¬ TagAlias w v) ∧ ¬ InBuffersT (linuxRseq r.rseqArea).kernelFields v

structure LArgs where
  a : CertiFFI.Programs.Signer.Spec.Secp256k1.Words
  b : CertiFFI.Programs.Signer.Spec.Secp256k1.Words
  pa : VA
  pb : VA
  ret : VA

structure XL (r : LaunchRecord) (e : LArgs) (k : LinuxK) (s : State) : Prop where
  env : Environment r (SignerFootprint r) k s
  footprint : ∀ v, InFc (r.base + ltbOff) e.pa e.pb v → SignerFootprint r v
  left : e.pa.toNat % 8 = 0
  right : e.pb.toNat % 8 = 0
  link : e.ret.toNat % 4 = 0
  stack : (abiView (userSide s)).sp.toNat % 16 = 0
  entry : CardEntryU e.a.w0.toBitVec e.a.w1.toBitVec e.a.w2.toBitVec e.a.w3.toBitVec
    e.b.w0.toBitVec e.b.w1.toBitVec e.b.w2.toBitVec e.b.w3.toBitVec
    (r.base + ltbOff) e.pa e.pb e.ret r.base ltbImg (userSide s)
  system : CardEntryS (r.base + ltbOff) e.pa e.pb s
  resident : ResidentX (r.base + ltbOff) e.pa e.pb s

/-- Full-width source result, ABI and content frame and no own byte change
at any cycle of this same uninterrupted path. -/
def LtbProgress : Prop :=
  ∀ r e k s, XL r e k s →
    progress r.main 35 e.ret (fun _ _ => False)
      (fun t => t.regs.gpr[0] = (e.a.lessThanBit e.b).toBitVec ∧
        CertiFFI.Card.CardFrame r.os.space (SignerFootprint r) (fun _ => False) 0
          k (userSide s) k (userSide t)) k s

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
