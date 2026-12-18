module
public import Old
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs
public import QPre
public import OSWitness.Standard.V1Call
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open CertiFFI.Programs.Signer.Runtime IsaWitness.Release.Export.LtbSealIrqWitness
namespace TagTest

/-- Synthetic, aligned word in the spare part of stQ's sole page. No Linux launch claim. -/
def baseVA : VA := 0x160#64
def aliasVA : VA := baseVA + 0x0100000000000000#64
def recQ : LaunchRecord where
  vvar := baseVA
  vdso := baseVA + 0x4000#64
  fa := fun _ _ _ => .allow
  base := 0
  stackLo := 0x7fffeffff000#64
  stackHi := 0x7ffff0000000#64
  rseqArea := 0x140#64
  main := 0
  tidOf := id

def u : UserSide := userSide qPre
def uNext : UserSide := userSide stQ
