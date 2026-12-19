/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Body
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.Spec
/-! The warm path's seven stores. The counter is the low half of the thread pair. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc Rep

def prefixMap (M : Mach) (sp tls : BitVec 64) : ByteMap :=
  let pair := M.gpr[30] ++ M.gpr[29]
  writeLE (writeLE (writeLE M.mem (sp - 32#64) 16 (pair.cast (by decide)))
    (sp - 16#64) 8 M.gpr[19]) (tls + 32#64) 8 ((threadPair M tls).truncate 64 + 1#64)

def warmMap (M : Mach) (sp tls : BitVec 64) : ByteMap :=
  let p := page M tls
  let b := readLE M.mem (p + 8#64) 8
  bodyMap (prefixMap M sp tls) p b (readLE M.mem b 8)
    (readLE M.mem (p + 16#64) 4) ((inputSize M).truncate 16)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
