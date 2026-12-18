module
public import Bridge
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Release.Export.LtbSealIrqWitness
namespace TagTest

def qPre : State :=
  { stQ with mem := (((stQ.mem.insert 0x20160 255).insert 0x20161 255).insert
    0x20162 255).insert 0x20163 255 }
