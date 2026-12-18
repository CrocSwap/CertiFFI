/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.SveV1.R
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22

public section
open IsaWitness.ModelIface.Model
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.UserView

set_option autoImplicit false
variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}
open IsaWitness.Std.Translate

@[expose] def FetchedMemory (c : Translate.Cfg) (s t : State) : Prop :=
  ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
    t.mem = applyUpdate c.ee s.mem u

end CertiFFI.Card.Rules.Std.SveV1
