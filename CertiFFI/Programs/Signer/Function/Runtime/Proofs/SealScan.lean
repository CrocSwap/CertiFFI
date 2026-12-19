/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealAllocDefs

@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi

/-- Reuse on each level. A missing word always fails. Only an actual zero
pointer skips the subtree. The indices include holes and trailing slots. -/
def table (v : View) (p : VA) (len : Nat) (next : VA → Bool) : Bool :=
  (List.range len).all fun i =>
    (read64 v (addr p (8 * i))).any fun w => w == 0 || next w

/-- The full owner word includes the flag bits. -/
def owners (v : View) (tls : VA) (n : Nat) (l2 : VA) : Bool :=
  table v l2 n fun page => read64 v page == some tls

def tables (L : AllocLayout) (v : View) (tls : VA) : Bool :=
  (read64 v L.pageMap).any fun root =>
    root != 0 && table v root L.l1Len (owners v tls L.l2Len)

/-- The caller fixes the layout from the image before checking a single view. -/
def check (L : AllocLayout) (v : View) (tls : VA) : Bool :=
  tables L v tls && L.abandoned.all (fun a => read64 v a == some 0)

end CertiFFI.Programs.Signer.Runtime.T3.Scan
