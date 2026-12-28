/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0InnerPrivate
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RedirectSetup
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.RedirectShared
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPlacement

/-! Start a standalone function at a placed instruction, with the selected
return address in LR. Only the PC, SP and GPRs change. The caller supplies
the layout of arguments and proves the function's individual precondition. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open EntryCT0 CT0Route CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000

attribute [local instance] Load.signed

structure FunctionEntry (ret : VA := args.ret) where
  pc : VA
  sp : VA
  gpr : Vector VA 31
  placed : ∃ w, (imageEnv layout args image).code pc w
  lr : gpr[30] = ret

namespace FunctionEntry
abbrev env [Load] := imageEnv Load.layout args image
def scope [Load] (q : VA) := ctInnerStack (args.sp0 - 32#64) q ∨ ctRodataScope Load.layout q

variable {ret : VA} (e : FunctionEntry ret) (i : Fin 2)

def start := redirectAt (state i) e.pc e.gpr e.sp
def context : Context := ⟨base,ret,ctSignSec args (state i),(e.start i).regs⟩

theorem link : (e.start i).regs.gpr[30] = ret := e.lr

theorem front : Walks (seeReset (state i)) (seeReset (e.start i)) :=
  .snoc (.refl _) (redirectHop _ _ _ _)

theorem initial : At env e.pc (e.start i) := by
  obtain ⟨_,hw⟩ := e.placed
  exact atRedirect i _ _ _ hw

theorem setup : Setup (e.context i).r0 (seeReset (e.start i)) :=
  setupRedirectAt i _ _ _

theorem stack : CalleeFrame.ByteBudget env (e.start i) (args.sp0 - 4128#64) 4128 :=
  ((x i).stack (acc i) (E := env) rfl).carry (e.front i)

theorem privacy (q : VA) (h : scope q) (w : TagClosed env.writes q) :
    Destination (fun pa => ¬ (e.context i).sec pa) (seeReset (e.start i)) q 1 :=
  innerPrivate i (e.front i) q h w

end FunctionEntry
end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
