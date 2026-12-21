/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedSpan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Transport

/-! The interface between generated timed routes and callers. A child returns
to its own BL continuation. Its cycles and public PCs refer to the same lock. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
open CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.TwoRunTable CertiFFI.Card.Walk.CT1Lift
open IsaWitness.Std.TwoRun CT0Route CT0Timed
set_option autoImplicit false

structure Certified (c : Context) (t : Text) (p q : Point) (n : Nat) where
  cert : CT0FnCert [t] (p.lab c) (q.lab c)
  steps : cert.lock.steps = n
  visible : Visible cert.lock

variable {c : Context} {p q r : Point} {t caller : Text} {n cycles i : Nat}

def ofTimed {route : Route c t 0 t.count} (ct : CT1ListingSpec t)
    (h : Timed route p q cycles) (len : cycles = n) : Certified c t p q n :=
  ⟨route.cert ct h.input,h.exactTime.steps.trans len,
    route.cert_visible ct h.input h.exactTime.calls⟩

/-- Project the root listing of a multi-list certificate after adapting its endpoints
to the caller's reached states. Interior labels retain the original invariants. -/
def ofCaller {ts : List Text} {A B : SLab} (f : CT0FnCert ts A B) (root : t ∈ ts)
    (h : Transport c p q f.lock) (vis : Visible f.lock) (len : f.lock.steps = n) :
    Certified c t p q n :=
  ⟨⟨ct1KernelCert_singleton (f.ct1.allSpec t root),h.schedule⟩,len,h.visible vis⟩

/-- The extra cycles at a call are the entire child's execution including RET. -/
theorem invoke (site : Call c caller i t p q)
    (child : Certified (c.child caller i) t q r n) :
    Exact (site.invoke child.cert) (1 + n) :=
  ⟨congrArg (1 + ·) child.steps,child.visible⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
end
