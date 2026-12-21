/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg

/-! D2907. The signing kernel calls init once and next once per attempt.
The E1 interface instead indexes a nonce call by the public counter. This
adapter does not execute previous calls again. A caller carries the state
relation across its attempt and supplies it to the next call. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg
open CertiFFI.Card.Contract
set_option autoImplicit false

def atAttempt (msg key : Bytes 32) (data : Option (Bytes 32)) (c : UInt32) : Rfc6979State :=
  advance (start (seed msg key data none)) c.toNat

/-- The public retry branch depends only on whether a candidate has
already been consumed. No equality of secret K or V fields is required. -/
theorem public_retry (msg key : Bytes 32) (data : Option (Bytes 32)) (c : UInt32) :
    (atAttempt msg key data c).retry = decide (c.toNat ≠ 0) := by
  unfold atAttempt
  generalize c.toNat = n
  cases n with
  | zero => rfl
  | succ n => rw [advance, (next_state _).1]; simp

theorem same_retry (msg key msg' key' : Bytes 32) (data data' : Option (Bytes 32))
    (c : UInt32) :
    (atAttempt msg key data c).retry = (atAttempt msg' key' data' c).retry := by
  rw [public_retry, public_retry]

variable {σ Obs : Type} {frame : FrameRel σ}
  {msg key : Bytes 32} {data : Option (Bytes 32)} {c : UInt32}
  {s t : σ} {o : Obs}

/-- Init receives the reduced message and optional data through the
mathematical seed argument of the start contract. -/
theorem ready_zero (init : Rfc6979StartContract σ Obs frame model)
    {st : Rfc6979State} (h : init.step (seed msg key data none) s t st o) :
    st = atAttempt msg key data 0 ∧ frame.rel s t :=
  ⟨init.sound _ _ _ _ _ h, init.frameKept _ _ _ _ _ h⟩

variable (gen : Rfc6979NextContract σ Obs frame model)

/-- One transition of the stateful generator, preserving its actual
observation. The output and updated state both come from the same call. -/
def indexed : NonceRfc6979Contract σ Obs frame model where
  step m k d i x y out obs :=
    i.toNat < 2^32-1 ∧ ∃ res, gen.step (atAttempt m k d i) x y res obs ∧ out = some res.1
  frameKept := by
    rintro m k d i x y out obs ⟨_, res, step, _⟩
    exact gen.frameKept _ _ _ _ _ step
  sound := by
    rintro m k d i x y nonce obs ⟨_, res, step, he⟩
    have h : res = next (atAttempt m k d i) := gen.sound _ _ _ _ _ step
    exact (Option.some.inj he).trans ((congrArg Prod.fst h).trans (candidate m k d i).symm)

/-- The same observation discharges E1's nonce step. On retry the
successor state is the one required at the next public index. -/
theorem ready_succ (hc : c.toNat < 2^32-1)
    {st : Rfc6979State} {res : Bytes 32 × Rfc6979State}
    (ready : st = atAttempt msg key data c) (h : gen.step st s t res o) :
    (indexed gen).step msg key data c s t (some res.1) o ∧
    res.1 = model.rfcNonce msg key c data none ∧
    res.2 = atAttempt msg key data (c+1) ∧ frame.rel s t := by
  subst st
  have step : (indexed gen).step msg key data c s t (some res.1) o :=
    ⟨hc, res, h, rfl⟩
  refine ⟨step, (indexed gen).sound _ _ _ _ _ _ _ _ step, ?_, gen.frameKept _ _ _ _ _ h⟩
  have succ : (c+1).toNat = c.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have resultEq : res = next (atAttempt msg key data c) := gen.sound _ _ _ _ _ h
  rw [resultEq]
  unfold atAttempt
  rw [succ, advance]

/-- Compose the initial two calls. The initialization and generation
observations stay separate, and the generator state is ready for attempt 1. -/
theorem first_call (init : Rfc6979StartContract σ Obs frame model)
    {mid : σ} {st : Rfc6979State} {res : Bytes 32 × Rfc6979State} {oi : Obs}
    (h0 : init.step (seed msg key data none) s mid st oi)
    (h1 : gen.step st mid t res o) :
    (indexed gen).step msg key data 0 mid t (some res.1) o ∧
    res.1 = model.rfcNonce msg key 0 data none ∧
    res.2 = atAttempt msg key data 1 ∧ frame.rel s t := by
  obtain ⟨ready, kept⟩ := ready_zero init h0
  obtain ⟨step, output, afterStep, kept'⟩ := ready_succ gen (by decide) ready h1
  exact ⟨step, output, afterStep, frame.trans kept kept'⟩

/-- Neither a counter wrap nor a failure fabricated at the nonce
boundary can occur in an indexed step. -/
theorem indexed_domain {out : Option (Bytes 32)}
    (step : (indexed gen).step msg key data c s t out o) :
    c.toNat < 2^32-1 ∧ out = some (model.rfcNonce msg key c data none) := by
  obtain ⟨bound, res, ran, rfl⟩ := step
  exact ⟨bound, congrArg some (ready_succ gen bound rfl ran).2.1⟩

end CertiFFI.Programs.Signer.Function.Card.EcdsaSign.Drbg
end
