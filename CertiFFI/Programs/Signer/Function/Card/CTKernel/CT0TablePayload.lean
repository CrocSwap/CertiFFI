/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TablePath

/-! Only the output address, stack slot, table cursor and return address
are recovered. The requested digit and the selected bytes remain secret. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk.Listing CT0Route CT0Plan CT0LabelPlan CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtTableSelect CtTableSelectRoute IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

structure Public where
  page : BitVec 64
  table : BitVec 64
  out : BitVec 64
  sp : BitVec 64

def Public.row (b : Public) (i : Nat) := b.table + BitVec.ofNat 64 (72 * i)

def Public.payload (b : Public) (c : Context) (P : State → Prop) : Payload where
  inv := reached P
  value a _ :=
    if a = 4 then b.page else if a = 5 then b.table else if a = 8 then b.out else
    if a = 1309 then c.ret else if (a-17)%86 = 0 then b.sp - 120#64 else
    if (a-18)%86 = 0 then b.row ((a-18)/86) else b.row ((a-99)/86+1)

structure Recovery (c : Context) (b : Public) (P : State → Prop) : Prop where
  page : ∀ s, reached P 4 s → s.regs.gpr[21] = b.page
  table : ∀ s, reached P 5 s → s.regs.gpr[21] = b.table
  out : ∀ s, reached P 8 s → s.regs.gpr[19] = b.out
  slot : ∀ i, i < 15 → ∀ s, reached P (start i+2) s → s.regs.gpr[0] = b.sp - 120#64
  src : ∀ i, i < 15 → ∀ s, reached P (start i+3) s → s.regs.gpr[1] = b.row i
  next : ∀ i, i < 15 → ∀ s, reached P (resume i+2) s → s.regs.gpr[21] = b.row (i+1)
  lr : ∀ s, reached P 1309 s → s.regs.gpr[30] = c.ret

variable {c : Context} {b : Public} {P : State → Prop}

private theorem rowValues (i : Nat) (hi : i < 15) (r : Fin 31) :
    let v := (b.payload c P).value
    v (start i+2) r = b.sp - 120#64 ∧ v (start i+3) r = b.row i ∧
    v (resume i+2) r = b.row (i+1) := by
  dsimp only [Public.payload,resume,start]
  constructor
  · repeat' first | rfl | split | omega
  constructor
  · repeat' first | rfl | split | omega | (apply congrArg b.row; omega)
  · repeat' first | rfl | split | omega | (apply congrArg b.row; omega)

theorem Recovery.holds (h : Recovery c b P) :
    (b.payload c P).holds labels (path c) = reached P := by
  apply recovery (sites := [(3,21),(4,21),(7,19),(16,0),(17,1),(23,21),(29,30)])
    (by decide +kernel) rfl
  intro a k y n visit r ok s hs
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at ok
  cases position visit with
  | init j hj =>
    rcases ok with ⟨rfl,hr⟩ | ⟨rfl,hr⟩ | ⟨rfl,hr⟩ | rest
    · rw [show r = ⟨21,by decide⟩ from Fin.ext hr]; exact h.page s hs
    · rw [show r = ⟨21,by decide⟩ from Fin.ext hr]; exact h.table s hs
    · rw [show r = ⟨19,by decide⟩ from Fin.ext hr]; exact h.out s hs
    · omega
  | setup i j hi hj =>
    have val := rowValues (b := b) (c := c) (P := P) i hi r
    rcases (show (j = 1 ∧ r.val = 0) ∨ (j = 2 ∧ r.val = 1) by omega) with ⟨rfl,hr⟩ | ⟨rfl,hr⟩
    · rw [val.1,show r = ⟨0,by decide⟩ from Fin.ext hr]; exact h.slot i hi s hs
    · rw [val.2.1,show r = ⟨1,by decide⟩ from Fin.ext hr]; exact h.src i hi s hs
  | update i j hi hj =>
    have val := rowValues (b := b) (c := c) (P := P) i hi r
    obtain rfl : j = 1 := by omega
    rw [val.2.2,show r = ⟨21,by decide⟩ from Fin.ext (by change r.val = 21; omega)]
    exact h.next i hi s hs
  | finish j hj =>
    obtain rfl : j = 3 := by omega
    rw [show r = ⟨30,by decide⟩ from Fin.ext (by change r.val = 30; omega)]
    exact h.lr s hs
  | _ => omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
