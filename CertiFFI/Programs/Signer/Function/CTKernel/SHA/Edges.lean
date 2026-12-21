/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Payload
public import CertiFFI.Card.Walk.Snapshot

/-! The invariant shared by generated HMAC and nonce byte-copy regions.
The positive-length hypothesis leaves any zero-length skip to the caller. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false

structure Registers where
  src : Fin 31
  dst : Fin 31
  count : Fin 31
  tmp : Fin 31

structure Loop (r : Registers) (init : StateSnap) {n : Nat} (b : Bytes n)
    (k : Nat) (t : StateSnap) : Prop where
  cursor : Cursor init.g[r.src.val] init.g[r.dst.val] b 0 k t.V
    t.g[r.src.val] t.g[r.dst.val] t.g[r.count.val]
  stack : t.sp = init.sp
  saved : ∀ j : Fin 31, j.val ≠ r.src.val → j.val ≠ r.dst.val → j.val ≠ r.count.val →
    j.val ≠ r.tmp.val → t.g[j.val] = init.g[j.val]
  memory : ∀ q : BitVec 64, (∀ i : Fin n, q ≠ init.g[r.dst.val] + BitVec.ofNat 64 i.val) →
    t.V q = init.V q

variable {r : Registers} {init : StateSnap} {n : Nat} {b : Bytes n} {E : Env} {s₀ : State}
  {pc next : BitVec 64}

theorem Loop.start (buf : Buffer init.V init.g[r.src.val] b)
    (count : (init.g[r.count.val].setWidth 32).toNat = n) :
    Loop r init b 0 init :=
  ⟨Cursor.beginLoop buf _ _ count, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem Loop.finish {t : StateSnap} (h : Loop r init b n t) :
    Buffer t.V init.g[r.dst.val] b :=
  copied h.cursor.progress

structure Edges (E : Env) (s₀ : State) (pc next : BitVec 64)
    (r : Registers) (init : StateSnap) {n : Nat} (b : Bytes n) : Prop where
  back : ∀ k, k < n - 1 → Contract E pc pc (holds s₀ (Loop r init b (n - 1 - (k+1))))
    (holds s₀ (Loop r init b (n - 1 - k)))
  exit : Contract E pc next (holds s₀ (Loop r init b (n - 1))) (holds s₀ (Loop r init b n))

theorem edges (positive : 0 < n) (a : Access E s₀ init.g[r.src.val] init.g[r.dst.val] n)
    (out : StateSnap → BitVec 8 → StateSnap)
    (flags : StateSnap → BitVec 8 → BitVec 4) (ok : StateSnap → BitVec 8 → Prop)
    (payload : ∀ t d, let u := out t d
      Payload E s₀ t.V t.g[r.src.val] t.g[r.dst.val] t.g[r.count.val] d (ok t d)
        u.V u.g[r.src.val] u.g[r.dst.val] u.g[r.count.val] (flags t d))
    (stack : ∀ t d, (out t d).sp = t.sp)
    (saved : ∀ t d (j : Fin 31), j.val ≠ r.src.val → j.val ≠ r.dst.val → j.val ≠ r.count.val →
      j.val ≠ r.tmp.val → (out t d).g[j.val] = t.g[j.val])
    (taken : ∀ t d, ok t d → condHolds 1#4 (flags t d) = true →
      Contract E pc pc (atSnap s₀ t) (atSnap s₀ (out t d)))
    (fall : ∀ t d, ok t d → condHolds 1#4 (flags t d) = false →
      Contract E pc next (atSnap s₀ t) (atSnap s₀ (out t d))) :
    Edges E s₀ pc next r init b := by
  have update (i : Fin n) (t : StateSnap) (h : Loop r init b i.val t) :
      let d := (byte b i).toBitVec
      ok t d ∧ Loop r init b (i.val+1) (out t d) ∧
      condHolds 1#4 (flags t d) = (n - (i.val+1) != 0) := by
    let d := (byte b i).toBitVec
    have p := payload t d
    obtain ⟨ready,cur,flag⟩ := Payload.advance i p h.cursor a
    refine ⟨ready, ⟨cur, (stack t d).trans h.stack, ?_, ?_⟩, flag⟩
    · intro j s w c x
      exact (saved t d j s w c x).trans (h.saved j s w c x)
    · intro q outside
      rw [p.store, put_other _ _ (by rw [h.cursor.target]; exact outside i)]
      exact h.memory q outside
  constructor
  · intro k hk
    apply fromHolds
    intro t h
    let i : Fin n := ⟨n - 1 - (k+1), by omega⟩
    obtain ⟨ready,post,flag⟩ := update i t h
    rw [show n - 1 - k = i.val+1 by dsimp [i]; omega]
    exact establish (taken t _ ready (flag.trans (by simp [i]; omega))) post
  · apply fromHolds
    intro t h
    let i : Fin n := ⟨n - 1, by omega⟩
    obtain ⟨ready,post,flag⟩ := update i t h
    have last : i.val+1 = n := by dsimp [i]; omega
    rw [last] at post flag
    exact establish (fall t _ ready (flag.trans (by simp))) post

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy
end
