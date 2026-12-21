/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedTransport
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine OSWitness.Standard
open EntryCT0
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable (i : Fin 2) {v : VA}

private theorem bootViews {w x : Bool} (h : pageClass (page v) = some (w,x)) :
    el0ReadPA? cs v = some (pa v) ∧
    el0Write? cs v = (if w then some (pa v,none) else none) ∧
    userMem cs v = cs.mem.get? (pa v) := by
  have l := mapped_low (mapped_of_page h)
  have eq : untag v = v.toNat := Nat.mod_eq_of_lt (by omega)
  have hv : untag v < 2^31 := by omega
  have ep : vpn v * 4096 = page v := by rw [vpn,eq]; rfl
  obtain ⟨rd,wr,_,mem⟩ := views (bt := .ctKernel) hv (ep.symm ▸ h : pageClass (vpn v * 4096) = some (w,x))
  rw [physAt,eq] at rd wr mem
  exact ⟨rd,wr,mem⟩

theorem readMapped (h : mapped v) : userMem (state i) v = (state i).mem.get? (pa v) := by
  obtain ⟨⟨w,x⟩,p⟩ := Option.isSome_iff_exists.mp h
  have rd := (readPA i v).trans (bootViews p).1
  exact ((accessOK i (scope := fun _ => True)).read _ _ trivial rd).2

theorem readOutside (h : mapped v) (hk : ¬ descriptor.key.contains (pa v))
    (hm : ¬ msgBuffer.contains (pa v)) : userMem (state i) v = userMem cs v := by
  obtain ⟨⟨w,x⟩,p⟩ := Option.isSome_iff_exists.mp h
  rw [readMapped i h,outside i hk hm,(bootViews p).2.2]

theorem writePA (h : ctWriteScope args v) : Leak.el0WritePA? (state i) v = some (pa v) := by
  have pageRw : pageClass (page v) = some (true,false) :=
    h.elim witness_stack_rw witness_out_rw
  unfold Leak.el0WritePA?
  rw [write,(bootViews pageRw).2.1]
  rfl

theorem rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (state i) := by
  intro x y c p hc hr a ha j hj
  rw [cfg] at hc
  rw [readPA] at hr
  rw [translation i hc] at ha
  exact readDescDisjoint (bt := .ctKernel) x y c p hc hr a ha j hj

theorem userMap_eq (v : VA) : userMap (state i) v = userMap cs v := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp (ram.cfg v)
  have r : UserTranslation.readTranslation (state i) v = UserTranslation.readTranslation cs v := by
    unfold UserTranslation.readTranslation
    simp only [cfg,h,Option.map_some,translation i h]
  have f : UserTranslation.fetchTranslation (state i) v = UserTranslation.fetchTranslation cs v := by
    unfold UserTranslation.fetchTranslation
    simp only [cfg,h,Option.map_some,translation i h]
  unfold userMap
  simp only [readTranslation,fetchTranslation,r,f,readPA,write,fetchPA]

private theorem secretBoot (q : Nat) : ctSignSec args (state i) q ↔ ctSignSec args cs q := by
  unfold ctSignSec
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  apply exists_congr
  intro c
  rw [cfg]
  apply and_congr_right
  intro hc
  rw [translation i hc]

theorem secret_eq (j : Fin 2) : ctSignSec args (state i) = ctSignSec args (state j) := by
  funext q
  exact propext ((secretBoot i q).trans (secretBoot j q).symm)

private theorem secretOfRead {s : State} {x : VA} {p : Nat} (hx : ctSignSecretVA args x)
    (rd : el0ReadPA? s x = some p) : ctSignSec args s p := by
  refine ⟨x,hx,?_⟩
  unfold el0ReadPA? at rd
  obtain ⟨c,hc,r⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨⟨q,u⟩,ok,eq⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨c,hc,q,u,ok,Option.some.inj eq⟩

private theorem keyIndex (q : Nat) (h : 0x420010000 ≤ q ∧ q < 0x420010020) :
    ∃ j < 32, pa (args.sk + BitVec.ofNat 64 j) = q := by
  have check : ∀ j : Fin 32, pa (args.sk + BitVec.ofNat 64 j.val) = 0x420010000 + j.val :=
    by decide +kernel
  have bound : q - 0x420010000 < 32 := by omega
  exact ⟨_,bound,(check ⟨_,bound⟩).trans (Nat.add_sub_of_le h.1)⟩

theorem secretCover (q : Nat) (h : descriptor.key.contains q) : ctSignSec args (state i) q := by
  apply (secretBoot i q).mpr
  change 0x420010000 ≤ q ∧ q < 0x420010020 at h
  obtain ⟨j,hj,eq⟩ := keyIndex q h
  let x := args.sk + BitVec.ofNat 64 j
  have hm := witness_in_mapped (va := x) (.inl ⟨j,hj,rfl⟩)
  obtain ⟨⟨w,b⟩,p⟩ := Option.isSome_iff_exists.mp hm
  have rd := (bootViews p).1
  exact secretOfRead (x := x) (.inl ⟨j,hj,rfl⟩) (rd.trans (congrArg some eq))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
