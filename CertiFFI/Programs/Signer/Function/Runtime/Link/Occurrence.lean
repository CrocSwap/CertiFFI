/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.Segments
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame

theorem aligned (n : Nat) {s xs u} (p : Steps s xs u) :
    Aligned (edges n u xs) (fun i => ((labels n (edges n u xs))[i]?).join) := by
  induction p with
  | nil => simp [Aligned,edges]
  | @cons s t u xs cyc post log tail ih =>
    rw [edges,head tail]
    intro i a h
    cases i with
    | zero =>
      change some _ = some a at h
      cases Option.some.inj h
      refine ⟨_,rfl,rfl,?_⟩
      change t = {t with mem := replayWrites (suffix s t) s.mem}
      rw [← log.replay]
    | succ i => exact ih i a h

theorem own (n : Nat) {xs u i} (h : i ≤ xs.length) :
    ownIdx n (edges n u xs) i = i := by
  rw [ownIdx,List.filter_eq_self.mpr,List.length_take,count,Nat.min_eq_left h]
  intro st hm
  obtain ⟨a,b,_⟩ := cyclesOnly _ _ _ _ (List.mem_of_mem_take hm)
  simp [a,b]

theorem occurrence (n : Nat) (k : LinuxK) {s xs u i a b} (p : Steps s xs u)
    (pre : sufPrev n s (edges n u xs) i = some a)
    (post : (threadStates (edges n u xs) n)[i]? = some b) :
    let seq := edges n u xs
    let ks := List.replicate (xs.length+1) k
    let os := labels n seq
    ∃ st c, seq[i]? = some st ∧ st.n = n ∧ st.env = false ∧
      st.kind = .cycle ∧ ownIdx n seq i = i ∧ st.pre = a ∧ st.post = b ∧
      ks[i]? = some k ∧ ks[i+1]? = some k ∧
      (os[i]?).join = some c ∧ (cycles seq (fun j => (os[j]?).join))[cycleIdx seq i]? = some c := by
  rw [threadStates,asList,List.getElem?_map] at post
  cases h : (edges n u xs)[i]? with
  | none => simp [h] at post
  | some st =>
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp h
    have mem := List.getElem_mem lt
    rw [eq] at mem
    rw [count] at lt
    obtain ⟨hn,he,hc⟩ := cyclesOnly n u xs st mem
    rw [h] at post
    refine ⟨st,label n st,h,hn,he,hc,own n (Nat.le_of_lt lt),
      Option.some.inj ((beforeEdge n p h).symm.trans pre),Option.some.inj post,?_,?_,?_,?_⟩
    · simp [show i < xs.length+1 by omega]
    · simp [lt]
    · simp [labels,h]
    · rw [(aligned n p).atCycle h hc]
      simp [labels,h]

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
