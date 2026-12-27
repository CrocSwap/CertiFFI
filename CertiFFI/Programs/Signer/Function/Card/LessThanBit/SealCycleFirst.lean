/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPos
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleIndex

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

variable {seq : List RunStep} {i n : Nat} {st : RunStep} {P : CycleProj} {x : RealRun} {r : VA}
  (recAt : ∀ j u, seq[j]? = some u → u.kind = .cycle → Recorded P x seq j u)
include recAt

/-- The recorded first hit lies at this raw cycle exactly when the pre-state
has the marker PC and all earlier cycles in the sequence miss it. -/
theorem atCycle (hi : seq[i]? = some st) (hc : st.kind = .cycle) :
    sealPos P r x = some (cycleIdx seq i) ↔
      st.pre.regs._PC = r ∧
      ∀ j u, j < i → seq[j]? = some u → u.kind = .cycle → u.pre.regs._PC ≠ r := by
  obtain ⟨c,obs,pre,_⟩ := recAt i st hi hc
  have pc : st.pre.regs._PC = c.pc := by rw [pre]; rfl
  rw [sealPos_eq_some_iff]
  constructor
  · rintro ⟨⟨d,hd,hpc⟩,before⟩
    obtain rfl := Option.some.inj (obs.symm.trans hd)
    refine ⟨pc.trans hpc,?_⟩
    intro j u lt hj hu eq
    obtain ⟨b,ob,pu,_⟩ := recAt j u hj hu
    rw [pu] at eq
    exact before _ (strict hj hu lt) b ob eq
  · rintro ⟨here,earlier⟩
    refine ⟨⟨c,obs,pc.symm.trans here⟩,?_⟩
    intro m lt d hd hp
    obtain ⟨j,u,lj,hj,hu,idx⟩ := locate lt
    obtain ⟨b,ob,pu,_⟩ := recAt j u hj hu
    rw [idx] at ob
    obtain rfl := Option.some.inj (ob.symm.trans hd)
    apply earlier j u lj hj hu
    rw [pu]
    exact hp

/-- A recorded marker has an actual cut precisely within the recorded
prefix of the execution. The sequence fixes the pre-state including memory. -/
theorem cut {c : CycleObs} (hit : sealPos P r x = some n) (obs : P.obs x n = some c) :
    n < cycleIdx seq seq.length ↔
    ∃ i st, seq[i]? = some st ∧ st.kind = .cycle ∧ cycleIdx seq i = n ∧
      st.pre = c.start ∧ st.pre.regs._PC = r ∧
      ∀ j u, j < i → seq[j]? = some u → u.kind = .cycle → u.pre.regs._PC ≠ r := by
  constructor
  · intro bound
    obtain ⟨j,u,_,hj,hu,idx⟩ := locate bound
    obtain ⟨b,ob,pu,_⟩ := recAt j u hj hu
    rw [idx] at ob
    obtain rfl := Option.some.inj (ob.symm.trans obs)
    exact ⟨j,u,hj,hu,idx,pu,(atCycle recAt hj hu).mp (by rw [idx]; exact hit)⟩
  · rintro ⟨j,u,hj,hu,rfl,_⟩
    exact strict hj hu (List.getElem?_eq_some_iff.mp hj).choose

/-- A miss excludes marker cycles everywhere in the actual sequence. -/
theorem miss (noneAt : sealPos P r x = none) (hi : seq[i]? = some st)
    (hc : st.kind = .cycle) : st.pre.regs._PC ≠ r := by
  obtain ⟨c,obs,pre,_⟩ := recAt i st hi hc
  rw [pre]
  exact (sealPos_eq_none_iff.mp noneAt) _ c obs

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
