module
public import RandomMemory
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
namespace RandomTest
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem fixed : MemConfinedRes ws u.mem v.mem :=
  fun x h => Or.inl (confined x h)

theorem outside : ¬ InBuffers ws twin := by
  rintro ⟨b, hb, j, hj, e⟩
  obtain rfl := List.mem_singleton.mp hb
  change j < 1 at hj
  obtain rfl : j = 0 := by omega
  exact absurd e (by decide)

theorem oldFails : ¬ oldMemConfinedRes ws u.mem v.mem := by
  intro h
  have bad := h twin outside
  rw [(changed atBuf.2.1).1, (changed atBuf.2.1).2] at bad
  contradiction

/-- The raw content clause of CallOutcome.done also fails on the same state. -/
theorem oldContentFails :
    ¬ (∀ x, ¬ InBuffers effect.writes x → ¬ InBuffers effect.mapEdits x →
      space.content effect.k' v x = space.content k u x) := by
  intro h
  have bad := h twin outside (by rintro ⟨_, h, _⟩; cases h)
  unfold AddrSpaceSpec.content at bad
  rw [(changed atBuf.2.1).1, (changed atBuf.2.1).2] at bad
  change some 0xa5#8 = some 0#8 at bad
  contradiction

theorem admitted : getrandomRow input (.done effect v) := by
  have h := B2Witness.getrandomRow_admits input 1#64 (by
    change 1 ≤ (callArgs u 1).toNat
    rw [arg1]
    decide) v ret (by
      change MemConfinedRes [⟨callArgs u 0, (callArgs u 1).toNat⟩] u.mem v.mem
      rw [arg0, arg1]
      exact fixed) mapEq
  change getrandomRow input (.done ⟨.ok 1, [⟨callArgs u 0, (callArgs u 1).toNat⟩],
    [], k, none⟩ v) at h
  rw [arg0, arg1] at h
  exact h

theorem framed : effect.FramedSsbs u v := by
  rcases admitted with ⟨e, w, eq, _, _, h, _⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
  exact h.2

theorem result :
    os.CallOutcome u k (1 : Nat) (.done effect v)
      (.block (os.threads.save k (1 : Nat) v.regs)) := by
  refine ⟨framed, fun _ _ => rfl, ?_, Or.inr (Or.inl rfl)⟩
  intro x hx _
  change space.content k v x = space.content k u x
  unfold AddrSpaceSpec.content
  rw [confined x hx]

theorem caller : os.CallGuarantee k (1 : Nat) (callNr u) (callArgs u) :=
  fun _ _ => Or.inl ⟨rfl, fun h => h⟩

theorem svc : os.SvcEvent u k (1 : Nat) (.block (os.threads.save k (1 : Nat) v.regs)) := by
  have allow : os.calls.seccomp k (callNr u) (callArgs u) = .allow := rfl
  have nr : callNr u ≠ os.calls.nrSigreturn := by rw [number]; decide
  have row : os.calls.row (callNr u) = some getrandomRow := by rw [number]; rfl
  unfold OSContract.SvcEvent
  rw [allow]
  dsimp only
  rw [ite_eq_right nr, row]
  exact ⟨.done effect v, admitted, result⟩
