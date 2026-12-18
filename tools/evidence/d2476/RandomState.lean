module
public import IsaWitness.Release.Export.IscVarWStart
public import OSWitness.Contract.Event
public import OSWitness.Linux.Calls.B2Witness
public import OSWitness.Linux.OS
public import OSWitness.Linux.LaunchWitness
/-! D2476. A one-byte getrandom call in the writable IscVarW model.
The machine states supply the user sides of the call, including X8, X0 and X1.
The page is synthetic and at VA zero. No claim about a Linux launch or an SVC cycle. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Release.Export.IscVarW
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
namespace RandomTest
set_option autoImplicit false

def buf : VA := 0x160#64
def twin : VA := 0x0100000000000160#64
def ws : List Buffer := [⟨buf, 1⟩]

def before : State :=
  { stS with regs := { stS.regs with
    gpr := ((stS.regs.gpr.set 8 278#64).set 1 1#64).set 0 buf } }

def finish (s : State) : State :=
  { s with regs := { s.regs with gpr := s.regs.gpr.set 0 1#64 }
           mem := s.mem.insert 0x20160 0xa5#8 }

abbrev after := finish before
def u := userSide before
def v := userSide after

/-- Old rule from ce9a23d, OSWitness/Contract/Effects.lean. -/
def oldMemConfinedRes (bs : List Buffer) (m m' : VA → Option (BitVec 8)) : Prop :=
  ∀ va, ¬ InBuffers bs va → m' va = m va ∨ m va = none ∨ m' va = none

def k : LinuxK :=
  let init := (Classical.choose_spec B5Witness.linuxLaunch_init_admits).choose
  { init with threads := [1], owner := fun _ => some 1, syncSet := fun _ => False,
              seccompStrict := false, seccompFilters := [],
              regions := fun x => if x.toNat % 2^56 < 4096 then
                some ⟨⟨true, true, true⟩, .anon⟩ else none }

def os := linuxOS 0x7fff00000000#64 0x7fff00004000#64 (fun _ _ _ => .allow)
def input : CallInput LinuxK Nat := ⟨callArgs u, u, k, 1⟩
def effect : CallEffect LinuxK := ⟨.ok 1, ws, [], k, none⟩
