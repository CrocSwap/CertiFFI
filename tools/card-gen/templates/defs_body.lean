/-- Byte `i` of the card's word `j`. -/
def cb (j i : Nat) : BitVec 8 := (words j).extractLsb' (8 * i) 8

/-- The card's {NB} code bytes at `base`, readable with the image's values and fetchable. -/
def CodeImage (base : BitVec 64) (s : State) : Prop :=
  ∀ j, j < {N} → IsaWitness.Release.Export.CodeFetchView.CodeAtPC s
    (base + BitVec.ofNat 64 (4 * j)) (cb j 0) (cb j 1) (cb j 2) (cb j 3)

/-- **The view facts of an LDP site** at the cycle start `u`, for the 16 bytes at `va` holding
`lo`, `hi` (little-endian): read/descriptor separation (D-READDESCDISJ), the bytes EL0-readable
with those values, a Normal leaf per byte (D-NORMALLEAF), and no wrap below bit 55. -/
def LdpView (va lo hi : BitVec 64) (u : State) : Prop :=
  IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u ∧
  (∀ i < 16, Translate.el0ReadByte? u (va + BitVec.ofNat 64 i) =
    some ((pair16 lo hi).extractLsb' (8 * i) 8)) ∧
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)) ∧
  va.toNat + 16 ≤ 2 ^ 55

{LDPSITE}
{SITE}
/-- The rebuild's remaining start facts for word `k` at `u` (with `Ready`'s S3 fields, exactly
`S3Rebuild.Start` at `u`): retry scope, kept readiness, user state, the fetch of `words k`, the EL0
fetch word in the code view (`fetchWord_of_code`), PC alignment, `BTypeNext = 0` (every
instruction end resets it; the BTYPE carry needs it), and the fetch configuration output size
below 56 bits (the next word's `hcfg`, `SvebM1b.hcfg_next`), and `PSTATE.BTYPE = 0` (the site
facts need it; a card cycle ends with it, env steps and resumes keep the registers). -/
def StartX (k : Nat) (u : State) : Prop :=
  S3RetryScope real @LandScopeQ357S inv u ∧ CycleReadyKept u ∧
    IsaWitness.Release.Export.CycleKeepsUserOk.userP u ∧
    (∃ sF, __FetchInstr u.regs._PC u = .ok (.__A64, words k) sF) ∧
    fetchWord? u u.regs._PC = some (words k) ∧ u.regs._PC.toNat % 4 = 0 ∧
    Register.BTypeNext.get u.regs = 0#2 ∧
    (∀ c, Translate.cfgAt u u.regs._PC = some c → c.oaBits < 56) ∧
    u.regs.PSTATE.BTYPE = 0#2

/-- The cycle-start bundle for word `k` at `u`: the S3 hypotheses, the fetched word (any fetch at
the PC returns `words k`: `hfw_of_codeAt` gives it from the code bytes in the view), EL0, the site
facts. -/
def Ready ({P} : BitVec 64) (k : Nat) (u : State) : Prop :=
  ∃ (c0 : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧ CfgScope u ∧
    WitnessedRetry inv u c0 acc ∧ S3RunScope real @LandScopeQ357S inv u ∧
    (∀ w' sF, __FetchInstr u.regs._PC u = .ok (.__A64, w') sF → w' = words k) ∧
    u.regs.PSTATE.EL = 0#2 ∧
    Site {P} k u ∧ StartX (real := real) inv k u

/-- The body invariant at index `k`. -/
def Inv ({P} : BitVec 64) (g0 : Rs) (k : Nat) (s : State) : Prop :=
  track s.regs.gpr = run {P} g0 k ∧ Ready I hI (real := real) inv {P} k (seeReset s)
