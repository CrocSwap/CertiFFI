set -eu
P=~/fleet/sprint/pipeline-scratch; W=$P/phasec-pf; cd $W; mkdir -p .scratch
cat > .scratch/Ax.lean <<'LEAN'
import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts
open CertiFFI.Programs.Signer.Runtime.SignerFacts
#print axioms lessThanBit_ok
#print axioms isCanonical_ok
#print axioms lessThanBit_code
#print axioms isCanonical_code
-- STEP A is behaviour-preserving: the named fields are the old literals (by rfl)
example : lessThanBit.entryOff = 0x12e140 ∧ lessThanBit.sealOff = 0x12e91c ∧
    lessThanBit.span = 0x4b0858 ∧ lessThanBit.card.entry = 0x1a5240 ∧
    isCanonical.card.entry = 0x1b8e38 := ⟨rfl, rfl, rfl, rfl, rfl⟩
example : lessThanBit.loads.map (fun s => (s.1.1, s.1.2.1, s.1.2.2.1, s.2)) =
    [(0x0, 0x11e130, 0x11e130, 4), (0x12e140, 0x303850, 0x303850, 5),
     (0x441990, 0x1b120, 0x1b670, 6), (0x46cab0, 0x8af4, 0x43da8, 6)] := by decide
LEAN
L4=$HOME/fleet/rw/sve-c-farm/phasec/.lake/packages; G=$P/farm-ph3
LEAN_NUM_THREADS=1 LEAN_PATH="$L4/IsaWitness/model/.lake/build/lib/lean:$L4/IsaWitness/.lake/build/lib/lean:$L4/OSWitness/.lake/build/lib/lean:$G" \
  systemd-run --user --scope --quiet --slice=fleet.slice -p MemoryMax=12G nice -n 19 timeout 120 \
  ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -DwarningAsError=true .scratch/Ax.lean 2>&1 | tail -8
rm -rf .scratch
