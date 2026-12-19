# Joint satisfiability checks

After generating all program sources, run from the repository root

    python3 -I CertiFFI/Programs/Signer/Checks/witness/check.py
    python3 -I CertiFFI/Programs/Signer/Checks/witness/test_check.py

After compiling the modules, run

    lake env python3 -I CertiFFI/Programs/Signer/Checks/witness/check.py --joint

The static check compares both registries with the claim keys, witness pairs,
purposes and module inventories. The lint baseline requires a reason and fails
if a finding disappears. Review inventory changes against the previous revision.
Legacy debt and cited exceptions may only shrink. Update the corresponding
inventory digest after review.

The joint check imports the migrated export and witness modules in scan.txt.
It checks direct declarations and export aliases, then resolves all remaining
keys. Every coverage pass supplies at most one additional witness per claim.
All rows must pass the same Lean joint type and axiom checks. The final log
must match the complete multiset of expected claim and witness pairs.
