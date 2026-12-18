# D2476 getrandom confinement under top-byte ignore

`RandomTest.getrandomContrast` checks one successful Linux `getrandom(0x160, 1, 0)`.
The call and return sides come from two concrete machine states. X8 is 278 and
the return register X0 is 1. A physical byte at 0x20160 changes from 0 to 0xa5.
Both 0x160 and 0x0100000000000160 read it before and after the call. The
mapping is unchanged, so a residency change cannot explain either difference.

The theorem checks TCR_EL2.TBI0 and the EL0 configuration, the writable
translation of the buffer, Linux getrandomRow, CallOutcome.done, SvcEvent
and CallGuarantee. The completed call is followed by a switch out. The same
states satisfy MemConfinedRes over InBuffersT and violate the old raw
MemConfinedRes. The raw content clause of CallOutcome.done also fails.
The old clauses come from OSWitness ce9a23d, Contract/Effects.lean and
Contract/Event.lean. The old memory rule is renamed oldMemConfinedRes.

## Scope

This is an executable proof check for syscall outcomes. IscVarW supplies one
synthetic writable page at VA zero. The synthetic Linux K uses a matching
region, no seccomp filter and thread 1 as sole member and owner of every address. The latter
covers linuxCalls.writesOf, which conservatively declares all memory.
This proves neither launch feasibility nor SVC execution, an actual random
distribution, a signer trace, or an ownership invariant for a deployed process.

## Rebuild

The evidence is outside the default build. The parent is phasec
irqw/d2475-phasec 56f83d30. The proof imports only the following packages.

- IsaWitness v0.1 at 2ac48d6263827006272c1ddb5cad7a170600421e.
- OSWitness irqw/tagclose-d2476 at 1ef1660e14f5b4d45b1178a593669c211a7effad.
  Compared to 6daa5c5 only a draft comment outside these imports changed.

From this directory, set ISAW to the built IsaWitness package root and
OSW to the patched OSWitness build lib. Run `./build.sh` with Lean 4.35.0
on PATH inside the fleet budget and memory scope. It verifies the hashes,
builds from source into a fresh temporary directory and prints the axioms
of getrandomContrast. The measured clean run took 14.32 seconds summed over
seven Lean processes. Only propext, Classical.choice and Quot.sound occur.

## Separate layout witness

`LowSample.positive` checks the three inputs to `rseqCsIsolated_of_low`
together. It uses the D-RSEQ vvar interval and rseq registration address
in a synthetic record with one thread. The proof exhibits a vvar byte
and an active registration. It checks all eight rseq_cs bytes, assigns
ownership to thread 1 and chooses an empty synchronization set.
These ghost assignments still need justification for the deployment
record. This example makes no execution or launch claim.

This check imports phasec EnvQuiet at 08f7343c656aa7ddda0e1844354f0252807b8093,
with IsaWitness v0.2 391c12619ee8b3f6c86c9acea79db34a0ae3de66 and OSWitness
draft 07e060745ccd8fafe88f834b4178fd143963af98. Run separately from the
phasec root after building the dependencies.

```sh
lake env lean tools/evidence/d2476/LowSample.lean
```

GB10 took 1.427 seconds. Axioms were propext, Classical.choice and Quot.sound.
