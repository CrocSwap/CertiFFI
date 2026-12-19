# Historical launch checks

These optional replays run outside the release roots. Supply local inputs from the corresponding archived release. No single invocation establishes a deployed run.

* Run `python3 -I CertiFFI/Programs/Signer/Checks/census/check.py --elf IMAGE --census TABLE` for the original multi-target census. Use the complete table that predates the single-thread repin. To emit a module, use `generate.py` with the same arguments and `--out NEW_DIRECTORY` outside the repository. Both input digests must match recipe.json. The list is the union of traced startup rows across targets, including the separate glibc test. Only target 1 supplies the thread-creation flags. The generated theorem establishes that a successful transition is permitted given the argument reads and a fresh positive thread ID. It makes no claim that this happened.
