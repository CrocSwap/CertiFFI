/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.Abi
public import CertiFFI.Generic.Abi.Defs.UserSide
/-!
# ABI vocabulary interface (lane 3; statements only)

The Defs (`View`, `ofUserSide`, `ObjAt`, `ReadableLeaf`, `CodeAt`, `Preserved`, `AtEntry`, …).
The laws are in `CertiFFI.Generic.Abi.Proofs.*`, which cards and the Join import directly:
`Generic` is the library layer below every lane (sve-v, A3).
-/
