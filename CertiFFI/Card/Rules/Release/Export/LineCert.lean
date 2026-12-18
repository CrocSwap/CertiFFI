/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import CertiFFI.Card.Rules.Release.Export.LineCert.Line
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.Export.LineCert.Run
public import CertiFFI.Card.Rules.Release.Export.LineCert.Init
public import CertiFFI.Card.Rules.Release.Export.LineCert.Bl
public import CertiFFI.Card.Rules.Release.Export.LineCert.Ret
public import CertiFFI.Card.Rules.Release.Export.LineCert.Ldp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Next
/-!
# `Release.Export.LineCert`: a run certifier for any straight-line EL0 word sequence

P-f (boss, 2026-12-17). For words `words 0 … words (n-1)` at `base` ending at an exit outside the
line, `LineCert.Run.line_run` gives `RunG (UserCycle real inv) n s t` with `t` at the exit, from
`Inv 0` (`Init.lineInit`) and per-index obligations. The per-kind pieces discharge them:
`Ldp` (`siteLdp`, `ldpStep`, `armLdp`, `siteLdp_of_view`), `Next` (`WordStatic`,
`nextWordFacts_of`), `Bl` (`blStep`), `Ret` (`retStep`), `Progress` (`armRet`, `armBl`),
`Rebuild` (`siteReg_of`, `rebuild_of_next`); `Line` (`line_fromR`, `line_prefix`, `line_all`,
over any step relation). Register-form steps and arms use the kit's `regForm_gprR` /
`CardRegArm.regArm` with the form's shape data (generated per instance).
Add-only: no existing module changes.
-/
