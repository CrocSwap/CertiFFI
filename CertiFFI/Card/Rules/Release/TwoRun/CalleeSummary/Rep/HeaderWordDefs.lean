/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.BaseDefs

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
set_option autoImplicit true
universe u
namespace Header

def word (header : Header) : BitVec 64 :=
  BitVec.append (BitVec.append (BitVec.append header.tag header.other) header.size) header.rc

end Header
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
