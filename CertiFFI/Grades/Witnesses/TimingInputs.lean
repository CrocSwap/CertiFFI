/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Evidence

@[expose] public noncomputable section
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

def ctTGood : TimingEvidence :=
  { testName := "dudect_sample_pass", binarySha256 := "0000", samplesPerClass := 2000000,
    maxAbsTStatMilli := 1200, thresholdMilli := 4500, cpuMask := "0-19",
    ditEnabled := true, rawLogSha256 := "1111" }

def ctTBad : TimingEvidence :=
  { ctTGood with testName := "dudect_sample_fail", maxAbsTStatMilli := 12400 }

end CertiFFI.Grades.Witnesses
