/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Grades.Interface.PhysicalLines

public noncomputable section

namespace CertiFFI.Grades.Observation
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

/-- Scoped composition: observer over the committed component plus committed uptake. -/
theorem hwLeakOfLinesAt_of_committed {L Micro Core : Type} {G : Core → CacheGeometry}
    {micro : State → Micro}
    {phys : PhysLines Core} {hwLeak : List Core → List State → L}
    (observer : HwLeakOfPhysLinesAt micro phys hwLeak) (uptake : HwUptakeCommitted G phys) :
    HwLeakOfLinesAt G micro hwLeak := by
  obtain ⟨F, hF⟩ := observer
  exact ⟨F, fun cores s rest len => (hF cores s rest len).trans (by rw [uptake cores _ len])⟩

end CertiFFI.Grades.Observation
