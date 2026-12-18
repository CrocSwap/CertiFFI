/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CT.Backing
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Placed
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
theorem Placed.operandBytes {l : Layout} {s : State} {c : Cfg} {ac : Translate.Access}
    {alt : Alt} (placed : Placed l s (input l) c)
    (member : alt ∈ (translate c (memOf s) ac (input l)).alts) (j : Fin 8) :
    (applyUpdate c.ee s.mem alt.update).get? (l.inputPA + j.val) =
      s.mem.get? (l.inputPA + j.val) := by
  let sf : IsaWitness.ModelIface.Arch.S3Straddle.Facts := inferInstance
  refine sf.applyUpdate_get?_outside c.ee s.mem alt.update _ ?_
  intro upd hu k hk
  have hit := (sf.walkUpdateIsFlags _ _ _ _ alt upd member hu).2.1
  have apart : PublicByte l (upd.addr + k) := (placed.spec hit ⟨k, hk⟩).1
  unfold PublicByte at apart
  omega
/-- Operand-state obligations only. The model itself supplies a successful read and
the eight returned bytes, even if translation updates a leaf. -/
theorem operandRead {s : State} {c : Cfg} {acc : AccessDescriptor} {l : Layout}
    (scope : InScope s (input l) acc c) (kind : acc.acctype = .AccessType_GPR)
    (mem : MemPremises s) (little : runVal (BigEndian acc.acctype) s = some false)
    (placed : Placed l s (input l) c) (ram : ∀ j : Fin 8, BackedRam s (l.inputPA + j.val))
    (map : (okResult (translate c (memOf s) (accessOf acc true) (input l))).map Prod.fst =
      some l.inputPA) :
    ∃ v : BitVec 64, ∃ t u, Mem_read (input l) 8 acc s = .ok v t ∧ t.regs = s.regs ∧
      t.mem = applyUpdate c.ee s.mem u ∧
      ∀ j : Fin 8, s.mem.get? (l.inputPA + j.val) = some (v.extractLsb' (8 * j.val) 8) := by
  let fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts := inferInstance
  let rd : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusivePayload.Facts :=
    inferInstance
  obtain ⟨⟨pa, u⟩, ok, eq⟩ := Option.map_eq_some_iff.mp map
  change pa = l.inputPA at eq
  subst pa
  obtain ⟨a, g, p, alts⟩ := fw.okResult_singleton _ _ _ ok
  let alt : Alt := ⟨.ok l.inputPA a g p, u⟩
  have member : alt ∈ (translate c (memOf s) (accessOf acc true) (input l)).alts := by
    rw [alts]
    exact List.mem_cons_self
  obtain ⟨v, t, run, sel, hs, addr, attrs, ng, gp, selected, regs, out, bytes, _⟩ :=
    rd.alignedGprReadCall (n := 8) scope kind mem (by decide) l.alignedVA
      l.oneQuantity little
      (by
        intro b hb
        rw [alts, List.mem_singleton] at hb
        subst b
        refine ⟨l.inputPA, a, g, p, rfl, fun j hj => (ram ⟨j,hj⟩).2, fun j hj => ?_⟩
        exact Option.isSome_iff_exists.mp (IsaWitness.Std.Mem.Store.applyUpdate_isSome
          _ _ _ _ (ram ⟨j,hj⟩).1))
  rw [alts, List.mem_singleton] at hs
  subst sel
  cases selected
  refine ⟨v, t, u, run, regs, out, fun j => ?_⟩
  rw [← placed.operandBytes member j]
  exact bytes j.val j.isLt

end CertiFFI.Card.Rules.Release.CT
