/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.HeapInputs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.LocalFree
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep.PrivateFrame

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary
open IsaWitness.Std (State)
variable {α : Type} {heap : Heap α} {m m' : ByteMap} {s t : State}
  {pg : Page} {rest : List Page} {owner : Root} {tail : List Root}
  {target : Cell α} {cells : List (Cell α)} {value : α}

/-- Freeing a block retains the page, including its block extent. No new
byte is needed to mirror the remaining heap. -/
theorem freed_subset (pages : heap.pages = pg :: rest) (objects : heap.cells = target :: cells)
    {x : BitVec 64} (hx : Push.bytesOf' (DecRef.freed heap pg rest target cells tail) x) :
    Push.bytesOf' heap x := by
  unfold Push.bytesOf' at *
  rw [pages, objects]
  rcases hx with ⟨c, hc, range⟩ | ⟨p, hp, range⟩ | privateByte
  · exact .inl ⟨c, List.mem_cons_of_mem _ hc, range⟩
  · change p ∈ {pg with localFree := target.base :: pg.localFree} :: rest at hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact .inr (.inl ⟨pg, List.mem_cons_self, range⟩)
    · exact .inr (.inl ⟨p, List.mem_cons_of_mem _ h, range⟩)
  · exact .inr (.inr privateByte)

/-- Heap effect when some tail roots are in callee-saved registers.
The ghost owner, credits and stack separation are explicit. This does not
supply DecRef.Entry, a call execution, or the local-free stores themselves. -/
theorem release_stable (pre : HeapAt heap m s)
    (pages : heap.pages = pg :: rest) (objects : heap.cells = target :: cells)
    (onPage : target.page = some pg.id) (live : target.phase = .live value)
    (roots : heap.roots = owner :: tail) (owned : owner.mode = .owned)
    (ref : owner.value = .object target.id) (ticket : owner.location = .register 0)
    (unique : credits heap.roots .owned target.id = 1)
    (noBorrow : credits heap.roots .borrowed target.id = 0)
    (stable : ∀ r ∈ tail, ∀ i, r.location = .register i → Alloc.Stable i)
    (space : ∃ region ∈ heap.privateRegions, region.kind = .stack ∧
      region.region.Contains ⟨s.regs.SP_EL0 - 64#64, 64⟩)
    (away : ∀ r ∈ tail, ∀ a, r.location = .slot a →
      (Region.mk a 8).Disjoint ⟨s.regs.SP_EL0 - 64#64, 64⟩)
    (mid : ByteMap)
    (frame : MemoryFrame [⟨s.regs.SP_EL0 - 64#64, 64⟩] (machOf s m) (machOf s mid))
    (writes : LocalFreeEffects pg.base target.base (pg.localFree.headD 0#64)
      (pg.allocated cells).length (machOf s mid) (machOf t m'))
    (abi : AbiFrame s t) (mirror : Mirrors t m' (Push.bytesOf' heap)) :
    HeapAt (DecRef.freed heap pg rest target cells tail) m' t := by
  have saved : heap.Related (machOf s mid) := by
    refine heap.private_frame_preserves _ _ pre.2.2 _ frame ?_ (fun _ _ _ _ => rfl) ?_
    · rintro w hw
      simp only [List.mem_singleton] at hw
      subst w
      obtain ⟨r, hr, kind, sub⟩ := space
      exact ⟨r, hr, sub, fun _ _ => by rw [kind]; exact PrivateKind.noConfusion⟩
    · intro r hr a ha w hw
      simp only [List.mem_singleton] at hw
      subst w
      rw [roots] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [ticket] at ha
        cases ha
      · exact away r hr a ha
  refine ⟨fun x hx => pre.1 x (freed_subset pages objects hx),
    fun x hx => mirror x (freed_subset pages objects hx), ?_⟩
  refine heap.local_free_preserves _ _ saved pg rest pages target cells objects onPage
    value live owner tail roots owned unique noBorrow ref writes ?_
  intro r hr i hi
  exact abi.1 i.val i.isLt (stable r hr i hi).1

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
