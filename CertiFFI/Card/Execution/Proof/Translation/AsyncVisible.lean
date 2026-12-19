/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Defs.WalksKept
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import CertiFFI.Card.Execution.Proof.Translation.AsyncCode

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

/-- The 8 bytes read decide the descriptor. -/
private theorem readDesc_congr {m m' : PhysMem} (ee : Bool) {a : Nat}
    (h : ∀ i < 8, m (a + i) = m' (a + i))
    :
    readDesc m ee a = readDesc m' ee a := by
  unfold readDesc
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3
      (by omega),
    h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem agreeOn_cons {a : Nat} {as : List Nat} {m m' : PhysMem}
    (h : AgreeOn (a :: as) m m') :
    (∀ i < 8, m (a + i) = m' (a + i)) ∧ AgreeOn as m m' :=
  ⟨h a List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- **Walk locality**: the walk depends on memory only through the descriptors it reads. -/
theorem walkFrom_congr (c : Cfg) (va : BitVec 64) :
    ∀ (fuel level base : Nat) (t : TablePerms) (m m' : PhysMem),
      AgreeOn (c.walkFrom m va fuel level base t).1 m m' →
        c.walkFrom m' va fuel level base t = c.walkFrom m va fuel level base t
  | 0, level, base, t, m, m', _ => by simp only [Cfg.walkFrom]
  | fuel + 1, level, base, t, m, m', h => by
    simp only [Cfg.walkFrom] at h ⊢
    split
    · rfl
    · rename_i hoa
      rw [ite_eq_right hoa] at h
      obtain ⟨h0, htl⟩ := agreeOn_cons h
      rw [← readDesc_congr c.ee h0]
      generalize readDesc m c.ee (c.descAddr level base va) = d at htl ⊢
      by_cases h1 : (!d.toNat.testBit 0) = true
      · simp only [h1, ↓reduceIte]
      · by_cases h2 : (d.toNat.testBit 1 && level != 3) = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at htl ⊢
          rw [walkFrom_congr c va fuel _ _ _ m m' htl]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]

theorem WalksKept.reads {s t : State} (h : WalksKept s t)
    (va : BitVec 64) (c : Cfg) (cfg : cfgAt s va = some c) (ac : Access)
    (d : Nat) (hd : d ∈ (translate c (memOf s) ac va).reads) :
    ∀ i < 8, t.mem.get? (d + i) = s.mem.get? (d + i) := by
  apply h va c cfg d
  unfold translate at hd
  split at hd
  · cases hd
  · generalize c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = p at hd ⊢
    obtain ⟨r, w⟩ := p
    cases w with
    | error e => exact hd
    | ok v => exact hd

theorem WalksKept.of_visible {s t : State} {ws : List (Nat × BitVec 8)}
    (h : DescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, el0WritePA? s x = some w.1)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem) : WalksKept s t := by
  intro va c cfg d hd i hi
  rw [mem]
  apply fold_bytes_outside
  intro w hw eq
  obtain ⟨x, hx⟩ := visible w hw
  generalize he : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} = p at hd
  obtain ⟨r, v⟩ := p
  exact h x va c _ hx cfg r v he d hd (by omega)

theorem async_desc [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s t : State} (regs : t.regs = s.regs) (h : WalksKept s t) (dis : DescDisjoint s) :
    DescDisjoint t := by
  intro x va c pa hp cfg r v hw d hd
  rw [hFT.cfgAt_regs_only s t va regs] at cfg
  rw [async_el0WritePA regs (fun y k hy => h.reads y k hy readAccess) x] at hp
  have eq := walkFrom_congr c va 4 c.startLevel c.tableBase0 {} (memOf s) (memOf t) (by
    intro a ha i hi
    have e := h va c cfg a ha i hi
    simp only [Std.ExtHashMap.get?_eq_getElem?] at e
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e])
  rw [eq] at hw
  exact dis x va c pa hp cfg r v hw d hd

end CertiFFI.Card.Execution.Proof.Translation
