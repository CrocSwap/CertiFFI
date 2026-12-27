/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Lanes.ReadTerminal
public import IsaWitness.Release.Export.ErrorCallScope
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Instruction.Lanes (ReadTerminal read_terminal)
open IsaWitness.Release.Export.Faults IsaWitness.Release.Instruction.Syndrome
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.ModelIface.Step.S3CallSub
namespace CertiFFI.Card.Execution.Release.Export.ReadCalls
set_option autoImplicit false

/- Adapt the S3V2.CallSub chunk invariants to track projection on both exits. -/
variable
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
private theorem takenInv_of_alt
    {sX t : State} {va : BitVec 64} {acc : Translate.Access} {c : Translate.Cfg}
    {alt : Translate.Alt}
    (hTI : TakenInv sX t) (hcfgX : Translate.cfgAt sX va = some c)
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) acc va).alts) :
    TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  cases hu : alt.update with
  | none =>
    exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTI
  | some upd =>
    exact takenInv_update_at' hTI hcfgX halt hu rfl (by simp)

omit hMF hAS hPW hSP in
private theorem applyUpdate_isSome_cs (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option Translate.LeafUpdate) (a : Nat) (h : (m.get? a).isSome) :
    ((Translate.applyUpdate ee m u).get? a).isSome := by
  cases u with
  | none => exact h
  | some upd =>
    unfold Translate.applyUpdate
    have hfold : ∀ (is : List Nat) (m0 : Std.ExtHashMap Nat (BitVec 8)),
        (m0.get? a).isSome →
          ((is.foldl (fun m i =>
            let sh := 8 * if ee = true then 7 - i else i
            m.insert (upd.addr + i) (BitVec.ofNat 8 (upd.new.toNat >>> sh))) m0).get? a).isSome :=
              by
      intro is
      induction is with
      | nil => intro m0 hm0; exact hm0
      | cons i is ih =>
        intro m0 hm0
        refine ih _ ?_
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        split
        · rfl
        · rwa [← Std.ExtHashMap.get?_eq_getElem?]
    exact hfold _ m h

omit hAS hPW in
private theorem inScope_of_regs_mem_cs
    {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hSc : Translate.InScope s va acc c) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    Translate.InScope t va acc c :=
  hSP.inScope_transport hSc hr (by unfold Translate.memOf; rw [hm]) (fun x hx => by rwa [hm])

omit hMF hAS hPW hSP in
private theorem exists_bv_of_backed (m : Std.ExtHashMap Nat (BitVec 8)) (pa k : Nat)
    (h : ∀ i < k, (m.get? (pa + i)).isSome) :
    ∃ v : BitVec (k * 8), ∀ i < k, m.get? (pa + i) = some (v.extractLsb' (8 * i) 8) := by
  induction k generalizing pa with
  | zero => exact ⟨0#0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨w, hw⟩ := ih (pa + 1) (fun i hi => by
      have h' := h (i + 1) (by omega)
      rwa [show pa + 1 + i = pa + (i + 1) by omega])
    refine ⟨BitVec.cast (by omega) (w ++ b), fun i hi => ?_⟩
    cases i with
    | zero =>
      rw [Nat.add_zero, hb]
      apply congrArg some
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        Nat.mul_zero, Nat.zero_add, hr, decide_true, Bool.true_and, ite_true]
    | succ j =>
      have hj := hw j (by omega)
      rw [show pa + (j + 1) = pa + 1 + j by omega, hj]
      apply congrArg some
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
        hr, decide_true, Bool.true_and]
      have hge : ¬ (8 * (j + 1) + r < 8) := by omega
      simp only [hge, ite_false, show 8 * (j + 1) + r - 8 = 8 * j + r by omega]

omit hMF hAS hPW hSP in
private theorem exists_readPost_of_backed {u : State} {r : Translate.Result} {ee : Bool} {k : Nat}
    {alt : Translate.Alt} {pa : Nat} {a : Translate.Attrs} {g p : Bool}
    (halt : alt ∈ r.alts) (hok : alt.outcome = .ok pa a g p)
    (hbk : ∀ i < k, ((Translate.applyUpdate ee u.mem alt.update).get? (pa + i)).isSome) :
    ∃ low : BitVec (k * 8),
      ReadPost u r ee k low { u with mem := Translate.applyUpdate ee u.mem alt.update } := by
  obtain ⟨low, hlow⟩ := exists_bv_of_backed (Translate.applyUpdate ee u.mem alt.update) pa k hbk
  exact ⟨low, alt, halt, pa, a, g, p, hok, rfl, rfl, hlow, rfl, rfl, rfl, rfl⟩

omit hMF hAS hPW hSP in
private theorem readBacked_to_isSome {k pa : Nat} {t : State}
    (h : Kit.Closure.UserOnly.ReadBacked k pa t) :
    ∀ i < k, (t.mem.get? (pa + i)).isSome := fun i hi => by
  obtain ⟨b, hb⟩ := h i hi; rw [hb]; rfl

variable
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]

omit hAS hPW hSP in
private theorem isAligned_eq_isAligned1_cs
    (va : BitVec 64) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) :
    isAligned va k = IsAligned__1 va (k : Int) := by
  cases h : isAligned va k
  · exact (hSU.isAligned1_false va k hk h).symm
  · exact (hSPr.isAligned1_of va k (by omega) (by unfold isAligned at h; simpa using h)).symm

omit hAS hPW hSP in
private theorem isAligned_eq_isAligned1_half
    (va : BitVec 64) (n : Nat) (hn : n = 8 ∨ n = 16) :
    isAligned va (n / 2) = IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) := by
  rcases hn with rfl | rfl
  · exact isAligned_eq_isAligned1_cs va 4 (by decide)
  · exact isAligned_eq_isAligned1_cs va 8 (by decide)

variable
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]

omit hAS hPW hSP hSPr hSU in
private theorem memRead_dispatch
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair : Bool) (useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    {Inv : State → Prop}
    (hInv0 : Inv u)
    (hInvCongr : ∀ t1 t2, Inv t1 → t1.regs = t2.regs → t1.mem = t2.mem → t1.tags = t2.tags → Inv t2)
    (hInvOut : ∀ t, Inv t → t.regs = u.regs ∧ TakenInv sX t)
    (hChunk : ∀ (t : State) (addr : BitVec 64) (k : Nat) (aligned : Bool),
      Inv t → (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → inQuantity16 addr k →
      ReadChunkCase u va n acc pair addr k aligned t →
      ∃ c' : Translate.Cfg, Translate.InScope t addr acc c' ∧
        (∀ alt ∈ (Translate.translate c' (Translate.memOf t) (Translate.accessOf acc aligned)
          addr).alts,
          Inv { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } ∧
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < k, Translate.isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
            ∀ i < k, ((Translate.applyUpdate c'.ee t.mem alt.update).get? (pa + i)).isSome)) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hAb := fun (addr : BitVec 64) (fault : FaultRecord) (before : State) (hIb : Inv before)
      (hsh : TranslationFaultShape fault) (hdata : (fault.access.acctype == .AccessType_IFETCH) =
        false) => read_terminal hI.1.1 hdata before (hInvOut before hIb).1
          addr fault before hsh rfl rfl
  have hAlAb := fun (addr : BitVec 64) (before : State) (hIb : Inv before) =>
    alignmentAbort_taken_with_terminal acc addr hSc.plain.2.2.2.1
      (read_terminal hI.1.1 hNotFetch before (hInvOut before hIb).1)
  cases useRead0
  · simp only [Bool.false_eq_true, ite_false]
    rcases hCS.memRead1_normal_or_taken (Inv := Inv) (Done := ReadTerminal u) pair
        hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
        hI.1.1.2.1.1.2.1 hn hp8 hChunk hAb hAlAb with
      ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
    · rw [hok]; exact ⟨execInvW_of_sameRegs_takenInv' hI
          (hInvOut t hIt).1 (hInvOut t hIt).2, (hInvOut t hIt).1⟩
    · rw [herr]; exact ⟨by simp [AllowedExc, IsExceptionTaken], hDone⟩
  · simp only [ite_true]
    cases pair
    · simp only [ite_true]
      rcases hCS.memRead_normal_or_taken (Inv := Inv) (Done := ReadTerminal u)
          hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
          hI.1.1.2.1.1.2.1 hn hChunk hAb hAlAb with
        ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
      · rw [hok]; exact ⟨execInvW_of_sameRegs_takenInv' hI
          (hInvOut t hIt).1 (hInvOut t hIt).2, (hInvOut t hIt).1⟩
      · rw [herr]; exact ⟨by simp [AllowedExc, IsExceptionTaken], hDone⟩
    · simp only [Bool.true_eq_false, ite_false]
      rcases hCS.memRead1_normal_or_taken (Inv := Inv) (Done := ReadTerminal u) true
          hInv0 hInvCongr (fun t ht => (hInvOut t ht).1) hSc hTy hRcw hSc.plain.2.2.2.1 hMem
          hI.1.1.2.1.1.2.1 hn hp8 hChunk hAb hAlAb with
        ⟨v, t, hok, hIt⟩ | ⟨tE, herr, hDone⟩
      · rw [hok]; exact ⟨execInvW_of_sameRegs_takenInv' hI
          (hInvOut t hIt).1 (hInvOut t hIt).2, (hInvOut t hIt).1⟩
      · rw [herr]; exact ⟨by simp [AllowedExc, IsExceptionTaken], hDone⟩

omit hSPr hSU hFT hDA hCS [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Step.StepFacts] in
private theorem crossing_inv_step
    {W : Footprint} {sX u t : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : ExecInvW W sX u)
    (hScAll : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (hTI : TakenInv sX t)
    (hCr : CrossingReadMemory u c acc va n t.mem)
    (hWk : WalkUpdated c acc va n u.mem t.mem)
    {j : Nat} (hj : j < n) {aligned : Bool} {alt : Translate.Alt}
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
      (va + BitVec.ofNat 64 j)).alts) :
    let m' := Translate.applyUpdate c.ee t.mem alt.update
    TakenInv sX { t with mem := m' } ∧
    CrossingReadMemory u c acc va n m' ∧
    WalkUpdated c acc va n u.mem m' := by
  have hcfgX : ∀ i < n, Translate.cfgAt sX (va + BitVec.ofNat 64 i) = some c := fun i hi =>
    (hI.1.1.2.2.2.2.1 _).symm.trans (hScAll i hi).cfg
  have hTI' : TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } :=
    takenInv_of_alt hTI (hcfgX j hj) halt
  have hCr' : CrossingReadMemory u c acc va n (Translate.applyUpdate c.ee t.mem alt.update) := by
    unfold CrossingReadMemory
    refine ⟨fun i hi => ?_, fun a ha => ?_⟩
    · have h1 := (takenInv_translate' hTI' (hcfgX i hi) (Translate.accessOf acc true)).1
      have h2 := (takenInv_translate' hI.1.1.2.2.2.2.2 (hcfgX i hi) (Translate.accessOf acc true)).1
      exact h1.trans h2.symm
    · have h1 := hCr.2 a ha
      rw [← Std.ExtHashMap.get?_eq_getElem?] at h1 ⊢
      exact applyUpdate_isSome_cs c.ee t.mem alt.update a h1
  have hWk' : WalkUpdated c acc va n u.mem (Translate.applyUpdate c.ee t.mem alt.update) :=
    fun P h0 hst => hst _ _ (hWk P h0 hst) ⟨aligned, j, hj, alt, halt, rfl⟩
  exact ⟨hTI', hCr', hWk'⟩

omit hSU in
private theorem memRead_byteCross_core
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hScAll : ∀ i < n, Translate.InScope u (va + BitVec.ofNat 64 i) acc c)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hNotAl : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
    (hNotQ : ¬ inQuantity16 va n)
    (hLanes : ∀ i < n, ∀ aligned (t : State), t.regs = u.regs →
      CrossingReadMemory u c acc va n t.mem →
      WalkUpdated c acc va n u.mem t.mem →
      ∀ alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 i)).alts,
        ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
          (∀ k < 1, Translate.isMMIO (pa + k) = false) ∧ pa + 1 ≤ 2 ^ 56 ∧
            Kit.Closure.UserOnly.ReadBacked 1 pa
              { t with mem := Translate.applyUpdate c.ee t.mem alt.update }) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn with h | h | h | h <;> omega
  let Inv (t : State) : Prop :=
    t.regs = u.regs ∧ TakenInv sX t ∧
      CrossingReadMemory u c acc va n t.mem ∧ WalkUpdated c acc va n u.mem t.mem
  refine memRead_dispatch (Inv := Inv) hI pair useRead0 hSc hTy hRcw hMem hn5
    (fun _ hq => (hNotQ hq).elim)
    ⟨rfl, hI.1.1.2.2.2.2.2, ⟨fun _ _ => rfl, fun _ h => h⟩, fun _ h0 _ => h0⟩
    (fun t1 t2 ⟨hr1, hti1, hcr1, hwk1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1,
        hm12 ▸ hcr1, hm12 ▸ hwk1⟩)
    (fun t ht => ⟨ht.1, ht.2.1⟩)
    (fun t addr k aligned ⟨hrt, hTIt, hCrt, hWkt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single hq => exact (hNotQ hq).elim
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo hPair _ _ _ hAlHalf =>
    rcases hPair with rfl; simp only [ite_true] at hNotAl
    exact absurd (hNotAl.symm.trans hAlHalf) Bool.false_ne_true
  | pairHi hPair _ _ _ hAlHalf =>
    rcases hPair with rfl; simp only [ite_true] at hNotAl
    exact absurd (hNotAl.symm.trans hAlHalf) Bool.false_ne_true
  | straddle0 _ _ _ _ hAl hAddr hK hMemEq =>
    subst addr; subst k
    have h0lt : 0 < n := by omega
    have hSc0 := inScope_of_regs_mem_cs hSc hrt hMemEq
    refine ⟨c, hSc0, fun alt halt => ?_⟩
    have halt0 : alt ∈ (Translate.translate c (Translate.memOf t) (Translate.accessOf acc aligned)
        (va + BitVec.ofNat 64 0)).alts := by simpa using halt
    obtain ⟨hTI', hCr', hWk'⟩ := crossing_inv_step hI hScAll hTIt hCrt hWkt h0lt halt0
    refine ⟨⟨hrt, hTI', hCr', hWk'⟩, fun pa attrs ng gp hok => ?_⟩
    obtain ⟨hmm, hlt, hrb⟩ := hLanes 0 h0lt aligned t hrt hCrt hWkt alt halt0 pa attrs ng gp hok
    exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩
  | straddleI _ _ _ _ hK j hj0 hj hAddr =>
    subst k; subst addr
    have hAddrEq : BitVec.addInt va (j : Int) = va + BitVec.ofNat 64 j := hSP.addInt_natCast va j
    rw [hAddrEq]
    have hScJ : Translate.InScope t (va + BitVec.ofNat 64 j) acc c :=
      hSP.inScope_transport (hScAll j hj) hrt (hCrt.1 j hj) (fun x hx => by
        rw [Std.ExtHashMap.get?_eq_getElem?] at hx ⊢
        exact hCrt.2 x hx)
    refine ⟨c, hScJ, fun alt halt => ?_⟩
    obtain ⟨hTI', hCr', hWk'⟩ := crossing_inv_step hI hScAll hTIt hCrt hWkt hj halt
    refine ⟨⟨hrt, hTI', hCr', hWk'⟩, fun pa attrs ng gp hok => ?_⟩
    obtain ⟨hmm, hlt, hrb⟩ := hLanes j hj aligned t hrt hCrt hWkt alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩

omit hSU in
private theorem memRead_fault0_core
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hFault : ∀ (m : Translate.PhysMem) aligned,
      ∀ alt ∈ (Translate.translate c m (Translate.accessOf acc aligned) va).alts,
        ∃ kind level, alt.outcome = .fault kind level)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hNotAl : pair = true →
      IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) = false)
    (hNotQ : ¬ inQuantity16 va n) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hI pair useRead0 hSc hTy hRcw hMem hn
    (fun _ hq => (hNotQ hq).elim)
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single hq => exact (hNotQ hq).elim
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo hPair _ _ _ hAlHalf =>
    have hna := hNotAl hPair; rcases hPair with rfl; simp only [ite_true] at hna
    exact absurd (hna.symm.trans hAlHalf) Bool.false_ne_true
  | pairHi hPair _ _ _ hAlHalf =>
    have hna := hNotAl hPair; rcases hPair with rfl; simp only [ite_true] at hna
    exact absurd (hna.symm.trans hAlHalf) Bool.false_ne_true
  | straddle0 _ _ _ _ _ hAddr _ hMemEq =>
    subst addr
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    obtain ⟨kind, level, hf⟩ := hFault (Translate.memOf t) aligned alt halt
    rw [hok] at hf; cases hf
  | straddleI _ _ _ _ _ _ _ _ _ c0 hSc0 alt0 hAlt0 pa0 a0 g0 p0 hOk0 =>
    have hcEq : c0 = c := Option.some.inj (hSc0.cfg.symm.trans hSc.cfg)
    subst c0
    obtain ⟨kind, level, hf⟩ := hFault (Translate.memOf u) false alt0 hAlt0
    rw [hOk0] at hf; cases hf

omit hSU in
private theorem memRead_simdHalves_core
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hLoad : DataLoadAcc acc) (hAs : acc.acctype = .AccessType_ASIMD)
    (hMem : MemPremises u) (h8 : va.toNat % 8 = 0)
    (h1 : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
          Kit.Closure.UserOnly.ReadBacked 8 pa
            { u with mem := Translate.applyUpdate c.ee u.mem alt.update })
    (h2 : ∀ low t, ReadPost u (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16))) va) c.ee 8 low t →
      Translate.InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (Translate.translate c (Translate.memOf t)
          (Translate.accessOf acc (IsAligned__1 va (if pair then 8 else 16)))
          (BitVec.addInt va 8)).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 ∧
              Kit.Closure.UserOnly.ReadBacked 8 pa
                { t with mem := Translate.applyUpdate c.ee t.mem alt.update }) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u)
      (if useRead0 then (if pair = false then Mem_read va 16 acc u else Mem_read__1 va 16 acc pair
        u)
       else Mem_read__1 va 16 acc pair u) := by
  have hSimdTrue : (acc.acctype == .AccessType_ASIMD && (16 : Nat) == 16 && IsAligned__1 va 8) =
    true := by
    rw [hAs, show (8 : Int) = ((8 : Nat) : Int) from rfl,
      hSPr.isAligned1_of va 8 (by omega) h8]
    rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hI pair useRead0 hSc hLoad.data hLoad.plain.2.2 hMem
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (fun _ _ _ _ => Or.inr rfl)
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | pairLo _ _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | pairHi _ _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | straddle0 _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | straddleI _ hns => exact absurd (hns.symm.trans hSimdTrue) Bool.false_ne_true
  | simdLo _ _ _ hAddr hK hMemEq hAl =>
    subst addr; subst k; subst hAl
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hrb⟩ := h1 alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by
      have hrb' := readBacked_to_isSome hrb
      simpa only [hMemEq] using hrb'⟩
  | simdHi _ _ _ hAddr hK hAl c1 hSc1 alt1 hAlt1 pa1 a1 g1 p1 hOk1 hMemEq hBk1 =>
    subst addr; subst k; subst hAl
    have hcEq : c1 = c := Option.some.inj (hSc1.cfg.symm.trans hSc.cfg)
    subst c1
    have hBk1' : ∀ i < 8,
      ((Translate.applyUpdate c.ee u.mem alt1.update).get? (pa1 + i)).isSome := by
      simpa only [hMemEq] using hBk1
    obtain ⟨low, hRP⟩ := exists_readPost_of_backed hAlt1 hOk1 hBk1'
    obtain ⟨hSc2, hRes2⟩ :=
      h2 low { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } hRP
    have hSc2t : Translate.InScope t (BitVec.addInt va 8) acc c :=
      inScope_of_regs_mem_cs hSc2 hrt hMemEq
    have hcfgU2 : Translate.cfgAt u (BitVec.addInt va 8) = some c
      := hFT.cfgAt_some_of_regs hSc2.cfg rfl
    have hcfgX2 : Translate.cfgAt sX (BitVec.addInt va 8) = some c :=
      (hI.1.1.2.2.2.2.1 _).symm.trans hcfgU2
    refine ⟨c, hSc2t, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX2 halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t =
        Translate.memOf { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } := by
      unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hrb⟩ := hRes2 alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by
      have hrb' := readBacked_to_isSome hrb
      simpa only [hMemEq] using hrb'⟩

omit hSU in
private theorem memRead_single_core
    {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Translate.Cfg}
    (pair useRead0 : Bool)
    (hSc : Translate.InScope u va acc c)
    (hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (hTy : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (hRcw : acc.rcw = false) (hMem : MemPremises u)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hInQ : inQuantity16 va n)
    (hp8 : pair = true → inQuantity16 va n →
      IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true →
      (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = false →
      n = 8 ∨ n = 16)
    (hOk : ∀ alt ∈ (Translate.translate c (Translate.memOf u)
      (Translate.accessOf acc (IsAligned__1 va
        (if pair then Int.toNatChecked ((n : Int).ediv 2) else n))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, Translate.isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((Translate.applyUpdate c.ee u.mem alt.update).get? (pa + i)).isSome) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u)
      (if useRead0 then (if pair = false then Mem_read va n acc u else Mem_read__1 va n acc pair u)
       else Mem_read__1 va n acc pair u) := by
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  refine memRead_dispatch hI pair useRead0 hSc hTy hRcw hMem hn hp8
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht)
    (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
  cases hrc with
  | single _ _ hAddr hK hMemEq hAl =>
    subst addr; subst k; subst hAl
    have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
    refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
      ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
    have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
    rw [hmEq] at halt
    obtain ⟨hmm, hlt, hbk⟩ := hOk alt halt pa attrs ng gp hok
    exact ⟨hmm, hlt, by simpa only [hMemEq] using hbk⟩
  | simdLo hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | simdHi hAs hN h8 =>
    have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
      rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
        hSPr.isAligned1_of va 8 (by omega) h8]; rfl
    exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
  | pairLo _ hnq => exact (hnq hInQ).elim
  | pairHi _ hnq => exact (hnq hInQ).elim
  | straddle0 hnq => exact (hnq hInQ).elim
  | straddleI hnq => exact (hnq hInQ).elim


theorem readFrame {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (hP : MemReadPremise u va n acc) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u) (Mem_read va n acc u) := by
    rcases hP with
      ⟨c, hSc, hNotSimd, hn, hLoad, _, hInQ, hMem, _, hOk⟩ |
      ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
      ⟨c, hSc, hNotSimd, hLoad, _, hn, hMem, _, hOkInQ, hScAll, hLanes⟩ |
      ⟨c, hSc, hGpr, hExcl, hRcw, hMem, _, hn, hOkInQ⟩ |
      ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
      ⟨rfl, c, h16, _, hSc, hLoad, hAs, hMem, _, h1, h2⟩ |
      ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, hn, hNotQ⟩
    · exact memRead_single_core hI false true hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
        hn hInQ (fun h => by cases h) hOk
    · exact memRead_byteCross_core hI false true hSc hScAll hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
    · by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hI false true hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
          hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
          rcases hn with rfl | h | h | h | h
          · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
          all_goals omega
        have hNotAl : IsAligned__1 va (n : Int) = false := by
          apply hSU.isAligned1_false va n hn
          cases ha : isAligned va n
          · rfl
          · exact (hInQ (hSP.inQuantity16_of_aligned hn ha)).elim
        exact memRead_byteCross_core hI false true hSc (hScAll hInQ) hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn2 hNotAl hInQ (hLanes hInQ)
    · have hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false :=
        by
        rw [hGpr]; rfl
      by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hI false true hSc hNotSimd (.inl hGpr) hRcw hMem
          hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
        exact memRead_dispatch hI false true hSc (.inl hGpr) hRcw hMem hn
          (fun h => by cases h) ⟨rfl, hI.1.1.2.2.2.2.2⟩
          (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
            ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
          (fun t ht => ht)
          (fun _ _ _ _ _ _ _ hrc => by
            cases hrc with
            | single hq => exact (hInQ hq).elim
            | simdLo hAs => rw [hGpr] at hAs; cases hAs
            | simdHi hAs => rw [hGpr] at hAs; cases hAs
            | pairLo hp => cases hp
            | pairHi hp => cases hp
            | straddle0 _ _ hne => rw [hExcl] at hne; cases hne
            | straddleI _ _ hne => rw [hExcl] at hne; cases hne)
    · exact memRead_simdHalves_core hI false true hSc hLoad hAs hMem h8 h1 h2
    · exact memRead_simdHalves_core hI false true hSc hLoad hAs hMem (by omega) h1 h2
    · exact memRead_fault0_core hI false true hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn (fun h => by cases h) hNotQ


theorem readErrorCalls [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {W : Footprint} {r : State} (back : DataMemoryBacked r) (mem : MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.read] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | read va n acc =>
      have q : PartTakenQ u (.mem (.read va n acc)) := hq.scope
      have hp := leaves.memReadPremise_of_readQ_any (va := va) back mem hi.1 (readQ_of q)
      have res := readFrame hi.1 hp
      change RunOK2 _ _ _ ((Call.mem (.read va n acc)).run u) at res
      cases he : (Call.mem (.read va n acc)).run u with
      | ok v t =>
        rw [he] at res
        exact ⟨fun _ => ⟨res.1, by rw [res.2]; exact hi.2⟩, fun _ => trivial⟩
      | error e t =>
        rw [he] at res
        cases e <;> try contradiction
        obtain ⟨allowed, outcome⟩ := res
        constructor <;> intro _ <;> refine ⟨allowed, ?_⟩ <;>
          split at outcome <;> first | contradiction | simp_all only [ite_true] <;>
            exact fun _ => ⟨outcome.1, outcome.2.1.trans (projRegs_of_execInvP hi)⟩
    | _ => simp [Call.kind,Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind,Exc.kind] at hk
  | _ => simp [Call.kind] at hk

private theorem readPairFrame {W : Footprint} {sX u : State}
    (hI : ExecInvW W sX u) {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair : Bool} (hP : MemReadPPremise u va n acc pair) :
    RunOK2 (fun t => ExecInvW W sX t ∧ t.regs = u.regs) (fun _ => False)
      (ReadTerminal u) (Mem_read__1 va n acc pair u) := by
    rcases hP with
      ⟨c, hSc, hNotSimd, hn, hPair8, hLoad, _, hInQ, hMem, _, hOk⟩ |
      ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
      ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
      ⟨rfl, c, hSc, hLoad, hMem, hn8, hAlHalf, hNotQ, hNotSimd, _, h1, h2⟩ |
      ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ⟩ |
      ⟨rfl, _, hRP0⟩ |
      ⟨rfl, c, hSc, hNotSimd, hLoad, hOrd, hn, hMem, _, hNotAlIf, hOkInQ, hScAll, hLanes⟩ |
      ⟨rfl, c, hSc, hFault, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ⟩
    · refine memRead_single_core hI pair false hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
        hn hInQ (fun hp _ _ _ => hPair8 hp) ?_
      have hAlEq : isAligned va (if pair then n / 2 else n) =
          IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else n) := by
        cases pair
        · simp only [Bool.false_eq_true, ite_false]
          exact isAligned_eq_isAligned1_cs va n hn
        · simp only [ite_true]
          exact isAligned_eq_isAligned1_half va n (hPair8 rfl)
      rwa [← hAlEq]
    · exact memRead_byteCross_core hI pair false hSc hScAll hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
    · exact memRead_simdHalves_core hI pair false hSc hLoad hAs hMem h8 h1 h2
    · have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn8 with rfl | rfl <;> omega
      have hAl1 : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = true := by
        rw [← isAligned_eq_isAligned1_half va n hn8]; exact hAlHalf
      have hHalfEq : Int.toNatChecked ((n : Int).ediv 2) = readHalf n := by
        rcases hn8 with rfl | rfl <;> rfl
      let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
      refine memRead_dispatch hI true false hSc hLoad.data hLoad.plain.2.2 hMem hn5
        (fun _ _ _ _ => hn8) ⟨rfl, hI.1.1.2.2.2.2.2⟩
        (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
          ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
        (fun t ht => ht)
        (fun t addr k aligned ⟨hrt, hTIt⟩ hk hqk hrc => ?_)
      cases hrc with
      | single hq => exact (hNotQ hq).elim
      | simdLo hAs hN h8 =>
        have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
          rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
            hSPr.isAligned1_of va 8 (by omega) h8]; rfl
        exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
      | simdHi hAs hN h8 =>
        have : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = true := by
          rw [hAs, hN, show (8 : Int) = ((8 : Nat) : Int) from rfl,
            hSPr.isAligned1_of va 8 (by omega) h8]; rfl
        exact absurd (hNotSimd.symm.trans this) Bool.false_ne_true
      | straddle0 _ _ _ hna =>
        simp only [ite_true] at hna
        exact absurd (hna.symm.trans hAl1) Bool.false_ne_true
      | straddleI _ _ _ hna =>
        simp only [ite_true] at hna
        exact absurd (hna.symm.trans hAl1) Bool.false_ne_true
      | pairLo _ _ _ hAl _ hAddr hK hMemEq =>
        subst aligned; subst addr; subst k
        have hcfgX : Translate.cfgAt sX va = some c := (hI.1.1.2.2.2.2.1 va).symm.trans hSc.cfg
        refine ⟨c, inScope_of_regs_mem_cs hSc hrt hMemEq, fun alt halt =>
          ⟨⟨hrt, takenInv_of_alt hTIt hcfgX halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
        have hmEq : Translate.memOf t = Translate.memOf u := by unfold Translate.memOf; rw [hMemEq]
        rw [hmEq] at halt
        obtain ⟨hmm, hlt, hrb⟩ := h1 alt halt pa attrs ng gp hok
        rw [hHalfEq]
        exact ⟨hmm, hlt, by have := readBacked_to_isSome hrb; simpa only [hMemEq] using this⟩
      | pairHi _ _ _ hAl _ hAddr hK c1 hSc1 alt1 hAlt1 pa1 a1 g1 p1 hOk1 hMemEq hBk1 =>
        subst aligned; subst addr; subst k
        have hcEq : c1 = c := Option.some.inj (hSc1.cfg.symm.trans hSc.cfg)
        subst c1
        have hBk1' : ∀ i < readHalf n,
            ((Translate.applyUpdate c.ee u.mem alt1.update).get? (pa1 + i)).isSome := by
          rw [← hHalfEq]; simpa only [hMemEq] using hBk1
        obtain ⟨low, hRP⟩ := exists_readPost_of_backed hAlt1 hOk1 hBk1'
        obtain ⟨hSc2, hRes2⟩ := h2 low { u with
          mem := Translate.applyUpdate c.ee u.mem alt1.update } hRP
        rw [hHalfEq]
        have hSc2t := inScope_of_regs_mem_cs hSc2 hrt hMemEq
        have hcfgX2 : Translate.cfgAt sX (BitVec.addInt va (readHalf n)) = some c :=
          (hI.1.1.2.2.2.2.1 _).symm.trans (hFT.cfgAt_some_of_regs hSc2.cfg rfl)
        refine ⟨c, hSc2t, fun alt halt =>
          ⟨⟨hrt, takenInv_of_alt hTIt hcfgX2 halt⟩, fun pa attrs ng gp hok => ?_⟩⟩
        have hmEq : Translate.memOf t =
            Translate.memOf { u with mem := Translate.applyUpdate c.ee u.mem alt1.update } := by
          unfold Translate.memOf; rw [hMemEq]
        rw [hmEq] at halt
        obtain ⟨hmm, hlt, hrb⟩ := hRes2 alt halt pa attrs ng gp hok
        exact ⟨hmm, hlt, by have := readBacked_to_isSome hrb; simpa only [hMemEq] using this⟩
    · have hn5 : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by rcases hn with h | h | h | h <;> omega
      exact memRead_fault0_core hI pair false hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn5 (fun _ => hNotAl) hNotQ
    · -- pair = false ∧ MemReadPremise u va n acc
      rcases hRP0 with
        ⟨c, hSc, hNotSimd, hn, hLoad, _, hInQ, hMem, _, hOk⟩ |
        ⟨c, hSc, hScAll, hNotSimd, hLoad, hMem, _, hn, hNotAl, hNotQ, hLanes⟩ |
        ⟨c, hSc, hNotSimd, hLoad, _, hn, hMem, _, hOkInQ, hScAll, hLanes⟩ |
        ⟨c, hSc, hGpr, hExcl, hRcw, hMem, _, hn, hOkInQ⟩ |
        ⟨rfl, c, hSc, hLoad, hAs, hMem, h8, _, _, h1, h2⟩ |
        ⟨rfl, c, h16, _, hSc, hLoad, hAs, hMem, _, h1, h2⟩ |
        ⟨c, hSc, hFault, hNotSimd, hLoad, hMem, hn, hNotQ⟩
      · exact memRead_single_core hI false false hSc hNotSimd hLoad.data hLoad.plain.2.2
          hMem
          hn hInQ (fun h => by cases h) hOk
      · exact memRead_byteCross_core hI false false hSc hScAll hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn hNotAl hNotQ hLanes
      · by_cases hInQ : inQuantity16 va n
        · exact memRead_single_core hI false false hSc hNotSimd hLoad.data hLoad.plain.2.2
            hMem
            hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
              obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
              exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
        · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
            rcases hn with rfl | h | h | h | h
            · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
            all_goals omega
          have hNotAl : IsAligned__1 va (n : Int) = false := by
            apply hSU.isAligned1_false va n hn
            cases ha : isAligned va n
            · rfl
            · exact (hInQ (hSP.inQuantity16_of_aligned hn ha)).elim
          exact memRead_byteCross_core hI false false hSc (hScAll hInQ) hNotSimd hLoad.data
            hLoad.plain.2.2 hMem hn2 hNotAl hInQ (hLanes hInQ)
      · have hNotSimd : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false
          := by
          rw [hGpr]; rfl
        by_cases hInQ : inQuantity16 va n
        · exact memRead_single_core hI false false hSc hNotSimd (.inl hGpr) hRcw hMem
            hn hInQ (fun h => by cases h) (fun alt halt pa attrs ng gp hok => by
              obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
              exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
        · let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
          exact memRead_dispatch hI false false hSc (.inl hGpr) hRcw hMem hn
            (fun h => by cases h) ⟨rfl, hI.1.1.2.2.2.2.2⟩
            (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
              ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
            (fun t ht => ht)
            (fun _ _ _ _ _ _ _ hrc => by
              cases hrc with
              | single hq => exact (hInQ hq).elim
              | simdLo hAs => rw [hGpr] at hAs; cases hAs
              | simdHi hAs => rw [hGpr] at hAs; cases hAs
              | pairLo hp => cases hp
              | pairHi hp => cases hp
              | straddle0 _ _ hne => rw [hExcl] at hne; cases hne
              | straddleI _ _ hne => rw [hExcl] at hne; cases hne)
      · exact memRead_simdHalves_core hI false false hSc hLoad hAs hMem h8 h1 h2
      · exact memRead_simdHalves_core hI false false hSc hLoad hAs hMem (by omega) h1 h2
      · exact memRead_fault0_core hI false false hSc hFault hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn (fun h => by cases h) hNotQ
    · -- pair = true ∧ ordered (acqsc || acqpc || relsc = true)
      have hSpecTrue : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) =
        true := by
        cases h1 : acc.acqsc <;> cases h2 : acc.acqpc <;> cases h3 : acc.relsc <;>
          simp_all
      by_cases hInQ : inQuantity16 va n
      · exact memRead_single_core hI true false hSc hNotSimd hLoad.data hLoad.plain.2.2 hMem
          hn hInQ (fun _ _ _ hns => absurd (hns.symm.trans hSpecTrue) Bool.false_ne_true)
          (fun alt halt pa attrs ng gp hok => by
            obtain ⟨hmm, hlt, hrb⟩ := hOkInQ hInQ alt halt pa attrs ng gp hok
            exact ⟨hmm, hlt, readBacked_to_isSome hrb⟩)
      · have hn2 : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
          rcases hn with rfl | h | h | h | h
          · exact (hInQ (hSP.inQuantity16_of (by omega) (by omega))).elim
          all_goals omega
        exact memRead_byteCross_core hI true false hSc (hScAll hInQ) hNotSimd hLoad.data
          hLoad.plain.2.2 hMem hn2 (hNotAlIf hInQ) hInQ (hLanes hInQ)
    · exact memRead_fault0_core hI true false hSc hFault hNotSimd hLoad.data
        hLoad.plain.2.2 hMem hn (fun _ => hNotAl) hNotQ

theorem readPairErrorCalls [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    {W : Footprint} {r : State} (back : DataMemoryBacked r) (mem : MemPremises r)
    (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.readP] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | readP va n acc pair =>
      have q : PartTakenQ u (.mem (.readP va n acc pair)) := hq.scope
      have hp := leaves.memReadPPremise_of_readPQ_any (va := va) back mem hi.1 (readPQ_of q)
      have res := readPairFrame hi.1 hp
      change RunOK2 _ _ _ ((Call.mem (.readP va n acc pair)).run u) at res
      cases he : (Call.mem (.readP va n acc pair)).run u with
      | ok v t =>
        rw [he] at res
        exact ⟨fun _ => ⟨res.1, by rw [res.2]; exact hi.2⟩, fun _ => trivial⟩
      | error e t =>
        rw [he] at res
        cases e <;> try contradiction
        obtain ⟨allowed, outcome⟩ := res
        constructor <;> intro _ <;> refine ⟨allowed, ?_⟩ <;>
          split at outcome <;> first | contradiction | simp_all only [ite_true] <;>
            exact fun _ => ⟨outcome.1, outcome.2.1.trans (projRegs_of_execInvP hi)⟩
    | _ => simp [Call.kind,Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind,Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end CertiFFI.Card.Execution.Release.Export.ReadCalls
