# SPDX-License-Identifier: Apache-2.0
"""Frame the exact saved bytes through a sequence of recorded BL edges."""
from .encodings import require, signed


def saved_slots(plan, rows):
    """Offsets are relative to the bottom of the transitive stack.

    Return obligations, not a claim that a store wrote the entry value.
    The prefix must establish each one before the first child.
    """
    sp = plan.depth
    slots = []
    for row in rows:
        tag, f = row.tag, row.fields
        if row.flow != "next":
            break
        if tag in ("subImm", "addImm") and f[1] == 31:
            require(f[:3] == (1, 31, 31), "nonconstant stack adjustment")
            sp += (-1 if tag == "subImm" else 1) * (f[3] << (12*f[4]))
        elif tag in ("stp", "stpPre") and f[3] == 31:
            width, imm, hi, _, lo = f
            off = sp + (8 if width else 4) * signed(imm, 7)
            if tag == "stpPre":
                sp = off
            if 19 <= lo < 31 or 19 <= hi < 31:
                require(width == 1 and lo < 31 and hi < 31, "unsupported saved pair")
                slots.append((off, (lo, hi)))
        elif tag == "strU" and f[2] == 31 and 19 <= f[3] < 31:
            require(f[0] == 1, "unsupported spill width")
            slots.append((sp + 8*f[1], (f[3],)))
        elif tag in ("stpPost", "ldpPre", "ldpPost") and f[3] == 31:
            raise ValueError("unexpected stack writeback before save")
    end = plan.depth - plan.spec.frame
    for off, regs in sorted(slots):
        require(end <= off and off+8*len(regs) <= plan.depth, "overlapping or invalid save")
        end = off + 8*len(regs)
    return tuple(slots)


def _local_saves(slots):
    """Use Returns.frame only outside both child footprints."""
    fields, apart, proof = [], [], []
    for off, regs in slots:
        size = len(regs)*8
        pos = f"(stackBase + {off}#64)"
        fields.append(f"  span{off} : SpanAt P {pos} {size} 8")
        v = "(el0ReadByte? (seeReset s))"
        if len(regs) == 2:
            lo, hi = regs
            value = f"SavedPair {v} {pos} orig.regs.gpr[{lo}] orig.regs.gpr[{hi}]"
        else:
            value = (f"∀ j < 8, {v} ({pos} + BitVec.ofNat 64 j) = "
                     f"some (orig.regs.gpr[{regs[0]}].extractLsb' (8*j) 8)")
        fields.append(f"  value{off} : {value}")
        apart += [f"  dst{off} : Apart dst 32 {pos} {size}",
                  f"  stack{off} : Apart stack depth {pos} {size}"]
        proof.append(f"""  · exact old.span{off}
  · intro j hj
    refine Eq.trans ?_ (old.value{off} j hj)
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
    exact ret.frame _ (ret.mem.low _ (old.span{off}.covers j hj))
      ((ok.dst{off}).excludes ok.output old.span{off} j hj)
      ((ok.stack{off}).excludes ok.budget old.span{off} j hj)""")
    return f"""
structure Saves (P : VA → Prop) (stackBase : VA) (orig s : State) : Prop where
  filled : Filled P (el0ReadByte? (seeReset s))
{chr(10).join(fields)}

structure Clear (P : VA → Prop) (stackBase dst stack : VA) (depth : Nat) : Prop where
  output : SpanAt P dst 32 8
  budget : SpanAt P stack depth 16
{chr(10).join(apart)}

variable {{plan : AccessPlan}} {{P : VA → Prop}} {{E : Env}} {{stackBase : VA}} {{orig : State}}

theorem Saves.resume {{u t : State}} {{dst stack : VA}} {{depth : Nat}}
    (old : Saves P stackBase orig u) (ret : Returns E P dst stack depth u t)
    (ok : Clear P stackBase dst stack depth) : Saves P stackBase orig t := by
  constructor
  · exact ret.mem.present
{chr(10).join(proof)}
"""


def frame_code(plan, rows, shared_spills):
    """Either transport a single 32-byte output locally or consume the
    saved bytes from the shared resume proof on the actual returned state.
    """
    if shared_spills:
        own = plan.depth - plan.spec.frame
        require(own >= 0, "frame exceeds stack depth")
        # At a loop cut the next BL may need an arbitrary iteration's
        # snapshot, not just the initial state's saved bytes.
        progress = ""
        project = ""
        if plan.spec.loops and plan.calls:
            progress = f"""
  Walks (seeReset orig) (seeReset s) ∧
  s.regs.SP_EL0 = stackBase + {own}#64 ∧"""
            project = """
theorem Saves.ofLive {a : Args} {s₀ s : State} {anchor : Nat → Option VA}
    (h : Persistent.Live P a s₀ anchor s) : Saves P a.stack s₀ s :=
  ⟨h.walk,h.sp,h.mem.present,h.saved⟩

theorem Saves.live {E : Env} {a : Args} {s₀ s : State}
    (old : Saves P a.stack s₀ s) (h : Ready E P a s₀) :
    Persistent.Live P a s₀ (fun _ => none) s :=
  ⟨⟨fun q hq => old.1.normal (h.memory.normal q hq),h.memory.low,old.2.2.1⟩,
    old.2.1,old.1,old.2.2.2,fun _ _ _ _ hx => nomatch hx⟩
"""
        saves = f"""
abbrev Saves (P : VA → Prop) (stackBase : VA) (orig s : State) :={progress}
  Filled P (el0ReadByte? (seeReset s)) ∧
  Spills.Saved (el0ReadByte? (seeReset s)) (stackBase + {own}#64) orig.regs.gpr

variable {{plan : AccessPlan}} {{P : VA → Prop}} {{stackBase : VA}} {{orig : State}}
{project}"""
        extra, evidence = "", "Saves P stackBase orig t"
        unpack, result = "saved", "saved"
    else:
        saves = _local_saves(saved_slots(plan, rows))
        extra = " dst stack depth"
        evidence = "Returns E P dst stack depth u t ∧ Clear P stackBase dst stack depth"
        unpack, result = "ret,ok", "old.resume ret ok"
    return saves + f"""
def Child (E : Env) (plan : AccessPlan) (P : VA → Prop) (stackBase : VA)
    (orig : State) {{pc target : VA}} {{w : BitVec 32}} {{imm : BitVec 26}}
    (_site : BlSite env pc target w imm) (A B : State → Prop) : Prop :=
  BlSite E pc target w imm ∧
  (∃ align, plan pc = some (.bl imm,align)) ∧
  ∀ u v, At E pc u → A u → Saves P stackBase orig u →
    BlPost u v imm → Run E 1 u v → At E target v →
    ∃ n t{extra}, Run E n v t ∧ At E (pc + 4#64) t ∧ B t ∧
      {evidence} ∧
      Recorded plan E P n v t

theorem Child.record {{F : Env}} {{pc target next : VA}} {{A B : State → Prop}}
    {{w : BitVec 32}} {{imm : BitVec 26}} {{site : BlSite env pc target w imm}}
    (h : Child F plan P stackBase orig site A B)
    (good : F.Safe) (det : OpStep.CodeDet F.code)
    (resume : pc + 4#64 = next) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20) :
    RecordedContract plan F P pc next (fun u => A u ∧ Saves P stackBase orig u)
      (fun t => B t ∧ Saves P stackBase orig t) := by
  rintro u cur ⟨a,old⟩
  obtain ⟨actual,⟨_,placed⟩,body⟩ := h
  obtain ⟨v,jump,atV,bp,linkLog⟩ :=
    Recorded.stepBl (P := P) good det actual cur placed plain
  obtain ⟨n,t{",d,p,k" if extra else ""},run,pos,b,{unpack},log⟩ := body u v cur a old bp jump atV
  rw [resume] at pos
  exact ⟨1+n,t,jump.append run,pos,⟨b,{result}⟩,linkLog.append log⟩
"""


def pieces(rows, first, last):
    """Split a straight region at each call, including adjacent calls."""
    require(0 <= first < last < len(rows), "invalid region")
    out = []
    start = first
    for i in range(first, last):
        r = rows[i]
        if r.flow == "call":
            require(r.targets[1:] == (i+1,), "invalid BL continuation")
            if start < i:
                out.append((start, i, False))
            out.append((i, i+1, True))
            start = i+1
        else:
            require(r.flow == "next" and r.targets == (i+1,), "branch inside straight region")
    if start < last:
        out.append((start, last, False))
    return out


def framed(prop, frame):
    return f"(fun s => ({prop}) s ∧ Saves P {frame} s)"


def path(parts, pre, post, size=None, frame="stackBase orig"):
    """The endpoints use the same remaining rank as each intermediate cut."""
    first, last = parts[0][0], parts[-1][1]
    rank = " k" if size else ""
    quantifier = f"∀ k < {size}, " if size else ""
    names = {i: f"cut{i}{rank}" for i, _, _ in parts[1:]}
    params = []
    if any(call for _, _, call in parts):
        params.append("    (good : E.Safe) (det : OpStep.CodeDet E.code)")
    if names:
        typ = ("Nat → " if size else "") + "State → Prop"
        params.append(f"    ({' '.join(f'cut{i}' for i in names)} : {typ})")
    names.update({first: pre, last: post})
    terms = []
    for i, j, call in parts:
        left, right = names[i], names[j]
        role = "child" if call else "block"
        name = f"{role}{i}"
        term = f"({name} k hk)" if size else name
        if call:
            edge = f"Child E plan P {frame} bl_{i} ({left}) ({right})"
            term = (f"({term}.record (next := loc {j}) good det (by unfold pc_{i} loc; "
                    "rw [BitVec.add_assoc]; rfl) (by decide))")
        else:
            edge = f"RecordedContract plan E P (loc {i}) (loc {j})\n      {framed(left, frame)} {framed(right, frame)}"
        params.append(f"    ({name} : {quantifier}{edge})")
        terms.append(term)
    term = terms[-1]
    for t in reversed(terms[:-1]):
        term = f"{t}.seq ({term})"
    return "\n".join(params), term
