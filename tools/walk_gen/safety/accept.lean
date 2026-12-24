/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! Decide what an author file may say, and whether its finished certificate counts.

This file is run as a program (`lean --run`). It never elaborates the author's text.

* `syntax FILE START MODULE` parses the rendered author file with the parsers of the given
  module and refuses everything except plain definitions, theorems, namespaces, `open`,
  comments and the layout and certify lines.
  The runner asks twice, with the small module that declares those lines before the build, and
  with the modules the author file imports after it. Both answers must agree.
* `model FILE START NAMESPACE` is the second question. It also inspects each elaborated model and
  every definition of the author's below it: each instance must be the one the library alone
  supplies. This decides that `+` and `2` in the model mean what they usually mean. It also
  refuses a number that its type cannot hold, such as `256` on eight bits, which would mean 0, and
  a definition that hides a library name of the same spelling. It adds each model's parameter names,
  says which numbers it could not compute or are out of range in a signed comparison, names the parameters that it never uses and gives what the
  pass message shows of the file.
* `numbers FILE START NAMESPACE OLEAN` looks for such numbers only, after the author's proof
  failed. It can explain a failure and never accepts anything.
* `accept NAMESPACE LAYOUT REQUEST` sends every constant of the run's four modules to
  a new kernel, on top of the library modules only, and asks that kernel for theorems whose
  statements are written here, with the declared registers, bounds and overlap relation, and
  name the author's model. Axioms are read off those constants. The request is a JSON array with one
  object per certify line, `{symbol, model, shape, cases, interrupted}`. Either all of them hold or
  none counts. The statement for interrupted runs is made here from `Spec`. The one in the generated
  module is not trusted.
  It reads compiled modules only, not the author's text.

Each command is its own process: a second import in one process cannot share memory with the first.

All commands print one JSON object. A nonzero exit means that nothing was accepted. -/

open Lean Parser
open Lean.Meta (MetaM)

namespace PageOne

structure Refusal where
  pos : String.Pos.Raw
  why : String

/-- Everything the runner compares with its own reading of the file. -/
structure Declared where
  symbol : Name
  certify : String
  model : Name

structure Reading where
  layout : String := ""
  /-- The certify lines in file order. -/
  certs : Array Declared := #[]
  stxs : Array Syntax := #[]
  /-- Definitions and theorems with their full names. -/
  decls : Array (Name × Syntax) := #[]

structure Scope where
  ns : Name := .anonymous
  label : Option Name := none
  opens : List Name := []

structure State where
  env : Environment
  scopes : List Scope
  spaces : NameSet := {}
  preamble : List Name := []
  switches : Name → Bool := fun _ => false
  «at» : String.Pos.Raw := 0  -- Where the current command starts.
  defs : NameSet := {}
  reading : Reading := {}

abbrev M := StateT State (Except Refusal)

def refuse (stx : Syntax) (why : String) : M α := do
  throw ⟨stx.getPos?.getD (← get).«at», why⟩

def certifyKinds : Name := `CertiFFI.Card.Entry.CallSafety.Certify

/-- Library namespaces an author may open. `opened` refuses any with scoped syntax, instances or
other scoped entries, so that opening one only shortens names. -/
def library : List Name :=
  [`Nat, `Bool, `Prod, `Option, `CertiFFI.Card.Entry.CallSafety.Scalar]

/-- Does `open n` or `namespace n` switch anything on? Many library namespaces do: BitVec and Int
have scoped syntax, List has scoped operators and Fin has scoped numerals. -/
def scopedEntries (exts : Array (ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry
    EnvExtensionState)) (env : Environment) (n : Name) : Bool :=
  exts.any fun ext => (ext.ext.getState env).scopedEntries.map.contains n

/-- Terms and tactics that run author code in the elaborator, or change how later text is read. -/
def escapes : NameSet := .ofList [
  ``Lean.byElab, ``Lean.includeStr, ``Lean.Parser.Tactic.runTac,
  ``Lean.Parser.Tactic.nativeDecide,
  ``Lean.Parser.Term.unsafe, ``Lean.Parser.Term.set_option, ``Lean.Parser.Tactic.set_option,
  ``Lean.Parser.Term.open, ``Lean.Parser.Tactic.open, ``Lean.Parser.Tactic.Grind.setOption,
  ``Lean.Parser.Term.leading_parser, ``Lean.Parser.Term.trailing_parser,
  ``Lean.Parser.Term.attributes, ``Lean.Parser.Term.idbg]

/-- Words refused wherever they occur. `native` is the option of `decide`. -/
def words : List String := ["sorry", "admit", "native_decide", "bv_decide", "native"]

/-- Descend into every term and tactic. -/
partial def inner (stx : Syntax) : M Unit := do
  let kind := stx.getKind
  match stx with
  | .atom _ w | .ident _ _ (.str .anonymous w) _ =>
    if words.contains w then refuse stx s!"'{w}' is not allowed"
  | _ => pure ()
  if stx.isQuot then refuse stx "syntax quotations are not allowed"
  if escapes.contains kind then
    refuse stx s!"'{(stx.getHead?.map (·.getAtomVal)).getD kind.toString}' is not allowed here"
  if let some commands := (parserExtension.getState (← get).env).categories.find? `command then
    if commands.kinds.contains kind then refuse stx "commands are not allowed inside a term"
  for arg in stx.getArgs do inner arg

/-- What a definition may be written with. Notation of the core library, such as `term_+_`, is
covered by its prefix. `fieldIdxKind` is the number in `p.1`. Local instances, `@`, named arguments and `do` are not in the list. -/
def forms : NameSet := .ofList [
  nullKind, groupKind, choiceKind, numLitKind, fieldIdxKind, strLitKind, charLitKind, scientificLitKind, hygieneInfoKind,
  ``Command.declId, ``Command.optDeclSig, ``Command.declSig, ``Command.declValSimple,
  ``Command.declValEqns, ``Term.typeSpec, ``Term.explicitBinder, ``Term.implicitBinder,
  ``Term.app, ``Term.paren, ``Term.typeAscription, ``Term.tuple, ``Term.anonymousCtor,
  ``Term.hygienicLParen, ``Term.fun, ``Term.basicFun, ``Term.hole, ``Term.cdot, ``Lean.binderIdent, ``Term.proj, ``Term.type, ``Term.sort, ``Term.prop,
  ``Term.arrow, ``Term.depArrow, ``Term.forall, ``Term.dotIdent, ``Term.show, ``Term.pipeProj,
  ``Term.let, ``Term.letConfig, ``Term.letDecl, ``Term.letIdDecl, ``Term.letId, ``Term.letPatDecl,
  ``Term.match, ``Term.matchAlts, ``Term.matchAltsWhereDecls, ``Term.matchAlt, ``Term.matchDiscr, ``Term.whereDecls,
  ``Term.letRecDecl, ``Term.letEqnsDecl, ``Termination.suffix, ``termIfThenElse, ``termDepIfThenElse]

/-- Notation of the core library, such as `term_+_` or `BitVec.«term__#__»`. -/
def notation? : Name → Bool
  | .str _ s => s.startsWith "term"
  | _ => false

/-- Read a definition. Proofs inside it, as in `by omega`, follow the rules for proofs. -/
partial def plain (stx : Syntax) (inExists : Bool := false) : M Unit := do
  let kind := stx.getKind
  if [``Term.byTactic, ``Termination.terminationBy, ``Termination.decreasingBy].contains kind ||
      !(stx matches .node ..) then inner stx
  else
    -- The explicit binder grammar is shared with other notation. Admit it
    -- only below ∃ and recursively check each binder type and the body.
    let binder := inExists && [``Lean.explicitBinders, ``Lean.unbracketedExplicitBinders,
                                ``Lean.bracketedExplicitBinders].contains kind
    unless forms.contains kind || notation? kind || binder do
      refuse stx s!"'{(stx.getHead?.map (·.getAtomVal)).getD ""}' is not supported in a definition ({kind})"
    let passBinder := kind == ``«term∃_,_» || binder || (inExists && kind == nullKind)
    for arg in stx.getArgs do plain arg passBinder

def current : M Scope := return (← get).scopes.headD {}

/-- Entering a namespace switches on its scoped entries. A new namespace has none. -/
def enter (stx : Syntax) (name : Name) : M Unit := do
  let s ← get
  let mut n := name
  while !n.isAnonymous do
    if s.env.isNamespace n && !s.spaces.contains n then
      refuse stx s!"namespace {n} belongs to a library"
    n := n.getPrefix

/-- Resolve `open` as Lean does, with every namespace opened so far. -/
def opened (id : Syntax) : M (List Name) := do
  let s ← get
  let here ← current
  let env := s.spaces.toList.foldl (fun e n => e.registerNamespace n) s.env
  let opens := (s.scopes.flatMap (·.opens) ++ s.preamble).map (OpenDecl.simple · [])
  let found := (ResolveName.resolveNamespace env here.ns opens id.getId).eraseDups
  if found.isEmpty then
    -- The first reading knows few library modules. The second one decides.
    if library.contains id.getId then return [id.getId]
    refuse id s!"unknown namespace {id.getId}"
  for n in found do
    unless s.spaces.contains n || (library.contains n && !s.switches n) do
      refuse id s!"open is limited to namespaces of this file and {library}, not {n}"
  return found

partial def spaces (s : NameSet) (n : Name) : NameSet :=
  if n.isAnonymous then s else spaces (s.insert n) n.getPrefix

def declId (stx : Syntax) : M Name := do
  let id := stx[0]
  let raw := id.getId
  let here ← current
  let name := if (`_root_).isPrefixOf raw then raw.replacePrefix `_root_ .anonymous
    else here.ns ++ raw
  if name.hasMacroScopes || name.isAnonymous then refuse id "unsupported declaration name"
  enter id name.getPrefix
  modify fun s => { s with spaces := spaces s.spaces name.getPrefix }
  return name

/-- Only a doc comment. Lean demands `noncomputable` where a value comes out of a fact by choice, as in `t.1.choose`
for `t : (∃ n : U, n = 5) ∧ True`. Lean then puts the proof in place of `t`, so neither the compiled model nor the pass
message would name `t`, and a reader could not see the 5. -/
def modifiers (stx : Syntax) : M Unit := do
  for i in [1:stx.getNumArgs] do
    let arg := stx[i]
    unless arg.isNone do
      refuse arg s!"modifier '{(arg.getHead?.map (·.getAtomVal)).getD ""}' is not allowed"

def leaves (stx : Syntax) : Array String := Id.run do
  let mut out := #[]
  for s in stx.topDown do
    match s with
    | .atom _ v => out := out.push v
    | .ident _ _ v _ => out := out.push v.toString
    | _ => pure ()
  return out

/-- The model must be one definition of this file. Candidates follow the enclosing namespaces,
then the opened ones. The kernel compares the result with the theorem Lean elaborated. -/
def resolve (id : Syntax) : M Name := do
  let s ← get
  let raw := id.getId
  let here ← current
  let mut n := here.ns
  repeat
    if s.defs.contains (n ++ raw) then return n ++ raw
    if n.isAnonymous then break
    n := n.getPrefix
  let hits := (s.scopes.flatMap (·.opens)).filterMap fun o =>
    if s.defs.contains (o ++ raw) then some (o ++ raw) else none
  match hits.eraseDups with
  | [m] => return m
  | [] => refuse id s!"model {raw} is not a definition in this file"
  | _ => refuse id s!"model {raw} is ambiguous"

def certified (stx : Syntax) : M Unit := do
  let s ← get
  let text := leaves stx
  if stx.getArgs.any (fun a => a matches .atom _ "certify") then
    let symbol := stx[1].getId
    if s.reading.certs.any (·.symbol == symbol) then refuse stx s!"a second certify line for {symbol}"
    unless (← current).ns.isAnonymous do refuse stx "certify belongs outside every namespace"
    let some i := stx.getArgs.findIdx? (fun a => a matches .atom _ "models")
      | refuse stx "missing models"
    let some j := (List.range text.size).find? fun j => text[j-1]? == some "keeps" && text[j]? == some "abi"
      | refuse stx "missing keeps abi"
    let model ← resolve stx[i+1]
    for a in stx.getArgs do inner a
    let certify := String.join (text.extract 0 (j+1)).toList
    modify fun s => { s with reading := { s.reading with
      certs := s.reading.certs.push { symbol, certify, model } } }
  else
    unless s.reading.layout.isEmpty do refuse stx "a second layout line"
    unless (← current).ns.isAnonymous do refuse stx "layout belongs outside every namespace"
    modify fun s => { s with reading := { s.reading with layout := String.join text.toList } }

def command (stx : Syntax) : M Unit := do
  let kind := stx.getKind
  if certifyKinds.isPrefixOf kind then certified stx
  else if kind == ``Command.moduleDoc then pure ()
  else if kind == ``Command.declaration then
    let decl := stx[1]
    let isDef := decl.isOfKind ``Command.definition || decl.isOfKind ``Command.abbrev
    unless isDef || decl.isOfKind ``Command.theorem do
      refuse decl s!"'{(decl.getHead?.map (·.getAtomVal)).getD "declaration"}' is not allowed"
    modifiers stx[0]
    let name ← declId decl[1]
    if decl.isOfKind ``Command.definition && !decl[4].isNone then
      refuse decl[4] "'deriving' is not allowed"
    for a in decl.getArgs do if isDef then plain a else inner a
    if isDef then modify fun s => { s with defs := s.defs.insert name }
    modify fun s => { s with reading := { s.reading with decls := s.reading.decls.push (name, stx) } }
  else if kind == ``Command.namespace then
    let id := stx[1].getId
    let here ← current
    let ns := here.ns ++ id
    enter stx[1] ns
    modify fun s => { s with
      spaces := spaces s.spaces ns, scopes := { ns, label := id } :: s.scopes }
  else if kind == ``Command.section then
    unless stx[0].getArgs.all (·.isNone) do refuse stx[0] "section modifiers are not allowed"
    let label := if stx[1].isNone then none else some stx[1][0].getId
    let here ← current
    modify fun s => { s with scopes := { ns := here.ns, label } :: s.scopes }
  else if kind == ``Command.end then
    let label := if stx[1].isNone then none else some stx[1][0].getId
    let s ← get
    let top :: (rest@(_ :: _)) := s.scopes | refuse stx "nothing to end"
    unless top.label == label do refuse stx "end does not match the innermost scope"
    set { s with scopes := rest }
  else if kind == ``Command.open then
    unless stx[1].isOfKind ``Command.openSimple do
      refuse stx "only 'open NAME ...' is allowed, without in, hiding, renaming or scoped"
    for id in stx[1][0].getArgs do
      let found ← opened id
      modify fun s => match s.scopes with
        | top :: rest => { s with scopes := { top with opens := found ++ top.opens } :: rest }
        | [] => s
  else if kind == ``Command.in then
    refuse stx "'... in' before a command is not allowed"
  else
    refuse stx s!"'{(stx.getHead?.map (·.getAtomVal)).getD kind.toString}' is not allowed"

/-- Use the parser state in force at each command, including what `open` and `namespace` add. -/
def read (env : Environment) (ctx : InputContext) (start : Nat) :
    IO (Except Refusal Reading) := do
  let (_, mps, log) ← parseHeader ctx
  if log.hasErrors then return .error ⟨mps.pos, "invalid generated header"⟩
  let mut pos := mps
  let exts ← scopedEnvExtensionsRef.get
  let mut st : State := { env, scopes := [{}], switches := scopedEntries exts env }
  let mut saved : List Environment := []
  let mut count := 0
  repeat
    let here := st.scopes.headD {}
    let opens := (st.scopes.flatMap (·.opens) ++ st.preamble).map (OpenDecl.simple · [])
    let pmctx := { env := st.env, options := {}, currNamespace := here.ns, openDecls := opens }
    let (stx, next, msgs) := parseCommand ctx pmctx pos {}
    if let some m := msgs.toList.find? (·.severity == .error) then
      -- The parser lists every command it would have taken. Keep what it found instead.
      let why := ((← m.data.toString).splitOn "; expected #guard_msgs").headD ""
      return .error ⟨ctx.fileMap.ofPosition m.pos, "does not parse: " ++ why⟩
    pos := next
    if isTerminalCommand stx then
      unless stx.isOfKind ``Command.eoi do
        return .error ⟨stx.getPos?.getD 0, "the file must be read to its end"⟩
      break
    let offset := (stx.getPos?.getD 0).byteIdx
    if offset < start then
      -- The two `open` lines written by the runner, then possibly its proof budget.
      count := count + 1
      if count == 3 && leaves stx == #["set_option", "maxHeartbeats", "2000000"] then
        continue  -- The runner's proof budget. It cannot change a meaning.
      unless stx.isOfKind ``Command.open && count < 3 do
        return .error ⟨⟨offset⟩, "invalid generated header"⟩
      let simple := stx[1].isOfKind ``Command.openSimple
      for id in stx[1][if simple then 0 else 1].getArgs do
        let n := id.getId
        st := { st with env := parserExtension.activateScoped st.env n,
                        preamble := if simple then n :: st.preamble else st.preamble }
      continue
    let depth := st.scopes.length
    match (command stx).run { st with «at» := ⟨offset⟩ } with
    | .error e => return .error e
    | .ok (_, s) =>
      let mut env := s.env
      if s.scopes.length > depth then saved := env :: saved
      if s.scopes.length < depth then
        env := saved.headD env
        saved := saved.tail
      else
        let top := s.scopes.headD {}
        for n in top.ns :: top.opens do env := parserExtension.activateScoped env n
      st := { s with env, reading := { s.reading with stxs := s.reading.stxs.push stx } }
  unless count == 2 || count == 3 do return .error ⟨⟨start⟩, "invalid generated header"⟩
  if st.reading.layout.isEmpty || st.reading.certs.isEmpty then
    return .error ⟨⟨start⟩, "expected one layout line and at least one certify line"⟩
  return .ok st.reading

/-- Report positions in the author's own file. -/
def located (ctx : InputContext) (start : Nat) (r : Refusal) : Json := Id.run do
  let base := (ctx.fileMap.toPosition ⟨start⟩).line - 1
  let p := ctx.fileMap.toPosition r.pos
  let line := p.line - base
  let lines := ctx.inputString.splitOn "\n"
  return json% { refused: $(r.why), line: $line, column: $(p.column + 1),
                 text: $((lines[p.line - 1]?).getD "") }

unsafe def pristine (mod : Name) : IO Environment := do
  enableInitializersExecution
  importModules #[{ module := mod }] {} (loadExts := true)

/-- Node kinds and words, without positions. -/
partial def outline : Syntax → String
  | .node _ k args => "(" ++ k.toString ++ String.join (args.toList.map outline) ++ ")"
  | .atom _ v => " " ++ v.quote
  | .ident _ _ v _ => " " ++ v.toString.quote
  | .missing => " ?"

def text (r : Reading) : Json :=
  json% { layout: $(r.layout), certify: $(r.certs.map (·.certify)),
          models: $(r.certs.map (·.model.toString)),
          tree: $(String.join (r.stxs.toList.map outline)) }

def load (file : System.FilePath) : IO InputContext := do
  return mkInputContext (← IO.FS.readFile file) file.toString

/-! ## A new kernel -/

/-- The most private part of a module contains all its constants, with proofs. -/
unsafe def constantsIn (file : System.FilePath) : IO (Array Import × Array (Name × ConstantInfo)) := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | throw <| .userError s!"no data in {file}"
  let some (last, _) := parts.back? | throw <| .userError s!"no data in {file}"
  return (first.imports, last.constNames.zip last.constants)

unsafe def constants (mod : Name) : IO (Array Import × Array (Name × ConstantInfo)) := do
  constantsIn (← findOLean mod)

/-- Axioms below some constants, read from the kernel environment itself. -/
def axiomsBelow (env : Kernel.Environment) (roots : List Name) : Except String (Array Name × Nat) := do
  let mut todo := roots.toArray
  let mut seen : Std.HashSet Name := .ofList roots
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    let some ci := env.find? n | throw s!"unknown constant {n}"
    let mut uses := ci.type.getUsedConstants
    match ci with
    | .axiomInfo _ => found := found.push n
    | .inductInfo v => uses := uses ++ v.ctors
    | .ctorInfo v => uses := uses.push v.induct
    | .recInfo v => uses := uses ++ v.all
    | .quotInfo _ => pure ()
    | .defnInfo v | .thmInfo v | .opaqueInfo v => uses := uses ++ v.value.getUsedConstants
    for m in uses do
      unless seen.contains m do
        seen := seen.insert m
        todo := todo.push m
  return (found.qsort Name.lt, seen.size)

/-! ## Instances in the elaborated model -/

namespace Usual
open Meta

/-- All decisions of one proposition agree, so a local one cannot change a value. -/
def decision (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => return (← whnfR body).isAppOf ``Decidable

def classType (type : Expr) : MetaM Bool :=
  return (← isClass? type).isSome && !(← decision type)

/-- The library alone must supply this instance, without local instances or the author's file. -/
def usual (inst : Expr) : MetaM Unit := do
  let type ← inferType inst
  if ← decision type then return
  let same ← withLCtx (← getLCtx) #[] do
    let some found ← (try synthInstance? type catch _ => pure none) | return false
    if found == inst then return true
    isDefEq found inst
  unless same do throwError "the instance {inst} of {type} is not the library's"

/-- A plain number, not an expression with a value. -/
def number? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  e.rawNatLit? <|> if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.consumeMData.rawNatLit? else none

/-- How many values a word type has, if its width is known. -/
def size? (type : Expr) : MetaM (Option (Nat × String)) := do
  let type ← whnf type
  match type.getAppFnArgs with
  | (``BitVec, #[w]) =>
    let some w := (← whnf w).rawNatLit? | return none
    if w > 65536 then return none  -- Do not compute a huge power.
    return some (2 ^ w, s!"BitVec {w}")
  | (``Fin, #[n]) => return (← whnf n).rawNatLit?.map fun n => (n, s!"Fin {n}")
  | (``UInt8, _) => return some (2 ^ 8, "UInt8")
  | (``UInt16, _) => return some (2 ^ 16, "UInt16")
  | (``UInt32, _) => return some (2 ^ 32, "UInt32")
  | (``UInt64, _) => return some (2 ^ 64, "UInt64")
  | _ => return none

/-- A number that its type cannot hold. Lean takes the remainder without a word. -/
structure Misfit where
  decl : Name
  base : Option (SyntaxNodeKind × Nat)  -- Of a power or a shift.
  number : Nat  -- What to look for in the text. In a power, the exponent. In a shift, the distance.
  why : String
  sure : Bool  -- Refuse. Otherwise warn.

def advice (size : Nat) : String := s!"Write a number below {size} or compare x.toNat"

/-- On eight bits `-1` is as clear as 255 and `-128` as 128. Below that no reading gives the number in the text. -/
def fits (n : Int) (size : Nat) : Bool := -(size / 2 : Nat) ≤ n && n < size

def unfit (n : Int) (size : Nat) (name : String) : String :=
  s!"{n} does not fit {name}, it would mean {n % size}. " ++
    if n < 0 then s!"Write a number from -{size / 2} to {size - 1}" else advice size

/-- Also `256#8`, as an operand. -/
def literal? (e : Expr) : Option Nat :=
  number? e <|> match e.consumeMData.getAppFnArgs with
    | (``BitVec.ofNat, #[_, n]) => number? n
    | _ => none

/-- A plain number, or a power or left shift of two, that `type` cannot hold. -/
def tooLarge? (decl : Name) (type e : Expr) : MetaM (Option Misfit) := do
  if let some n := number? e then
    let some (size, name) ← size? type | return none
    if n < size then return none
    return some ⟨decl, none, n, unfit n size name, true⟩
  let (sign, kind, b, n) ← match e.consumeMData.getAppFnArgs with
    | (``HPow.hPow, #[_, _, _, _, b, n]) => pure ("^", ``«term_^_», b, n)
    | (``HShiftLeft.hShiftLeft, #[_, _, _, _, b, n]) => pure ("<<<", ``«term_<<<_», b, n)
    | _ => return none
  let (some b, some n) := (literal? b, literal? n) | return none
  let some (size, name) ← size? type | return none
  -- From log2 size + 1 on, every power of a base above one and every shift of a positive number is too large.
  let k := min n (size.log2 + 1)
  if (if sign == "^" then b ^ k else b * 2 ^ k) < size then return none
  return some ⟨decl, some (kind, b), n, s!"{b} {sign} {n} does not fit {name} and would wrap around. " ++
    s!"{advice size}. For all bits set write -1", true⟩

/-- `e` with the values of its `let` variables, if no other variable is left. -/
def ground? (e : Expr) : MetaM (Option Expr) := do
  let mut e := e
  for _ in [0:16] do
    unless e.hasFVar do break
    let lctx ← getLCtx
    e := e.replace fun
      | .fvar x => (lctx.find? x).bind (·.value?)
      | _ => none
  return if e.hasFVar || e.hasLooseBVars then none else some e

/-- Run a computation of Lean, but not for long. -/
def limited (work : MetaM (Option α)) : MetaM (Option α) :=
  withTheReader Core.Context (fun c => { c with maxHeartbeats := 20000 * 1000, maxRecDepth := 2000 }) <|
    withCurrHeartbeats <| withOptions (·.set `exponentiation.threshold (4096 : Nat)) do
      tryCatchRuntimeEx work fun _ => return none

/-- Which branch a condition without variables takes, with a proof for it. -/
def decided? (c inst : Expr) : MetaM (Option (Bool × Expr)) := do
  let (some c, some inst) := (← ground? c, ← ground? inst) | return none
  let bool := mkConst ``Bool
  limited do match ← withTransparency .all <| whnf (mkApp2 (mkConst ``Decidable.decide) c inst) with
    | .const ``Bool.true _ =>
      return some (true, mkApp3 (mkConst ``of_decide_eq_true) c inst (mkApp2 (mkConst ``Eq.refl [1]) bool (mkConst ``true)))
    | .const ``Bool.false _ =>
      return some (false, mkApp3 (mkConst ``of_decide_eq_false) c inst (mkApp2 (mkConst ``Eq.refl [1]) bool (mkConst ``false)))
    | _ => return none

/-- The value of a term on Nat or Int without variables, such as `LIMIT` or `4 * LIMIT + 1`.
Names and `let` are unfolded. `some none` if this needs more than the limits here. -/
def closed? (e : Expr) : MetaM (Option (Option Int)) := do
  let some e ← ground? e | return none
  let reduce (e : Expr) := return (← whnfD e).consumeMData
  let value : MetaM (Option Int) := do
    match ← reduce e with
    | .lit (.natVal n) => return some (n : Int)
    | .const ``Nat.zero _ => return some 0
    | .app (.const ``Int.ofNat _) n => return (← reduce n).rawNatLit?.map Int.ofNat
    | .app (.const ``Int.negSucc _) n => return (← reduce n).rawNatLit?.map Int.negSucc
    | _ => return none
  return some (← limited value)

/-- A number that is converted to `type` and does not fit, however the text spells it. -/
def valued? (decl : Name) (type e : Expr) : MetaM (Option Misfit) := do
  let some (size, name) ← size? type | return none
  let some n ← closed? e | return none
  let some n := n
    | return some ⟨decl, none, 0, s!"`{decl}` converts a number to {name}, but computing it here is too costly. " ++
        s!"Check that it is below {size}", false⟩
  if fits n size then return none
  return some ⟨decl, none, n.natAbs, s!"a number here has the value {n}. {unfit n size name}", true⟩

/-- `(256#16).setWidth 8`. The number may fit as signed, as in `(-1 : U16).setWidth 8`. -/
def narrowed? (decl : Name) (from_ to e : Expr) : MetaM (Option Misfit) := do
  let word := mkApp (mkConst ``BitVec)
  let (some (large, _), some (small, _)) := (← size? (word from_), ← size? (word to)) | return none
  if large ≤ small then return none
  if let some (some n) ← closed? (mkApp2 (mkConst ``BitVec.toInt) from_ e) then
    if fits n small then return none
  valued? decl (word to) (mkApp2 (mkConst ``BitVec.toNat) from_ e)

/-- What `200 + 56` gives without wrapping, for plain numbers joined by plus, minus and times. -/
partial def whole? (e : Expr) : Option Int := do
  if let some n := literal? e then return n
  match e.consumeMData.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) => return -(← whole? a)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← whole? a) + (← whole? b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← whole? a) - (← whole? b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← whole? a) * (← whole? b)
  | _ => none

/-- `200 + 56` or `-200` on eight bits. -/
def calculated? (decl : Name) (type e : Expr) : MetaM (Option Misfit) := do
  let some v := whole? e | return none
  let some (size, name) ← size? type | return none
  if fits v size then return none
  return some ⟨decl, none, v.natAbs, s!"this calculation gives {v}. {unfit v size name}", true⟩

/-- `BitVec.shiftLeft 1 8` or `BitVec.twoPow 8 8` on eight bits. -/
def shifted? (decl : Name) (type : Expr) (a n : Option Nat) : MetaM (Option Misfit) := do
  let (some a, some n) := (a, n) | return none
  let some (size, name) ← size? type | return none
  if a * 2 ^ min n (size.log2 + 1) < size then return none
  return some ⟨decl, none, n, s!"{a} shifted left by {n} does not fit {name} and would wrap around. {advice size}", true⟩

/-- A constant on a word type that Lean would wrap: `256`, `256#8`, `2 ^ 8` or `1 <<< 8` on eight bits,
or one of them converted from Nat or Int. Lean reads `1 <<< 8` on Nat and converts the result, unless
the text gives the type of the 1. A number converted from Nat or Int may also be named or computed. -/
def misfit? (decl : Name) (e : Expr) : MetaM (Option Misfit) := do
  let check := tooLarge? decl
  let convert (type e : Expr) (inner := e) := do
    -- A plain negative number is reported with its sign.
    if inner == e || (number? inner).isNone then if let some m ← check type inner then return some m
    valued? decl type e
  let positive (e : Expr) := match e.consumeMData.getAppFnArgs with
    | (``Neg.neg, #[_, _, e]) => e
    | _ => e
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[type, _, _]) | (``HPow.hPow, #[_, _, type, _, _, _])
  | (``HShiftLeft.hShiftLeft, #[_, _, type, _, _, _]) => check type e
  | (``Neg.neg, #[type, _, _]) | (``HAdd.hAdd, #[_, _, type, _, _, _]) | (``HSub.hSub, #[_, _, type, _, _, _])
  | (``HMul.hMul, #[_, _, type, _, _, _]) => calculated? decl type e
  | (``BitVec.shiftLeft, #[w, a, n]) => shifted? decl (mkApp (mkConst ``BitVec) w) (literal? a) (number? n)
  | (``BitVec.twoPow, #[w, n]) => shifted? decl (mkApp (mkConst ``BitVec) w) (some 1) (number? n)
  | (``BitVec.setWidth, #[w, v, x]) | (``BitVec.truncate, #[w, v, x]) | (``BitVec.zeroExtend, #[w, v, x]) =>
    narrowed? decl w v x
  | (``UInt8.ofNat, #[n]) => convert (mkConst ``UInt8) n
  | (``UInt16.ofNat, #[n]) => convert (mkConst ``UInt16) n
  | (``UInt32.ofNat, #[n]) => convert (mkConst ``UInt32) n
  | (``UInt64.ofNat, #[n]) => convert (mkConst ``UInt64) n
  | (``BitVec.ofNat, #[w, n]) => convert (mkApp (mkConst ``BitVec) w) n
  | (``BitVec.ofInt, #[w, n]) => convert (mkApp (mkConst ``BitVec) w) n (positive n)
  | (``Nat.cast, #[type, _, n]) => convert type n
  | (``Int.cast, #[type, _, n]) => convert type n (positive n)
  | _ => return none

/-- A signed comparison with a number outside the signed range. On eight bits `x.slt 128` compares with -128, and
`x.toInt < 128` always holds. The first can be meant, as in `x.slt 0x80#8`, so this is a warning. -/
def signed? (decl : Name) (e : Expr) : Option Misfit := do
  let whole (e : Expr) : Option Int := match e.consumeMData.getAppFnArgs with
    | (``Neg.neg, #[_, _, e]) => (number? e).map fun n => -(n : Int)
    | _ => (number? e).map Int.ofNat
  let bits (e : Expr) : Option Nat := match e.consumeMData.getAppFnArgs with
    | (``BitVec.toInt, #[w, _]) => number? w
    | _ => none
  match e.getAppFnArgs with
  | (``BitVec.slt, #[w, a, b]) | (``BitVec.sle, #[w, a, b]) =>
    let w ← number? w
    let n ← [a, b].findSome? fun x => (literal? x).filter fun n => 2 ^ (w - 1) ≤ n && n < 2 ^ w
    return ⟨decl, none, n, s!"{n} counts as {(n : Int) - 2 ^ w} in this signed comparison on BitVec {w}. " ++
      "Check that this is what you mean", false⟩
  | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) =>
    let (w, n) ← (do return (← bits a, ← whole b)) <|> (do return (← bits b, ← whole a))
    let top : Int := 2 ^ (w - 1)
    guard (n ≥ top || n < -top)
    return ⟨decl, none, n.natAbs, s!"toInt on BitVec {w} lies between {-top} and {top - 1}, so the comparison with " ++
      s!"{n} always gives the same answer. Check that this is what you mean", false⟩
  | _ => none

/-- What Lean kept of the patterns that one definition matches on. -/
structure Patterns where
  decl : Name
  words : Array (Nat × Nat × String) := #[]  -- Number, size and name of its type.
  numbers : Array Nat := #[]

/-- In a pattern `256` on eight bits is 0 already when the definition is made. So read the patterns
that are left. `wrapped` compares them with the text. -/
def patterns (new : Std.HashMap Name ConstantInfo) (v : DefinitionVal) : MetaM Patterns := do
  let found ← IO.mkRef { decl := v.name : Patterns }
  for m in v.value.getUsedConstants do
    let .str _ last := m | continue
    let some ci := new[m]? | continue
    unless last.startsWith "match_" do continue
    ci.type.forEach fun e => do
      if let some n := e.rawNatLit? then found.modify fun p => { p with numbers := p.numbers.push n }
      if let (``BitVec.ofNat, #[w, n]) := e.getAppFnArgs then
        unless w.hasLooseBVars do
          if let (some n, some (size, name)) := (number? n, ← size? (mkApp (mkConst ``BitVec) w)) then
            found.modify fun p => { p with words := p.words.push (n, size, name) }
  found.get

/-- Lean made this value from a match or a recursion. -/
def recursive (value : Expr) : Bool :=
  value.getUsedConstants.any fun
    | .str _ "rec" | .str _ "recOn" | .str _ "brecOn" | .str _ "fix" => true
    | _ => false

/-- Whether a call passes on a number without variables. -/
def passesNumber (args : Array Expr) : MetaM Bool := args.anyM fun a => do
  if a.isSort || (← isProof a) then return false
  let type ← whnf (← inferType a)
  unless type.isConstOf ``Nat || type.isConstOf ``Int || (← size? type).isSome do return false
  return (← ground? a).isSome

/-- Visit everything that can contribute to a value. Proofs cannot. A call of a function in `mine` with a number,
such as `toU8 256`, is also visited with the number in place. `left` bounds such calls. -/
partial def visit (mine : NameSet) (left : IO.Ref Nat) (decl : Name) (found : IO.Ref (Array Misfit))
    (e : Expr) (called := false) : MetaM Unit := do
  let visit (e : Expr) := visit mine left decl found e called
  match e with
  | .mdata _ e => visit e
  | .proj s _ b => if isClass (← getEnv) s then usual b else visit b
  | .lam n t b bi | .forallE n t b bi =>
    if ← pure bi.isInstImplicit <&&> classType t then throwError "{n} : {t} is a local instance"
    visit t
    withLocalDeclD n t fun x => visit (b.instantiate1 x)
  | .letE n t v b _ =>
    if ← classType t then throwError "{n} : {t} is a local instance"
    visit t
    visit v
    withLetDecl n t v fun x => visit (b.instantiate1 x)
  | .app .. =>
    if let some m ← misfit? decl e then found.modify (·.push m)
    let f := e.getAppFn
    if called then
      -- With the number in place, one branch may be dead.
      match e.getAppFnArgs with
      | (``ite, #[_, c, inst, a, b]) =>
        if let some (yes, _) ← decided? c inst then
          visit c
          return ← visit (if yes then a else b)
      | (``dite, #[_, c, inst, a, b]) =>
        if let some (yes, h) ← decided? c inst then
          visit c
          return ← visit ((if yes then a else b).beta #[h])
      | _ => pure ()
    if let .const g us := f then
      if mine.contains g then
        if let some (.defnInfo v) := (← getEnv).find? g then
          if !recursive v.value && (← passesNumber e.getAppArgs) then
            match ← left.get with
            | 0 => found.modify (·.push ⟨decl, none, 0, s!"`{decl}` calls too many functions with numbers to follow " ++
                "them all here. Check that these numbers fit their types", false⟩)
            | n + 1 =>
              left.set n
              Usual.visit mine left decl found
                ((v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs) true
    visit f
    let mut type ← inferType f
    for arg in e.getAppArgs do
      type ← whnf type
      let .forallE _ dom body bi := type | throwError "unexpected application {e}"
      unless ← isProof arg do
        if ← classType dom then usual arg
        else unless bi.isInstImplicit do visit arg
      type := body.instantiate1 arg
  | _ => pure ()

end Usual

/-- Constants of the author file below `root`, dependencies first. -/
partial def order (new : Std.HashMap Name ConstantInfo) (root : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  if (← get).1.contains root then return
  let some ci := new[root]? | return
  modify fun (s, a) => (s.insert root, a)
  for n in ci.getUsedConstantsAsSet do order new n
  modify fun (s, a) => (s, a.push ci)

/-- Compiled matches and recursion have names that Lean made. Their print would explain nothing. -/
def own (value : Expr) : Bool :=
  value.getUsedConstants.all fun n => !n.isInternalDetail &&
    !(n matches .str _ "rec" | .str _ "recOn" | .str _ "casesOn" | .str _ "brecOn" | .str _ "fix")

/-- Every operation in brackets, and the type of every conversion and variable. Nothing is cut except proofs. -/
def brackets (o : Options) : Options :=
  ((((o.setBool `pp.parens true).setBool `pp.deepTerms true).set `pp.maxSteps (10000000 : Nat)).setBool `pp.coercions.types true).setBool `pp.funBinderTypes true

/-- `env` holds the libraries and the generated modules with their instances. The author's
definitions join as bare constants, so nothing that the author file registers is in force.
Return the numbers below the model that do not fit their type, the patterns, and Lean's own print of each
definition whose value is still in the author's terms. -/
def usualModel (env : Environment) (new : Std.HashMap Name ConstantInfo) (model : Name) :
    IO (Array Usual.Misfit × Array Usual.Patterns × Array (Name × String)) := do
  let (_, _, mine) := (order new model).run ({}, #[])
  let work : MetaM (Array Usual.Misfit × Array Usual.Patterns × Array (Name × String)) := do
    for ci in mine do
      let decl ← match ci with
        | .defnInfo v => pure (Declaration.defnDecl v)
        | .thmInfo v => pure (Declaration.thmDecl v)
        | _ => throwError "{ci.name} is not a definition or theorem"
      let .ok env := (← getEnv).addDeclCore 0 0 decl none (doCheck := false)
        | throwError "cannot add {ci.name}"
      setEnv env
      if let .defnInfo v := ci then
        if v.hints matches .abbrev then setReducibleAttribute v.name
    let found ← IO.mkRef #[]
    let names : NameSet := mine.foldl (fun s ci => s.insert ci.name) {}
    for ci in mine do
      if let .defnInfo v := ci then
        try
          let left ← IO.mkRef 1000
          Usual.visit names left v.name found v.type
          Usual.visit names left v.name found v.value
          v.value.forEach fun e => do
            if let some m := Usual.signed? v.name e then found.modify (·.push m)
        catch e => throwError "definition {v.name} does not have its usual meaning: {e.toMessageData}"
    let kept ← mine.filterMapM fun
      | .defnInfo v => some <$> Usual.patterns new v
      | _ => pure none
    let mut printed := #[]
    for ci in mine do
      if let .defnInfo v := ci then
        if own v.value && !v.type.isSort then
          let text ← withOptions brackets (Meta.ppExpr v.value)
          printed := printed.push (v.name, text.pretty (width := 110))
    return (← found.get, kept, printed)
  Prod.fst <$> (work.run').toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }

/-- The author's declaration that `decl` comes from. Lean adds names such as `f.match_1` below `f`. -/
def Reading.source? (r : Reading) (decl : Name) : Option (Name × Syntax) := Id.run do
  let mut n := decl
  while !n.isAnonymous do
    if let some d := r.decls.find? (·.1 == n) then return some d
    n := n.getPrefix
  return none

/-- The patterns of all matches, of `if let` and of `matches`, except in proofs. -/
partial def patternsOf (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Term.byTactic then #[] else
    let args := stx.getArgs
    let here := if stx.isOfKind ``Term.matchAlt then #[stx[1]]
      else if notation? stx.getKind then
        match args.findIdx? fun a => a matches .atom _ "let" | .atom _ "matches" with
        | some i => #[stx[i+1]]
        | none => #[]
      else #[]
    here ++ args.flatMap patternsOf

/-- The numbers in a pattern. Lean unfolds `n + 256` on Nat, so that 256 is gone for a good reason. -/
partial def patternNumbers (stx : Syntax) : Array Syntax :=
  if stx.isOfKind numLitKind then #[stx]
  else if stx.isOfKind ``«term_+_» then patternNumbers stx[0]
  else stx.getArgs.flatMap patternNumbers

/-- A number written in a pattern that Lean did not keep, while it kept its remainder. -/
def wrapped (r : Reading) (kept : Array Usual.Patterns) : Option Refusal := Id.run do
  for (name, stx) in r.decls do
    let kept := kept.filter fun p => (r.source? p.decl).any (·.1 == name)
    for pattern in patternsOf stx do
      for s in patternNumbers pattern do
        let some n := s.isNatLit? | continue
        if kept.any (·.numbers.contains n) then continue
        for (m, size, name) in kept.flatMap (·.words) do
          if n ≥ size && n % size == m then
            return some ⟨s.getPos?.getD 0, Usual.unfit n size name⟩
  return none

/-- The number that an operand spells: `1`, `1#8`, `(1)` or `(1 : U8)`. -/
partial def spelled? (s : Syntax) : Option Nat :=
  if s.isOfKind ``Term.paren || s.isOfKind ``Term.typeAscription then spelled? s[1]
  else if s.isOfKind ``BitVec.«term__#__» then s[0].isNatLit?
  else s.isNatLit?

/-- Point to a misfit in the text. Elaborated terms have no position, so look for the number in the
declaration. If they stand in several lines, name them all. -/
def pointed (ctx : InputContext) (r : Reading) (m : Usual.Misfit) : Refusal × List Nat := Id.run do
  let some (_, stx) := r.source? m.decl | return (⟨0, m.why⟩, [])
  let mut spots := #[]
  for s in stx.topDown do
    let hit := match m.base with
      | none => s.isOfKind numLitKind && s.isNatLit? == some m.number
      | some (kind, b) => s.isOfKind kind && spelled? s[0] == some b && spelled? s[2] == some m.number
    if hit then
      if let some p := s.getPos? then spots := spots.push p
  let lines := (spots.toList.map fun p => (ctx.fileMap.toPosition p).line).eraseDups
  return (⟨(spots[0]? <|> stx.getPos?).getD 0, m.why⟩, lines.drop 1)

def misplaced (ctx : InputContext) (start : Nat) (r : Reading) (m : Usual.Misfit) : Refusal :=
  let (refusal, others) := pointed ctx r m
  let base := (ctx.fileMap.toPosition ⟨start⟩).line - 1
  let also := if others.isEmpty then "" else
    s!" (the number is also in line {", ".intercalate (others.map fun l => toString (l - base))})"
  { refusal with why := refusal.why ++ also }

/-- The library name that a reader would take `decl` for: `BitVec.ofNat` for `Bank.BitVec.ofNat`, or
for `U.toNat`, where `U` abbreviates a type of `BitVec`, because `x.toNat` then means that one. -/
def hidden (env : Environment) (new : Std.HashMap Name ConstantInfo) (decl : Name) : Option Name := Id.run do
  let known (n : Name) := env.contains n || !(getAliases env n (skipProtected := false)).isEmpty
  let parts := decl.components
  for i in [1:parts.length] do
    let rest := (parts.drop i).foldl (· ++ ·) .anonymous
    if known rest then return some rest
  -- Each type that the prefix abbreviates.
  let mut type := decl.getPrefix
  for _ in [0:new.size] do
    let some (.defnInfo v) := new[type]? | break
    let .const head _ := v.value.consumeMData.getAppFn | break
    type := head
    let rest := type ++ decl.replacePrefix decl.getPrefix .anonymous
    if known rest then return some rest
  return none

/-- A definition that the model uses and that hides a library name. The model itself may be called
like one, as many functions named max or min are, unless another model uses it. -/
def misleading (env : Environment) (new : Std.HashMap Name ConstantInfo) (r : Reading) (model : Name) :
    Option Refusal := Id.run do
  let (_, _, mine) := (order new model).run ({}, #[])
  for ci in mine do
    unless ci matches .defnInfo _ && ci.name != model do continue
    if let some lib := hidden env new ci.name then
      if let some (_, stx) := r.source? ci.name then
        return some ⟨stx[1][1].getPos?.getD 0, s!"{ci.name} hides {lib} of the library, and the model " ++
          "uses it. A reader would take it for the library's. Choose another name"⟩
      return some ⟨0, s!"cannot find the declaration of {ci.name}"⟩
  return none

/-- The names of theorems of the author do not say what a value is, and the message does not show them. For
`theorem t : ∃ n : U, n = 5`, the value of `t.choose` stands in the theorem only. -/
def leaning (new : Std.HashMap Name ConstantInfo) (r : Reading) (model : Name) : Option Refusal := Id.run do
  let (_, _, mine) := (order new model).run ({}, #[])
  for ci in mine do
    unless ci matches .thmInfo _ do continue
    if let some (_, stx) := r.decls.find? (·.1 == ci.name) then
      return some ⟨stx[1][1].getPos?.getD 0, s!"the model uses the theorem {ci.name}. The pass message shows only " ++
        "definitions, so a reader could not see what the model takes from it. Use definitions only"⟩
  return none

def parameters : Expr → List String
  | .lam n _ b bi => if bi.isExplicit then n.eraseMacroScopes.toString :: parameters b else parameters b
  | .mdata _ e => parameters e
  | _ => []

/-- Parameters that the value never mentions. One that it mentions without effect, as in `x * 0`, is not found. -/
def unused : Expr → List String
  | .lam n _ b bi =>
    if bi.isExplicit && !b.hasLooseBVar 0 then n.eraseMacroScopes.toString :: unused b else unused b
  | .mdata _ e => unused e
  | _ => []

def spelling (stx : Syntax) : String :=
  ((stx.getSubstring? (withLeading := false) (withTrailing := false)).map (·.toString)).getD ""

/-- Names with a letter outside ASCII. A Greek ο looks like an o. Subscripts are fine. -/
def foreign (stx : Syntax) : List String := Id.run do
  let mut out := []
  for s in stx.topDown do
    unless s.isIdent do continue
    let name := s.getId.eraseMacroScopes.toString
    for c in name.toList do
      if c.val > 127 && !(0x2080 ≤ c.val && c.val ≤ 0x209C) && !"«»✝".contains c then
        let code := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
        out := s!"`{name}` has the letter {c} (U+{"".pushn '0' (4 - code.length)}{code})" :: out
  return out.reverse.eraseDups

/-- What a reader has to check: the layout line if it declares the fields of a record, the certify line up to the
model, and every definition that the compiled
model uses, in the words and the order of the file. -/
def shown (new : Std.HashMap Name ConstantInfo) (r : Reading) (c : Declared) (printed : Array (Name × String)) :
    Json := Id.run do
  let (_, _, mine) := (order new c.model).run ({}, #[])
  let used : NameSet := mine.foldl (init := {}) fun s ci => match ci with
    | .defnInfo _ => ((r.source? ci.name).map fun d => s.insert d.1).getD s
    | _ => s
  let texts : Array Json := (r.decls.filter fun d => used.contains d.1).map fun (n, stx) =>
    -- A type has no print, because its text says it all.
    let type := (new[n]?.map (·.type.getForallBody.isSort)).getD false
    json% { name: $(n.toString), written: $(stx[1][1][0].getId.toString), text: $(spelling stx),
            printed: $((printed.find? (·.1 == n)).map (·.2)), type: $type }
  let line? := (r.stxs.find? fun s => s[0] matches .atom _ "certify" && s[1].getId == c.symbol).bind fun s => do
    let i ← s.getArgs.findIdx? (fun a => a matches .atom _ "models")
    return mkNullNode (s.getArgs.extract 0 (i+2))
  let line := line?.map spelling
  let letters := ((line?.map foreign).getD [] ++
    ((r.decls.filter fun d => used.contains d.1).toList.flatMap fun d => foreign d.2)).eraseDups
  let layout := (r.stxs.find? fun s => s[0] matches .atom _ "layout" && (leaves s).contains "record").map spelling
  return json% { layout: $(layout.getD ""), certify: $(line.getD ""), definitions: $texts, letters: $letters,
                 unused: $(((new[c.model]?.bind (·.value?)).map unused).getD []) }

/-- Inspect every model. `consts` are the constants of the compiled author file. -/
def inspect (ctx : InputContext) (start : Nat) (env : Environment) (r : Reading)
    (consts : Array (Name × ConstantInfo)) : IO Json := do
  let new := .ofList consts.toList
  let mut unsure := #[]
  let mut parts := #[]
  for c in r.certs do
    let (misfits, kept, printed) ← usualModel env new c.model
    let first := (ctx.fileMap.toPosition ⟨start⟩).line
    unsure := unsure ++ (misfits.filter (!·.sure)).map fun m =>
      let (at_, others) := pointed ctx r m
      let lines := ((ctx.fileMap.toPosition at_.pos).line :: others).map fun l => toString (l + 1 - first)
      s!"line {" or ".intercalate lines}: {m.why}"
    if let some bad := (misfits.find? (·.sure)).map (misplaced ctx start r) <|> wrapped r kept then
      return located ctx start bad
    if let some bad := misleading env new r c.model <|> leaning new r c.model then return located ctx start bad
    parts := parts.push (shown new r c printed)
  let names := r.certs.map fun c => ((new[c.model]?.bind (·.value?)).map parameters).getD []
  return (((text r).setObjVal! "shown" (toJson parts)).setObjVal! "parameters" (toJson names)).setObjVal! "unsure" (toJson unsure.toList.eraseDups)

/-- The interface that the runner read in the certify line, as constructors of `Certify`. -/
partial def shapeTerm (j : Json) : Except String Expr := do
  let list (type : Expr) (items : List Expr) : Expr :=
    items.foldr (mkApp3 (mkConst ``List.cons [0]) type) (mkApp (mkConst ``List.nil [0]) type)
  match j with
  | .bool b => return mkConst (if b then ``true else ``false)
  | .str s => return mkStrLit s
  | .num _ => return mkRawNatLit (← j.getNat?)
  | .arr items =>
    let head :: args := items.toList | throw "empty shape"
    match ← head.getStr?, args with
    | "none", [] => return mkApp (mkConst ``Option.none [0]) (mkConst ``Nat)
    | "some", [x] => return mkApp2 (mkConst ``Option.some [0]) (mkConst ``Nat) (← shapeTerm x)
    | "list", type :: xs =>
      let type ← type.getStr?
      list (mkConst (if type == "Nat" then ``Nat else certifyKinds ++ type.toName)) <$> xs.mapM shapeTerm
    | name, xs => return mkAppN (mkConst (certifyKinds ++ name.toName)) (← xs.mapM shapeTerm).toArray
  | _ => throw "unexpected shape"

def fail (why : String) : IO α := throw <| .userError why

/-- Independently reconstruct both sets of projections in header order. Names and
widths alone would miss a transposition between fields of the same type. -/
def checkProjections (env : Kernel.Environment) (fn : Name) (shape : Json) : IO Unit := do
  let args ← IO.ofExcept shape.getArr?
  unless args[0]? == some (.str "RecordShape.mk") do return
  let [_, _, _, _, _, _, _, .str row, .arr fields] := args.toList
    | fail "invalid record shape"
  let mut parts := #[]
  for f in fields.extract 2 fields.size do
    let .arr field := f | fail "invalid record field"
    let [_, .str label, .str kind, offset] := field.toList | fail "invalid field declaration"
    let some bits := (kind.drop 1).toString.toNat? | fail "invalid field width"
    let off ← IO.ofExcept offset.getNat?
    parts := parts.push (label.toName, Name.mkSimple s!"f{off}", mkApp (mkConst ``BitVec) (mkRawNatLit bits))
  let some (_, _, last) := parts.back? | fail "empty record"
  let dom := parts.pop.foldr (fun (_, _, ty) rest => mkApp2 (mkConst ``Prod [0,0]) ty rest) last
  let mut rest := mkBVar 0
  for (label, offset, ty) in parts, i in [:parts.size] do
    let val := if i + 1 == parts.size then rest else Expr.proj ``Prod 0 rest
    let expected := mkLambda `r .default dom val
    let arrow := mkForall `r .default dom ty
    for proj in [row.toName ++ label, fn ++ `Record ++ offset] do
      let type := mkApp3 (mkConst ``Eq [1]) arrow (mkConst proj) expected
      let value := mkApp2 (mkConst ``Eq.refl [1]) arrow expected
      let name := `PageOneProjection ++ proj
      match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none with
      | .ok _ => pure ()
      | .error _ => fail s!"{proj} is not projection {i} of the declared record"
    rest := Expr.proj ``Prod 1 rest

def interruption : Name := `CertiFFI.Card.Entry.Interrupted

/-- State the interrupted result from `spec`, the body of the function's `Spec` for this image,
interface and model. Its own premises stay, with the plan of this run in place of any plan. After
them come exactly three: the declared memory holds the code and every recorded access, and
`Interrupted.Entry`. The end is `Interrupted.Outcome` with the result of `Spec`. The generated
`InterruptedSpec` is not read here. The kernel compares the finished theorem with this. -/
def interruptedResult (lib : Environment) (spec plan : Expr) : Except String Expr := do
  let some known := lib.find? (interruption ++ `Outcome) | throw "the library states no interrupted result"
  let .forallE _ launchTy (.forallE _ declaredTy (.forallE _ kernelTy _ _) _) _ := known.type
    | throw "the library states no interrupted result"
  let var (n : Name) : Expr := mkFVar ⟨`PageOneInterrupted ++ n⟩
  let (launch, declared, kernel, E, s, count) := (var `launch, var `declared, var `kernel, var `E, var `s, var `count)
  -- Every program that an author file can declare has an interface.
  let (``And, #[fit, rest]) := spec.getAppFnArgs | throw "no interface"
  let .forallE _ _ (.forallE _ envTy (.forallE _ stateTy rest _) _) _ := rest | throw "unexpected binders"
  if [launchTy, declaredTy, kernelTy, envTy, stateTy].any (·.hasLooseBVars) then
    throw "the type of a binder depends on another binder"
  let close (x type e : Expr) (n : Name) := mkForall n .default type (e.abstract #[x])
  -- The run, below the inputs and premises.
  let finish (e : Expr) : Except String Expr := do
    let e := match e.getAppFnArgs with
      | (``Exists, #[.const ``Nat _, .lam _ _ b _]) => b.instantiate1 count
      | _ => e
    let (``Exists, #[_, .lam n ty run bi]) := e.getAppFnArgs | throw "no final state"
    let (``And, #[_, rest]) := run.getAppFnArgs | throw "no run"
    let (``And, #[log, rest]) := rest.getAppFnArgs | throw "no record"
    let (``And, #[_, done]) := rest.getAppFnArgs | throw "no return"
    let (`CertiFFI.Card.Entry.Recorded, #[_, _, scope, _, _, _]) := log.getAppFnArgs | throw "no record"
    if done.hasAnyFVar (· == count.fvarId!) then throw "the result depends on the step count"
    if scope.hasAnyFVar (· == count.fvarId!) then throw "the accesses depend on the step count"
    if scope.hasLooseBVars then throw "the accesses depend on the final state"
    let outcome := mkAppN (mkConst (interruption ++ `Outcome)) #[launch, declared, kernel, E, s, .lam n ty done bi]
    let entry := mkApp3 (mkConst (interruption ++ `Entry)) declared kernel s
    let code := mkApp2 (mkConst (interruption ++ `CodeIn)) E declared
    -- Without data accesses there is nothing to say about them.
    let data := match scope with
      | .lam _ _ (.const ``False _) _ => []
      | _ => [mkApp2 (mkConst (interruption ++ `DataIn)) scope declared]
    return ([code] ++ data ++ [entry]).foldr (mkForall `h .default) outcome
  let rec below (depth : Nat) : Expr → Except String Expr
    | .forallE n ty b bi => return .forallE n ty (← below (depth + 1) b) bi
    | e => do
      -- Name the inputs around the run while it is taken apart.
      let xs := (Array.range depth).map fun i => mkFVar ⟨.num `PageOneInterrupted i⟩
      return (← finish (e.instantiateRev xs)).abstract xs
  let rest ← below 0 (rest.instantiateRev #[plan, E, s])
  let all := close launch launchTy (close declared declaredTy (close kernel kernelTy
    (close E envTy (close s stateTy rest `s) `E) `kernel) `declared) `launch
  return mkApp2 (mkConst ``And) fit all

/-- What the runner asks for one certify line. -/
structure Request where
  symbol : Name
  model : Name
  interface : Json
  shape : Expr
  cases : List Name
  /-- The runner announced a result for interrupted executions, so it must be there. -/
  interrupted : Bool
  /-- Address and instruction words from the second ELF reader. `none` only if the request says "not compared". -/
  code : Option (Nat × List Nat)
  /-- For a scalar function: bits of the arguments, bits of the result, functions that it reaches. -/
  scalar : Option (List Nat × Nat × List Name)

def requests (text : String) : Except String (List Request) := do
  let items ← (← Json.parse text).getArr?
  let out ← items.toList.mapM fun j => do
    let interface ← j.getObjVal? "shape"
    let cases ← (← j.getObjVal? "cases").getArr?
    let code ← match j.getObjVal? "code" with
      | .error _ => throw "the request does not say which code the program file holds"
      | .ok (.str "not compared") => pure none
      | .ok c => do
        let [address, words] := (← c.getArr?).toList | throw "invalid code entry"
        pure (some (← address.getNat?, (← (← words.getArr?).mapM (·.getNat?)).toList))
    let scalar ← match j.getObjVal? "scalar" with
      | .error _ => pure none
      | .ok c => do
        let numbers ← (← (← c.getObjVal? "bits").getArr?).mapM (·.getNat?)
        let reaches ← (← (← c.getObjVal? "reaches").getArr?).mapM (·.getStr?)
        pure (some (numbers.toList, ← c.getObjValAs? Nat "result", reaches.toList.map String.toName))
    return { symbol := (← j.getObjValAs? String "symbol").toName
             model := (← j.getObjValAs? String "model").toName
             interface, shape := ← shapeTerm interface
             cases := (← cases.toList.mapM (·.getStr?)).map String.toName, code, scalar
             interrupted := ← j.getObjValAs? Bool "interrupted" }
  if out.isEmpty then throw "no certificate requested"
  unless (out.map (·.symbol)).eraseDups.length == out.length do throw "a symbol is requested twice"
  return out

/-- The address and the instructions of one function in the generated image, against those that the
second ELF reader found. The statements are written here, from the request, and the kernel computes both
sides. No generated theorem is used: a false axiom could stand behind it. This says which bytes `image` and `listing` hold. It does not say that `Spec` uses them. -/
def sameCode (env : Kernel.Environment) (ns fn symbol : Name) (address : Nat) (words : List Nat) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let listing := mkConst (fn ++ `listing)
  let text (field : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ field)) listing
  -- The claim enters at the image's address plus the entry of the listing, so compare the sum.
  let pc := mkApp3 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.pc)
    (mkApp (mkConst (ns ++ `Image ++ Name.mkSimple s!"{symbol}PC")) (mkConst (ns ++ `image))) listing (mkRawNatLit 0)
  let list := words.foldr (fun w l => mkApp3 (mkConst ``List.cons [0]) word (bits 32 w) l)
    (mkApp (mkConst ``List.nil [0]) word)
  let all := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Nat) word (text `words)
    (mkApp (mkConst ``List.range) (text `count))
  let differ (what : String) := s!"the {what} of {symbol} in the generated image and in the program file differ"
  let address := (differ "address", mkApp (mkConst ``BitVec) (mkRawNatLit 64), pc, bits 64 address,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``BitVec) (mkRawNatLit 64)) pc)
  let lists := mkApp (mkConst ``List [0]) word
  let same := mkApp3 (mkConst ``Eq [1]) lists all list
  let test := mkApp4 (mkConst ``instDecidableEqList [0]) word
    (mkApp (mkConst ``instDecidableEqBitVec) (mkRawNatLit 32)) all list
  let words := (differ "instructions", lists, all, list, mkApp3 (mkConst ``of_decide_eq_true) same test
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
  -- The caller must supply that every row fits its word. If one does not, the claim says nothing.
  let yes := mkConst ``true
  let rows := (s!"a decoded row of {symbol} in the generated image does not fit its word", mkConst ``Bool,
    mkApp2 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.rowsOK) listing (mkConst (fn ++ `width)), yes,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) yes)
  for (what, type, left, right, value) in [address, words, rows] do
    let type := mkApp3 (mkConst ``Eq [1]) type left right
    match env.addDeclCore 0 0 (.thmDecl { name := `PageOneCode, levelParams := [], type, value }) none with
    | .ok _ => pure ()
    | .error _ => fail (s!"{what}. Report this to the tool owner")

/-- Input registers, result register, frame and type of a declared scalar shape. -/
def scalarShape (interface : Json) : Except String (List Nat × Nat × Nat × Expr) := do
  match (← interface.getArr?).toList with
  | [.str "BoundShape.mk", .bool false, input, _, result, frame] =>
    return ([← input.getNat?], ← result.getNat?, ← frame.getNat?,
      mkApp (mkConst (certifyKinds ++ `BoundShape)) (mkConst ``false))
  | [.str "MultiShape.mk", inputs, result, frame] =>
    let inputs ← ((← inputs.getArr?).extract 2 (← inputs.getArr?).size).mapM (·.getNat?)
    return (inputs.toList, ← result.getNat?, ← frame.getNat?, mkConst (certifyKinds ++ `MultiShape))
  | _ => throw "not a scalar shape"

/-- `Spec` of a scalar function is a definition of `Claim.lean`, filled in here. The kernel compares. The
answer names the definition and the first register that is kept. No constant of the author's file occurs. -/
def scalarClaim (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (r : Request)
    (bits : List Nat) (resultBits : Nat) (reaches : List Name) : IO String := do
  let claim : Name := `CertiFFI.Card.Entry.CallSafety.Claim
  let (inputs, result, frame, shapeType) ← IO.ofExcept (scalarShape r.interface)
  unless inputs.length == bits.length do fail s!"{r.symbol}: a width for every argument is needed"
  let word (n : Nat) := mkApp (mkConst ``BitVec) (mkRawNatLit n)
  let holds (e : Expr) (type left right : Expr) : Bool :=
    let type := mkApp3 (mkConst ``Eq [1]) type left right
    (env.addDeclCore 0 0 (.thmDecl { name := `PageOneClaim, levelParams := [], type, value := e }) none).toBool
  let refl (type e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type e
  let code (symbol : Name) : IO Expr := do
    let some (address, _) := (asked.find? (·.symbol == symbol)).bind (·.code)
      | fail s!"the code of {symbol} was not compared with the program file"
    let fn := ns ++ layout ++ symbol
    return mkApp3 (mkConst (claim ++ `Code.mk)) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit address))
      (mkConst (fn ++ `listing)) (mkConst (fn ++ `width))
  let own ← code r.symbol
  let bool := mkConst ``Bool
  let yes := mkConst ``true
  unless holds (refl bool yes) bool (mkApp (mkConst (claim ++ `Code.aligned)) own) yes do
    fail s!"{r.symbol}: the generated code states another alignment than its instructions need"
  let codeType := mkConst (claim ++ `Code)
  let others ← reaches.mapM code
  let others := others.foldr (mkApp3 (mkConst ``List.cons [0]) codeType) (mkApp (mkConst ``List.nil [0]) codeType)
  -- The type of machine states, as `Claim.arg` has it.
  let some (.defnInfo arg) := env.find? (claim ++ `arg) | fail "the library has no Claim.arg"
  let .forallE _ _ (.forallE _ state _ _) _ := arg.type | fail "unexpected type of Claim.arg"
  let steps := mkConst (ns ++ layout ++ r.symbol ++ `steps)
  let some stepsInfo := env.find? (ns ++ layout ++ r.symbol ++ `steps) | fail s!"{r.symbol} has no step count"
  let steps := if stepsInfo.type.isConstOf ``Nat then mkLambda `s .default state steps else steps
  let domain := bits.foldr (fun w rest => mkForall `x .default (word w) rest) (word resultBits)
  -- Below, variable 0 is the state, 1 the model and 2 the shape.
  let value := mkLambda `s .default state <| mkAppN (mkBVar 1) <| (inputs.zip bits).toArray.map fun (reg, w) =>
    mkApp3 (mkConst (claim ++ `arg)) (mkRawNatLit w) (mkBVar 0) (mkRawNatLit reg)
  let declared (body : Expr) := mkLambda `shape .default shapeType <| mkLambda `f .default domain <|
    mkApp2 (mkConst ``And) (mkApp3 (mkConst ``Eq [1]) shapeType (mkBVar 1) r.shape) body
  let type := mkForall `shape .default shapeType <| mkForall `f .default domain (mkSort 0)
  let spec := mkApp (mkConst (ns ++ layout ++ r.symbol ++ `Spec)) (mkConst (ns ++ `image))
  let num := mkRawNatLit
  if frame == 0 && resultBits == 64 && reaches.isEmpty then
    let exact := declared <| mkAppN (mkConst (claim ++ `Exact)) #[own, num result, steps, value]
    if holds (refl type spec) type spec exact then return "Exact"
  for kept in [:19] do  -- x18 to x30 belong to the caller or the platform, so 18 is the largest.
    let body := if frame == 0 then
        mkAppN (mkConst (claim ++ `Scalar)) #[num resultBits, own, others, num kept, num result, steps, value]
      else mkAppN (mkConst (claim ++ `Frame)) #[num resultBits, own, num kept, num result, num frame, steps, value]
    if holds (refl type spec) type spec (declared body) then
      return s!"{if frame == 0 then "Scalar" else "Frame"}, keeps x{kept} to x30"
  fail (s!"the generated claim of {r.symbol} is not the scalar claim of the library. " ++
    "Report this to the tool owner")

/-- The functions of the generated image, by the fields of its structure. -/
def imageFields (new : Std.HashMap Name ConstantInfo) (ns : Name) : List Name :=
  match new[ns ++ `Image ++ `mk]? with
  | some (.ctorInfo c) => go c.type
  | _ => []
where go : Expr → List Name
  | .forallE n _ b _ => n :: go b
  | _ => []

/-- The generated modules after the author's file, each with the constants of that file that a
declaration there may use. Only the last theorem of a case speaks of the author's file: it applies
the general result to the model and the certificate of its own function. -/
def later (ns layout : Name) (asked : List Request) : List (Name × (Name → List Name)) :=
  [(ns ++ `Gen.Cases, fun _ => [])] ++
  [(ns ++ `Gen.Witnesses, fun n =>
    (asked.find? fun r => r.cases.any fun c => ns ++ `Concrete ++ r.symbol ++ c ++ `witnessed == n).elim []
      fun r => [r.model, layout ++ r.symbol ++ `certified])] ++
  if !asked.any (·.interrupted) then [] else
    [(ns ++ `Gen.Retry, fun _ => []), (ns ++ `Gen.Interrupted, fun n =>
      (asked.find? fun r => r.interrupted && layout ++ r.symbol ++ `interrupted == n).elim []
        fun r => [r.model, layout ++ r.symbol ++ `certified])]

/-- Lean looks a dotted name up at the root before it looks in the opened namespaces, so an author's
`machine.ret` would replace the library's in a later module. Read the type and the value of every
constant there, helpers included. A constant belongs to the author's file if its module declares it,
whatever its name. Lean may store a helper lemma of a generated definition there as well. No later
module is known to use one. If one does, the run is refused and the message names both. -/
def untouched (author : NameSet) (allowed : Name → List Name)
    (consts : Array (Name × ConstantInfo)) : IO Unit := do
  for (n, ci) in consts do
    for c in ci.getUsedConstantsAsSet.toList do
      if author.contains c && !(allowed n).contains c then
        fail (s!"the generated {n} uses {c} from the author file. If you declared {c}, rename it: it hides " ++
          "a library name. Otherwise report this to the tool owner")

unsafe def accept (ns layout : Name) (request : String) : IO Json := do
  let asked ← IO.ofExcept (requests request)
  -- Replay. Only modules outside this run are imported.
  let mods := [ns ++ `Gen.Paths, ns ++ `Gen.Image, ns ++ `Author, ns ++ `Gen.Cases, ns ++ `Gen.Witnesses] ++
    if asked.any (·.interrupted) then [ns ++ `Gen.Retry, ns ++ `Gen.Interrupted] else []
  let mut imports : Array Import := #[]
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut machine : NameSet := {}
  let mut written : NameSet := {}
  let mut parts : List (Name × Array (Name × ConstantInfo)) := []
  for m in mods do
    let (imps, consts) ← constants m
    parts := (m, consts) :: parts
    if m == ns ++ `Author then
      unless imps.all fun i => i.module == `Init || i.module == ns ++ `Gen.Image do
        fail "unexpected imports in the author module"
    -- No name of the author may stand where the examples and interrupted statements are written.
    if [ns ++ `Gen.Cases, ns ++ `Gen.Retry].contains m &&
        imps.any fun i => ns.isPrefixOf i.module && i.module != ns ++ `Gen.Image then
      fail s!"{m} is not separate from the author module"
    for i in imps do
      if mods.contains i.module then continue
      if ns.isPrefixOf i.module then fail s!"unexpected module {i.module}"
      unless imports.any (·.module == i.module) do imports := imports.push { module := i.module }
    for (n, ci) in consts do
      if new.contains n then fail s!"{n} is declared twice"
      new := new.insert n ci
      if m == ns ++ `Author then written := written.insert n else machine := machine.insert n
  -- Every module after the author's file needs a rule. The same constants are replayed below.
  for m in (mods.dropWhile (· != ns ++ `Author)).drop 1 do
    let some allowed := (later ns layout asked).lookup m
      | fail s!"no rule says which names of the author file {m} may use"
    let some consts := parts.lookup m | fail s!"missing module {m}"
    untouched written allowed consts
  if asked.any (·.scalar.isSome) then
    imports := imports.push { module := `CertiFFI.Card.Entry.CallSafety.Claim }
  let library ← importModules imports {}
  let mut env ← library.toKernelEnv.replay new
  -- The model may not be defined through the program it describes.
  for r in asked do
    let author := r.model
    let some (.defnInfo _) := new[author]? | fail s!"{author} is not a definition of this run"
    let mut todo := [author]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail
      if seen.contains n then continue
      seen := seen.insert n
      if machine.contains n then
        fail s!"model {author} depends on {n}, which was generated from the program"
      if let some ci := new[n]? then todo := ci.getUsedConstantsAsSet.toList ++ todo
  -- Every certificate of the author file is listed in the result, or the run fails.
  for (n, _) in new do
    if (n matches .str _ "certified") && !machine.contains n then
      unless asked.any (fun r => layout ++ r.symbol ++ `certified == n) do
        fail s!"{n} was not requested"
    if (n matches .str _ "interrupted") && !machine.contains n then
      fail s!"{n} is declared by the author"
  -- State the results here, and let the new kernel compare them with the finished proofs.
  if asked.any (·.code.isSome) then
    unless imageFields new ns == asked.map (fun r => Name.mkSimple s!"{r.symbol}PC") do
      fail "the generated image holds other functions than the request. Report this to the tool owner"
  let mut proofs := []
  let mut certificates := #[]
  let mut claims := #[]
  for r in asked do
    let fn := ns ++ layout ++ r.symbol
    checkProjections env fn r.interface
    if let some (address, words) := r.code then sameCode env ns fn r.symbol address words
    if let some (bits, result, reaches) := r.scalar then
      claims := claims.push s!"{r.symbol}: {← scalarClaim env ns layout asked r bits result reaches}"
    let cert := layout ++ r.symbol ++ `certified
    let model := mkConst r.model
    let spec := mkApp3 (mkConst (fn ++ `Spec)) (mkConst (ns ++ `image)) r.shape model
    let concrete := r.cases.map fun c =>
      let k := ns ++ `Concrete ++ r.symbol ++ c
      (k ++ `witnessed, mkApp2 (mkConst (k ++ `Result)) model (mkConst cert))
    -- The same model and the same interface as in the certificate.
    let mut lifted := []
    if r.interrupted then
      let some body := new[fn ++ `Spec]?.bind (·.value?) | fail s!"{fn}.Spec is not a definition"
      let args := #[mkConst (ns ++ `image), r.shape, model]
      let plan := if machine.contains (fn ++ `jointPlan) then fn ++ `jointPlan else fn ++ `accessPlan
      match interruptedResult library (body.beta args) (mkConst plan) with
      | .ok type => lifted := [(layout ++ r.symbol ++ `interrupted, type)]
      | .error e => fail s!"cannot state the interrupted result from {fn}.Spec: {e}"
    for (proof, type) in (cert, spec) :: concrete ++ lifted do
      let name := `PageOneAccepted ++ proof
      match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := mkConst proof }) none with
      | .ok e => env := e
      | .error _ => fail s!"{proof} does not state the result for {r.model}"
    proofs := proofs ++ cert :: (concrete ++ lifted).map (·.1)
    certificates := certificates.push (json% { "theorem": $(cert.toString), "model": $(r.model.toString) })
  -- One walk covers all of them. Every axiom in the union must be allowed.
  -- The author's unused lemmas are included, so no `sorry` can sit beside a pass.
  let mine := new.fold (init := []) fun l n ci =>
    if machine.contains n || ci.isUnsafe || ci.isPartial then l else n :: l
  let (axioms, below) ← match axiomsBelow env (proofs.map (`PageOneAccepted ++ ·) ++ mine) with
    | .ok r => pure r
    | .error e => fail e
  for x in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains x do
      fail s!"the certificate, its witnesses or the author file depend on axiom {x}"
  return .mkObj [("certificates", toJson certificates), ("replayed", new.size),
    ("theorems", toJson (proofs.map (·.toString))), ("constants", below),
    ("axioms", toJson (axioms.map (·.toString))),
    ("claims", toJson claims),
    ("code", toJson ((asked.filter (·.code.isSome)).map (·.symbol.toString)))]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let out ← try
    match args with
    | ["syntax", file, start, mod] =>
      let ctx ← load file
      match ← read (← pristine mod.toName) ctx start.toNat! with
      | .ok r => pure (text r)
      | .error r => pure (located ctx start.toNat! r)
    | ["model", file, start, ns] =>
      let ctx ← load file
      let env ← pristine (ns.toName ++ `Gen.Image)
      match ← read env ctx start.toNat! with
      | .error r => pure (located ctx start.toNat! r)
      | .ok r =>
        let (_, consts) ← constants (ns.toName ++ `Author)
        inspect ctx start.toNat! env r consts
    | ["numbers", file, start, ns, olean] =>
      -- The author's proof failed. `olean` holds the definitions without the certify lines.
      let ctx ← load file
      let env ← pristine (ns.toName ++ `Gen.Image)
      match ← read env ctx start.toNat! with
      | .error r => pure (located ctx start.toNat! r)
      | .ok r =>
        inspect ctx start.toNat! env r (← constantsIn olean).2
    | ["accept", ns, layout, request] => accept ns.toName layout.toName request
    | _ => fail "usage: syntax FILE START MODULE | model FILE START NAMESPACE | numbers FILE START NAMESPACE OLEAN | accept NAMESPACE LAYOUT REQUEST"
  catch e => pure (json% { failed: $(e.toString) })
  IO.println out.compress
  return if (out.getObjVal? "failed").isOk || (out.getObjVal? "refused").isOk then 1 else 0

end PageOne

unsafe def main := PageOne.main
