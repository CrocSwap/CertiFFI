/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! Decide what an author file may say, and whether its finished certificate counts.

This file is run as a program (`lean --run`). It elaborates the author's text only to explain a doubtful number in a
pattern (`typed`), after it has read the whole file, and only to refuse it.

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
  object per certify line, `{symbol, model, shape, cases}`. Either all of them hold or none counts. The theorem
  about interrupted calls is made here from the claim of the library. If there is none, the answer says why.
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
  /-- Byte positions of the first and last letter of its `by` block. -/
  proof : Nat × Nat

structure Reading where
  layout : String := ""
  /-- The certify lines in file order. -/
  certs : Array Declared := #[]
  stxs : Array Syntax := #[]
  /-- Definitions and theorems with their full names. -/
  decls : Array (Name × Syntax) := #[]
  /-- Every namespace that the author opens somewhere. -/
  opens : List Name := []
  /-- The namespaces that are open at each declaration, and at each certify line under the name of its function. -/
  opened : List (Name × List Name) := []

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
      let word := (arg.getHead?.map (·.getAtomVal)).getD ""
      refuse arg <| s!"modifier '{word}' is not allowed" ++ if word != "noncomputable" then "" else
        ". With this word a value could be chosen from a proof, and the pass message " ++
        "would not show it. Write the value itself."

def leaves (stx : Syntax) : Array String := Id.run do
  let mut out := #[]
  for s in stx.topDown do
    match s with
    | .atom _ v => out := out.push v
    -- An opening bracket can hold a name without letters, for hygiene.
    | .ident _ _ v _ => unless v.isAnonymous do out := out.push v.toString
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
    let some first := stx[i+2].getPos? | refuse stx "missing by"
    let some last := stx.getTailPos? | refuse stx "missing proof"
    modify fun s => { s with reading := { s.reading with
      certs := s.reading.certs.push { symbol, certify, model, proof := (first.byteIdx, last.byteIdx) }
      opened := (symbol, s.scopes.flatMap (·.opens)) :: s.reading.opened } }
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
    modify fun s => { s with reading := { s.reading with
      decls := s.reading.decls.push (name, stx), opened := (name, s.scopes.flatMap (·.opens)) :: s.reading.opened } }
  else if kind == ``Command.namespace then
    let id := stx[1].getId
    let here ← current
    let ns := here.ns ++ id
    enter stx[1] ns
    modify fun s => { s with
      spaces := spaces s.spaces ns, scopes := { ns, label := id } :: s.scopes }
  else if kind == ``Command.section then
    unless stx[0].getArgs.all (·.isNone) do refuse stx[0] "section modifiers are not allowed"
    let label := if stx[2].isNone then none else some stx[2][0].getId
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
        | top :: rest => { s with scopes := { top with opens := found ++ top.opens } :: rest,
                                  reading.opens := found ++ s.reading.opens }
        | [] => s
  else if kind == ``Command.in then
    refuse stx "'... in' before a command is not allowed"
  else
    refuse stx s!"'{(stx.getHead?.map (·.getAtomVal)).getD kind.toString}' is not allowed"

/-- The generated claim, code and theorems of a function are below its name. The author may add nothing there, nor below
the same name in another namespace: after `open Other`, Lean would also find `Other.Demo.f.prove` for `Demo.f.prove`. -/
def reserved (r : Reading) (name : Name) : Option String :=
  let parts := name.components
  (r.certs.find? fun c => (List.range parts.length).any fun i =>
      c.symbol.components.isPrefixOf (parts.drop i)).map fun c =>
    if c.symbol == name then
      s!"{name} is the name of the certified function, and the tool uses it itself. Choose another name"
    else s!"the name {name} contains the name of the certified function {c.symbol}. " ++
      "The tool puts its own names there. Choose another name"

/-- Use the parser state in force at each command, including what `open` and `namespace` add. -/
def read (env : Environment) (ctx : InputContext) (start : Nat) (write : Option (String × Declared) := none) :
    IO (Except Refusal Reading) := do
  let (_, mps, log) ← parseHeader ctx
  if log.hasErrors then return .error ⟨mps.pos, "invalid generated header"⟩
  let mut pos := mps
  let exts ← scopedEnvExtensionsRef.get
  let mut st : State := { env, scopes := [{}], switches := scopedEntries exts env }
  if let some (layout, c) := write then st := { st with reading := { st.reading with layout, certs := #[c] } }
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
  unless count == 2 || count == 3 || write.isSome && count == 0 do return .error ⟨⟨start⟩, "invalid generated header"⟩
  if st.reading.layout.isEmpty || st.reading.certs.isEmpty then
    return .error ⟨⟨start⟩, "expected one layout line and at least one certify line"⟩
  for (name, stx) in st.reading.decls do
    if let some why := reserved st.reading name then return .error ⟨stx[1][1].getPos?.getD ⟨start⟩, why⟩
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

def isTheorem (stx : Syntax) : Bool := stx[1].isOfKind ``Command.theorem

def text (r : Reading) : Json :=
  json% { layout: $(r.layout), certify: $(r.certs.map (·.certify)),
          models: $(r.certs.map (·.model.toString)),
          proofs: $(r.certs.map fun c => [c.proof.1, c.proof.2]),
          theorems: $((r.stxs.filter fun s => isTheorem s || s[0] matches .atom _ "certify").filterMap fun s =>
            s.getRange?.map fun a => [a.start.byteIdx, a.stop.byteIdx]),
          tree: $(String.join (r.stxs.toList.map outline)) }

def load (file : System.FilePath) : IO InputContext := do
  return mkInputContext (← IO.FS.readFile file) file.toString

/-! ## A new kernel -/

/-- The files of a compiled module, from the public to the most private one. -/
def layers (file : System.FilePath) : IO (Array System.FilePath) := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  return files

/-- The most private part of a module contains all its constants, with proofs. -/
unsafe def constantsIn (file : System.FilePath) : IO (Array Import × Array (Name × ConstantInfo)) := do
  let parts ← readModuleDataParts (← layers file)
  let some (first, _) := parts[0]? | throw <| .userError s!"no data in {file}"
  let some (last, _) := parts.back? | throw <| .userError s!"no data in {file}"
  return (first.imports, last.constNames.zip last.constants)

unsafe def constants (mod : Name) : IO (Array Import × Array (Name × ConstantInfo)) := do
  constantsIn (← findOLean mod)

/-! ## What the generated modules may add to Lean -/

/-- The author's file imports generated modules. A notation, a macro or an instance there could change what the
author's text means. So a generated module may only add to these extensions of Lean, and any other one refuses the
run. `sizeOfOnly` treats instances. -/
def harmless : List String := [
  -- Compiled code, and what the compiler notes about it. A model is compared in the kernel, not run.
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt", "Lean.Compiler.LCNF.baseExt",
  "Lean.Compiler.LCNF.impureSigExt", "Lean.Compiler.LCNF.monoExt", "Lean.Compiler.LCNF.monoTypeExt",
  "Lean.Compiler.inlineAttrs", "Lean.IR.declMapExt", "Lean.noncomputableExt",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  -- Which definitions may run while Lean reads a file. Without an entry for a macro or an elaborator none does.
  "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt", "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
  -- Help for proofs. It can make a proof fail or succeed, and the kernel checks every proof.
  "Lean.Meta.Grind.grindExt", "Lean.Meta.simpExtension", "Lean.Meta.congrKindsExt", "Lean.backwardDefeqAttr",
  -- `reducibilityCore` has only definitions of the module itself. Lean keeps others in `reducibilityExtra`.
  "Lean.defeqAttr", "reducibilityCore",
  -- Facts about structures and matches of the module itself.
  "Lean.Meta.Match.Extension.extension", "Lean.auxRecExt", "Lean.noConfusionExt", "Lean.projectionFnInfoExt",
  "_private.Lean.Structure.0.Lean.structureExt",
  -- Names. They can lead the author's text only to a constant of the generated module itself. `accept` refuses a
  -- model that reaches one, in a type or in a value ("which was generated from the program"), and it writes the
  -- statement itself, so nothing else of a certify line gets into the certificate.
  "Lean.protectedExt", "_private.Lean.Namespace.0.Lean.namespacesExt",
  "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
  -- Notes for editors, linters and the build, and the axioms, which are counted here again.
  "Lean.Linter.lintLogExt", "Lean.Meta.completionBlackListExt", "Lean.declRangeExt", "Lean.deprecatedModuleExt",
  "Lean.docStringExt", "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses", "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt"]

/-- The library modules that `Gen.Paths` and `Gen.Image` may import. The author's file sees all of them, with their
notations. `test_user_text` compares the list with the generator. -/
def libraryImports : List Name :=
  (["BranchValue", "ByteAccess", "Certify", "DivideValue", "ExitCertify", "Finish", "FlagValue", "FrameSlots", "KnownCall",
    "KnownReturn", "LayoutPlan", "LoadPost", "LocalAccess", "Loop", "LoopArray", "LoopBitfield", "LoopBranch", "LoopByte",
    "LoopCompare", "LoopControl", "LoopEnd", "LoopExit", "LoopExitValue", "LoopFold", "LoopJoin", "LoopScalar",
    "PathCalls", "Return", "ReverseValue", "SavePair", "StoreListAdd", "StoreListWords", "StoreMapValue", "CompareValue", "StructCertify",
    "StructClaim", "StructRead", "Table", "TransferOps", "ValueJoin", "ValueSigned", "VersionSnapshots"].map
      (`CertiFFI.Card.Entry.CallSafety ++ Name.mkSimple ·)) ++
  (["OpStepBranch", "OpStepCompare", "OpStepLogic", "OpStepNop", "OpStepPre", "OpStepScalar", "OpStepShiftSelect",
    "OpStepSigned", "Uxtx"].map (`CertiFFI.Card.Walk ++ Name.mkSimple ·)) ++
  [`CertiFFI.Card.Rules.Release.Export.KitStpW, `Init]

/-- Lean itself adds an instance of `SizeOf` for each structure. No other instance is allowed. -/
unsafe def sizeOfOnly (consts : Std.HashMap Name ConstantInfo) (entry : EnvExtensionEntry) : Bool :=
  let e := match (unsafeCast entry : ScopedEnvExtension.Entry Meta.InstanceEntry) with
    | .global e | .scoped _ e => e
  match e.globalName? with
  | some n => (n matches .str _ "_sizeOf_inst") &&
    ((consts[n]?.map (·.type.getForallBody.isAppOf ``SizeOf)).getD false)
  | none => false

/-- The library modules that the examples may import. No imported module is replayed,
so any other one could bring a theorem that no kernel has checked. -/
def laterImports (ns mod : Name) : List Name :=
  let names := if mod == ns ++ `Gen.Cases then ["ArrayCalls", "PlatformEntry", "PlatformOutput", "PlatformStack", "PlatformStruct", "PlatformTable"]
    else []
  `Init :: names.map (`CertiFFI.Card.Entry.CallSafety ++ Name.mkSimple ·)

unsafe def checkEntries (ns mod : Name) : IO Unit := do
  let file ← findOLean mod
  let (imports, consts) ← constantsIn file
  for i in imports do
    unless libraryImports.contains i.module || mod == ns ++ `Gen.Image && i.module == ns ++ `Gen.Paths do
      throw <| .userError <| s!"the generated module {mod.componentsRev.head!} imports a module that this tool does not " ++
        s!"allow there ({i.module}). This is a fault of the tool, not of your file. Report this to the tool owner"
  let consts := .ofList consts.toList
  for (data, _) in ← readModuleDataParts (← layers file) do
    for (ext, entries) in data.entries do
      if entries.isEmpty || harmless.contains ext.toString then continue
      if ext == ``Meta.instanceExtension && entries.all (sizeOfOnly consts) then continue
      throw <| .userError <| s!"the generated module {mod.componentsRev.head!} adds something to Lean that could " ++
        s!"change how your file is read ({ext}). This is a fault of the tool, not of your file. Report this to the tool owner"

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

/-- Lean's own recursion, as in `T.rec` for an inductive type `T`. A field of a struct may have such a name, too.
Then `T` is the type that the generator defines for the struct. -/
def recursor (env : Environment) (n : Name) : Bool :=
  (n matches .str _ "rec" | .str _ "recOn" | .str _ "brecOn" | .str _ "fix") && !(env.find? n.getPrefix matches some (.defnInfo _))

/-- Lean made this value from a match or a recursion. -/
def recursive (env : Environment) (value : Expr) : Bool := value.getUsedConstants.any (recursor env)

mutual

/-- The value of `e`, a term on Nat or Int without variables. It goes through the arithmetic and the names of the author
itself and looks at the size of a number before it computes it: Lean limits each exponent, but not the size, so
`(2 ^ 4096) ^ 4096 ^ 4096` through three names would fill the memory. What it does not know goes to Lean, but the numbers
in it are computed here first, also inside a word such as `(BitVec.ofNat 16 n).setWidth 8`. `left` bounds the steps.
`over` says that the number passed one of these two limits. -/
partial def value? (left : IO.Ref Nat) (over : IO.Ref Bool) (e : Expr) : MetaM (Option Int) := do
  let none' : MetaM (Option Int) := do
    over.set true
    return none
  if (← left.get) == 0 then return ← none'
  left.modify (· - 1)
  let value? := value? left over
  let most := 2 ^ 25  -- Bits. That is a number of 4 MB.
  let short (n : Int) : MetaM (Option Int) := if n.natAbs.log2 < most then return some n else none'
  let e := e.consumeMData.headBeta
  if let some n := number? e then return ← short n
  let both (type a b : Expr) (f : Int → Int → Int) : MetaM (Option Int) := do
    let some a ← value? a | return none
    let some b ← value? b | return none
    -- On natural numbers `3 - 5` is 0.
    let n := f a b
    short (if type.isConstOf ``Nat then max n 0 else n)
  let plain (type : Expr) := type.isConstOf ``Nat || type.isConstOf ``Int
  if let .letE _ _ v b _ := e then return ← value? (b.instantiate1 v)
  let reduce (e : Expr) := return (← whnfD e).consumeMData
  let last : MetaM (Option Int) := do
    let some e ← settled? left over e | return none
    match ← reduce e with
    | .lit (.natVal n) => return some (n : Int)
    | .const ``Nat.zero _ => return some 0
    | .app (.const ``Int.ofNat _) n => return (← reduce n).rawNatLit?.map Int.ofNat
    | .app (.const ``Int.negSucc _) n => return (← reduce n).rawNatLit?.map Int.negSucc
    | _ => return none
  match e.getAppFnArgs with
  | (``Neg.neg, #[t, _, a]) => if plain t then return (← value? a).map (- ·) else last
  | (``HAdd.hAdd, #[t, u, _, _, a, b]) => if plain t && t == u then both t a b (· + ·) else last
  | (``HSub.hSub, #[t, u, _, _, a, b]) => if plain t && t == u then both t a b (· - ·) else last
  | (``HMul.hMul, #[t, u, _, _, a, b]) => if plain t && t == u then both t a b (· * ·) else last
  | (``HDiv.hDiv, #[t, u, _, _, a, b]) => if plain t && t == u then both t a b (· / ·) else last
  | (``HMod.hMod, #[t, u, _, _, a, b]) => if plain t && t == u then both t a b (· % ·) else last
  | (``HPow.hPow, #[t, u, _, _, a, n]) =>
    unless plain t && u.isConstOf ``Nat do return ← last
    let some a ← value? a | return none
    let some n ← value? n | return none
    if a.natAbs ≤ 1 && n ≤ most || (a.natAbs.log2 + 1) * n ≤ most then return some (a ^ n.toNat) else none'
  | (``HShiftLeft.hShiftLeft, #[t, u, _, _, a, n]) =>
    unless t.isConstOf ``Nat && u.isConstOf ``Nat do return ← last
    let some a ← value? a | return none
    let some n ← value? n | return none
    if n ≤ most then short (a * 2 ^ n.toNat) else none'
  | (``Nat.cast, #[t, _, n]) => if t.isConstOf ``Int then value? n else last
  | (``Int.ofNat, #[n]) => value? n
  | (``ite, #[_, c, inst, a, b]) =>
    let some (yes, _) ← decided? c inst | return none
    value? (if yes then a else b)
  | (``dite, #[_, c, inst, a, b]) =>
    let some (yes, h) ← decided? c inst | return none
    value? ((if yes then a else b).beta #[h])
  | (``BitVec.toNat, #[w, x]) =>
    let (``BitVec.ofNat, #[_, n]) := x.consumeMData.getAppFnArgs | last
    let (some w, some n) := (number? w, ← value? n) | return none
    return if w < most then some (n % 2 ^ w) else none
  | (f, args) =>
    -- A name of the author, which no module of the library holds. A recursion is left to Lean.
    let .const _ us := e.getAppFn | last
    if ((← getEnv).getModuleIdxFor? f).isSome then return ← last
    let some (.defnInfo v) := (← getEnv).find? f | last
    if recursive (← getEnv) v.value then
      return ← last
    value? ((v.value.instantiateLevelParams v.levelParams us).beta args)

/-- `e` with the value of each number that a call in it takes, also below words. `none` if one has no value. -/
partial def settled? (left : IO.Ref Nat) (over : IO.Ref Bool) (e : Expr) : MetaM (Option Expr) := do
  if (← left.get) == 0 then
    over.set true
    return none
  left.modify (· - 1)
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return ← settled? left over (b.instantiate1 v)
  let .const f us := e.getAppFn | return some e
  -- A word that the author named.
  if ((← getEnv).getModuleIdxFor? f).isNone then
    if (← whnfR (← inferType e)).isAppOf ``BitVec then
      if let some (.defnInfo v) := (← getEnv).find? f then
        unless recursive (← getEnv) v.value do
          return ← settled? left over ((v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs)
  let mut args := e.getAppArgs
  for i in [0:args.size] do
    let a := args[i]!
    if a.rawNatLit?.isSome then continue
    let type ← whnfR (← inferType a)
    if type.isConstOf ``Nat || type.isConstOf ``Int then
      let some n ← value? left over a | return none
      args := args.set! i (if type.isConstOf ``Nat then mkRawNatLit n.toNat else toExpr n)
    else if type.isAppOf ``BitVec then
      let some a ← settled? left over a | return none
      args := args.set! i a
  return some (mkAppN e.getAppFn args)

end

/-- The value of a term on Nat or Int without variables, such as `LIMIT` or `4 * LIMIT + 1`.
Names and `let` are unfolded. `some none` if this needs more than the limits here. The second part says that the number
is too large or its calculation too long, and not only slow in Lean. -/
def closedOver? (e : Expr) : MetaM (Option (Option Int) × Bool) := do
  let some e ← ground? e | return (none, false)
  let left ← IO.mkRef 20000
  let over ← IO.mkRef false
  let n ← limited (value? left over e)
  return (some n, n.isNone && (← over.get))

def closed? (e : Expr) : MetaM (Option (Option Int)) := return (← closedOver? e).1

/-- A number that is converted to `type` and does not fit, however the text spells it. -/
def valued? (decl : Name) (type e : Expr) : MetaM (Option Misfit) := do
  let some (size, name) ← size? type | return none
  let (some n, over) ← closedOver? e | return none
  if over then
    return some ⟨decl, none, 0, s!"`{decl}` converts a number to {name}, but computing it here is too costly. " ++
      "The tool refuses this. Write the number in a shorter way, for example as its value", true⟩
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
  -- Above the limits `valued?` refuses.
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

/-- Through the names that `let` gives. -/
partial def opened (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .fvar id := e then
    if let some v := (← id.getDecl).value? then return ← opened v
  return e

/-- What a word without variables stands for, before anything wraps: `1 <<< 31` is 2147483648 and `-1` is -1. A name of
the author, in `mine`, stands for its definition. `left` bounds the steps, because a chain of `let` names can double them
each time. No number here gets longer than some thousand bits. Nothing is said about what is above these limits. -/
partial def meant? (mine : NameSet) (left : IO.Ref Nat) (e : Expr) : MetaM (Option Int) := do
  if (← left.get) == 0 then return none
  left.modify (· - 1)
  let meant? := meant? mine left
  let short (n : Int) : Option Int := if n.natAbs.log2 < 8192 then some n else none
  let e ← opened e
  if let some n := literal? e then return some n
  let both (a b : Expr) (f : Int → Int → Int) := do
    let some a ← meant? a | return none
    let some b ← meant? b | return none
    return short (f a b)
  let small (n : Expr) : MetaM (Option Nat) := do
    if let some n := literal? n then return if n ≤ 4096 then some n else none
    left.modify (· - 20)  -- This can take Lean longer.
    let n := (← closed? n).join
    return n.bind fun n => if 0 ≤ n && n ≤ 4096 then some n.toNat else none
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) => return (← meant? a).map (- ·)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => both a b (· + ·)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => both a b (· - ·)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => both a b (· * ·)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    let some a ← meant? a | return none
    let some n ← small n | return none
    return if (a.natAbs.log2 + 1) * n ≤ 8192 then some (a ^ n) else none
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, n]) | (``BitVec.shiftLeft, #[_, a, n]) =>
    let some a ← meant? a | return none
    let some n ← small n | return none
    return short (a * 2 ^ n)
  | (``BitVec.ofNat, #[_, n]) | (``BitVec.ofInt, #[_, n]) | (``Nat.cast, #[_, _, n]) | (``Int.cast, #[_, _, n]) =>
    left.modify (· - 20)
    return (← closed? n).join.bind short
  | (f, #[]) =>
    unless mine.contains f do return none
    let some (.defnInfo v) := (← getEnv).find? f | return none
    meant? v.value
  | _ => return none

/-- A signed comparison with a number outside the signed range. On eight bits `x.slt 128` compares with -128, and
`x.toInt < 128` always holds. The first can be meant, as in `x.slt 0x80#8`, so this is a warning. The number may also be
named or computed, as `2 ^ 7` (row 74). `x.toInt ≤ 127` always holds, too, and `x.toInt < 127` does not. The same goes
for `x.sle 127` and `x.slt (-128)`. -/
def signed? (mine : NameSet) (decl : Name) (e : Expr) : MetaM (Option Misfit) := do
  let width (w : Expr) : MetaM (Option Nat) := return number? w <|> (← whnf w).rawNatLit?
  let bits (e : Expr) : MetaM (Option Nat) := do
    match (← opened e).getAppFnArgs with
    | (``BitVec.toInt, #[w, _]) => width w
    | _ => return none
  match e.getAppFnArgs with
  | (``BitVec.slt, #[w, a, b]) | (``BitVec.sle, #[w, a, b]) =>
    let some w ← width w | return none
    let top : Int := 2 ^ (w - 1)
    -- `a ≤ top - 1` and `-top ≤ b` always hold, `top - 1 < b` and `a < -top` never do.
    let (left, right) := if e.isAppOf ``BitVec.sle then (-top, top - 1) else (top - 1, -top)
    for (x, last) in [(a, left), (b, right)] do
      if let some n ← meant? mine (← IO.mkRef 1000) x then
        if 2 ^ (w - 1) ≤ n && n < 2 ^ w then
          return some ⟨decl, none, n.natAbs, s!"{n} counts as {n - 2 ^ w} in this signed comparison on BitVec {w}. " ++
            "Check that this is what you mean", false⟩
        if n == last then
          return some ⟨decl, none, n.natAbs, s!"BitVec {w} as a signed number lies between {-top} and {top - 1}, so the " ++
            s!"comparison with {n} always gives the same answer. Check that this is what you mean", false⟩
    return none
  | (``LT.lt, #[_, _, a, b]) | (``LE.le, #[_, _, a, b]) | (``GT.gt, #[_, _, a, b]) | (``GE.ge, #[_, _, a, b]) =>
    -- `x ≤ n` and `x > n` split the numbers above `n`, `x < n` and `x ≥ n` those from `n` on.
    let above := e.isAppOf ``LE.le || e.isAppOf ``GT.gt
    for (x, y, above) in [(a, b, above), (b, a, !above)] do
      if let some w ← bits x then
        let (n, over) ← closedOver? y
        if over then
          return some ⟨decl, none, 0, s!"`{decl}` compares toInt on BitVec {w} with a number, but computing it here is too costly. " ++
            "The tool refuses this. Write the number in a shorter way, for example as its value", true⟩
        if let some (some n) := n then
          let top : Int := 2 ^ (w - 1)
          if n ≥ top || n < -top || (if above then n == top - 1 else n == -top) then
            return some ⟨decl, none, n.natAbs, s!"toInt on BitVec {w} lies between {-top} and {top - 1}, so the " ++
              s!"comparison with {n} always gives the same answer. Check that this is what you mean", false⟩
    return none
  | _ => return none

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
    if let some m ← signed? mine decl e then found.modify (·.push m)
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
          if !recursive (← getEnv) v.value && (← passesNumber e.getAppArgs) then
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

/-! What the message says about the meaning of a model: which readings its signs have, and the places where a number can
change without a word. This only explains. An error here costs a note and never the answer. -/
namespace Meaning
open Meta

/-- A test on the sign of the word `a - b`: "a is less than b", or that it is not. -/
structure Test where
  decl : Name
  less : Bool
  a : String
  b : String
  text : String
  width : Option Nat  -- Of `a` and `b`, if both are names.
  compares : Bool
  exact : Bool  -- The difference always fits.
  deriving BEq

/-- `text.setWidth bits` makes a longer word out of `known` bits. -/
structure Longer where
  decl : Name
  text : String
  bits : Nat
  known : Nat
  leaves : Array Expr
  deriving BEq

structure Facts where
  words : Array String := #[]
  divides : Bool := false
  rounds : Bool := false
  tests : Array Test := #[]
  longer : Array Longer := #[]
  signed : Array Expr := #[]  -- Names and fields that a signed operation reads.
  steps : Nat := 0

structure Setting where
  mine : NameSet
  decl : Name
  facts : IO.Ref Facts

/-- A written number. Lean may read it as a natural number first: beside `a >>> 16`, `x % 7` divides by `((7 : Nat) : U)`. -/
def natural? (e : Expr) : Option Nat :=
  match e.consumeMData.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) | (``IntCast.intCast, #[_, _, n]) | (``Int.cast, #[_, _, n]) | (``Int.ofNat, #[n]) => Usual.literal? n
  | _ => Usual.literal? e

def int? (e : Expr) : Option Int :=
  match e.consumeMData.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) => (natural? a).map fun n => -(n : Int)
  | _ => (natural? e).map Int.ofNat

/-- Through brackets and the names that `let` and `have` give. -/
partial def opened (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .fvar id := e then
    if let some v := (← id.getDecl).value? then return ← opened v
  return e.headBeta

def width? (type : Expr) : MetaM (Option Nat) := do
  match (← whnf type).getAppFnArgs with
  | (``BitVec, #[w]) => return Usual.number? (← whnf w) <|> (← whnf w).nat?
  | _ => return none

def isWord (type : Expr) : MetaM Bool := return (← whnf type).isAppOf ``BitVec
def isInt (type : Expr) : MetaM Bool := return (← whnf type).isConstOf ``Int
def isNat (type : Expr) : MetaM Bool := return (← whnf type).isConstOf ``Nat

/-- `(a, b)` for a word that is the difference `a - b`. -/
def difference? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← opened e
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, _, _, a, b]) | (``Sub.sub, #[t, _, a, b]) =>
    return if ← isWord t then some (a, b) else none
  | (``BitVec.sub, #[_, a, b]) => return some (a, b)
  | (``HAdd.hAdd, #[t, _, _, _, a, b]) =>
    unless ← isWord t do return none
    match (← opened b).getAppFnArgs with
    | (``Neg.neg, #[_, _, b]) => return some (a, b)
    | _ => return none
  | _ => return none

def signedDifference? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  match (← opened e).getAppFnArgs with
  | (``BitVec.toInt, #[_, x]) => difference? x
  | _ => return none

/-- The difference `x - y`, on the left or right of the sign, against the number `n`. -/
def sense (orEqual left : Bool) (n : Int) (x y : Expr) : Option (Bool × Expr × Expr) :=
  match left, orEqual, n with
  | true, false, 0 | true, true, -1 => some (true, x, y)
  | true, true, 0 | true, false, 1 => some (false, y, x)
  | false, false, 0 | false, true, 1 => some (true, y, x)
  | false, true, 0 | false, false, -1 => some (false, x, y)
  | _, _, _ => none

/-- `(less, a, b, whether it is a comparison)` if `e` looks at the sign of a wrapped difference. -/
def test? (e : Expr) : MetaM (Option (Bool × Expr × Expr × Bool)) := do
  let against (orEqual : Bool) (a b : Expr) (get : Expr → MetaM (Option (Expr × Expr))) := do
    if let some n := int? (← opened b) then
      if let some (x, y) ← get a then
        return (sense orEqual true n x y).map fun (l, x, y) => (l, x, y, true)
    if let some n := int? (← opened a) then
      if let some (x, y) ← get b then
        return (sense orEqual false n x y).map fun (l, x, y) => (l, x, y, true)
    return none
  match e.getAppFnArgs with
  | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) => against false a b signedDifference?
  | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) => against true a b signedDifference?
  | (``BitVec.slt, #[_, a, b]) => against false a b difference?
  | (``BitVec.sle, #[_, a, b]) => against true a b difference?
  | (``BitVec.msb, #[_, a]) => return (← difference? a).map fun (x, y) => (true, x, y, true)
  | (``HShiftRight.hShiftRight, #[t, _, _, _, a, n]) =>
    let some (x, y) ← difference? a | return none
    let (some w, some n) := (← width? t, natural? n) | return none
    return if n + 1 == w then some (true, x, y, false) else none
  | _ => return none

/-- The least and the largest signed number that a word can be, as far as its last step shows it. -/
def range (e : Expr) : MetaM (Option (Int × Int)) := do
  let e ← opened e
  let some w ← width? (← inferType e) | return none
  if w == 0 then return none
  if let some n := natural? e then
    let n : Int := (n % 2 ^ w : Nat)
    let n := if n < 2 ^ (w - 1) then n else n - 2 ^ w
    return some (n, n)
  let all : Int × Int := (-2 ^ (w - 1), 2 ^ (w - 1) - 1)
  match e.getAppFnArgs with
  | (``BitVec.signExtend, #[_, _, x]) =>
    let some v ← width? (← inferType x) | return all
    return if 0 < v && v < w then some (-2 ^ (v - 1), 2 ^ (v - 1) - 1) else all
  | (``BitVec.setWidth, #[_, _, x]) | (``BitVec.zeroExtend, #[_, _, x]) | (``BitVec.truncate, #[_, _, x]) =>
    let some v ← width? (← inferType x) | return all
    return if v < w then some (0, 2 ^ v - 1) else all
  | _ => return all

/-- Whether `a - b` always fits, so that its sign is the comparison. -/
def fitting (a b : Expr) : MetaM Bool := do
  let (some (al, ah), some (bl, bh), some w) := (← range a, ← range b, ← width? (← inferType a)) | return false
  return -2 ^ (w - 1) ≤ al - bh && ah - bl < 2 ^ (w - 1)

/-- Whether `toInt` gives a part of an integer, also inside a fold or a sum. What a natural number, a condition or a proof
holds does not count, so `x.toInt.natAbs` and the length of a filter do not. It counts its steps, because a chain of
`let` names can double them each time. -/
partial def fromSigned (s : Setting) (e : Expr) : MetaM Bool := do
  s.facts.modify fun f => { f with steps := f.steps + 1 }
  if (← s.facts.get).steps > 200000 then throwError "too large"
  let fromSigned := fromSigned s
  match e.consumeMData with
  | .fvar id => match (← id.getDecl).value? with
    | some v => fromSigned v
    | none => return false
  | .lam n t b _ => withLocalDeclD n t fun x => fromSigned (b.instantiate1 x)
  | .letE n t v b _ => withLetDecl n t v fun x => fromSigned (b.instantiate1 x)
  | .proj _ _ e => fromSigned e
  | e@(.app ..) =>
    if e.isAppOf ``BitVec.toInt then return true
    let type ← inferType e
    if (← isNat type) || type.isSort || (← isProp type) || (← isClass? type).isSome then return false
    if e.getAppFn.isLambda then return ← fromSigned e.headBeta
    e.getAppArgs.anyM fromSigned
  | _ => return false

/-- The names and fields that a word is made of. A field counts for every record. -/
partial def leaves (e : Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  match e with
  | .fvar _ => return #[e]
  | .proj s i _ => return #[mkApp (mkConst s) (mkRawNatLit i)]
  | .app .. =>
    let .const f _ := e.getAppFn | return #[]
    if let some p ← getProjectionFnInfo? f then
      if !p.fromClass && e.getAppNumArgs == p.numParams + 1 then
        return #[mkApp (mkConst p.ctorName.getPrefix) (mkRawNatLit p.i)]
    let mut out := #[]
    if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg].contains f then
      for a in e.getAppArgs do
        if ← isWord (← inferType a) then out := out ++ (← leaves a)
    return out
  | _ => return #[]

def written (e : Expr) : MetaM String := do
  return " ".intercalate (((← ppExpr e).pretty (width := 100000)).split Char.isWhitespace |>.toList.map (·.toString)
    |>.filter (· != ""))

def note (s : Setting) (f : Facts → Facts) : MetaM Unit := s.facts.modify f
def word (s : Setting) (w : String) : MetaM Unit :=
  note s fun f => if f.words.contains w then f else { f with words := f.words.push w }

/-- A word that a signed operation reads. -/
def reads (s : Setting) (e : Expr) : MetaM Unit := do
  let found ← leaves e
  note s fun f => { f with signed := f.signed ++ found.filter (!f.signed.contains ·) }

/-- The divisor is a written number that is not 0. -/
def nonzero (e : Expr) : MetaM Bool := do
  let some n := int? (← instantiateMVars e) | return false
  match ← width? (← inferType e) with
  | some w => return n % 2 ^ w != 0
  | none => return n != 0

def orders : List (Name × String) := [(``LT.lt, "<"), (``GT.gt, ">"), (``LE.le, "≤"), (``GE.ge, "≥")]
def named : List (Name × String × Bool) :=
  [(``BitVec.ult, "ult", false), (``BitVec.ule, "ule", false), (``BitVec.udiv, "udiv", false),
   (``BitVec.umod, "umod", false), (``BitVec.slt, "slt", true), (``BitVec.sle, "sle", true),
   (``BitVec.toInt, "toInt", true), (``BitVec.sshiftRight, "sshiftRight", true),
   (``BitVec.sshiftRight', "sshiftRight", true), (``BitVec.sdiv, "sdiv", true), (``BitVec.srem, "srem", true),
   (``BitVec.smod, "smod", true)]
def division : List Name := [``HDiv.hDiv, ``HMod.hMod, ``Div.div, ``Mod.mod, ``BitVec.udiv, ``BitVec.umod, ``BitVec.sdiv,
  ``BitVec.srem, ``BitVec.smod, ``Nat.div, ``Nat.mod, ``Int.ediv, ``Int.emod, ``Int.tdiv, ``Int.tmod,
  ``Int.fdiv, ``Int.fmod]

/-- What one application says. -/
def look (s : Setting) (e : Expr) : MetaM Unit := do
  let .const f _ := e.getAppFn | return
  let args := e.getAppArgs
  if let some (_, sign) := orders.find? (·.1 == f) then
    if h : 0 < args.size then if ← isWord args[0] then word s sign
  if let some (_, w, signed) := named.find? (·.1 == f) then
    word s w
    if signed then for a in args.extract 1 args.size do
      if ← isWord (← inferType a) then reads s a
  if f == ``BitVec.signExtend && args.size == 3 then reads s args[2]!
  if f == ``HShiftRight.hShiftRight && args.size > 0 then if ← isWord args[0]! then word s ">>>"
  if (f == ``HDiv.hDiv || f == ``HMod.hMod) && args.size > 0 then
    let sign := if f == ``HDiv.hDiv then "/" else "%"
    if ← isWord args[0]! then word s sign
    else if h : args.size = 6 then
      if ← isNat args[0]! then
        if (← opened args[4]).getUsedConstants.contains ``BitVec.toNat then word s sign
      else if ← isInt args[0]! then
        if ← fromSigned s args[4] then note s ({ · with rounds := true })
  if division.contains f then
    let given := match args.back? with
      | some b => if f matches ``HDiv.hDiv | ``HMod.hMod then args.size == 6 else
          if f matches ``Div.div | ``Mod.mod then args.size == 4 else
          args.size == if (`BitVec).isPrefixOf f then 3 else 2
      | none => false
    unless given && (← nonzero args.back!) do note s ({ · with divides := true })
  if [``BitVec.setWidth, ``BitVec.zeroExtend, ``BitVec.truncate].contains f && args.size == 3 then
    if let (some known, some bits) := (← width? (← inferType args[2]!), ← width? (← inferType e)) then
      if known < bits then
        let l : Longer := ⟨s.decl, ← written args[2]!, bits, known, ← leaves args[2]!⟩
        note s fun f => if f.longer.contains l then f else { f with longer := f.longer.push l }
  if let some (less, a, b, compares) ← test? e then
    let plain := a.consumeMData.isFVar && b.consumeMData.isFVar
    let width ← if plain then width? (← inferType a) else pure none
    let t : Test := ⟨s.decl, less, ← written a, ← written b, ← written e, width, compares, ← fitting a b⟩
    note s fun f => if f.tests.any fun u => u.decl == t.decl && u.less == t.less && u.a == t.a && u.b == t.b then f
      else { f with tests := f.tests.push t }

/-- The body of the author's own function `e` with its arguments in place, if one of them is a difference. -/
def followed? (s : Setting) (e : Expr) : MetaM (Option Expr) := do
  let .const f us := e.getAppFn | return none
  unless s.mine.contains f do return none
  let some (.defnInfo v) := (← getEnv).find? f | return none
  if v.value.getUsedConstants.contains f then return none
  unless ← e.getAppArgs.anyM fun a => return (← difference? a).isSome || (← signedDifference? a).isSome do return none
  return some ((v.value.instantiateLevelParams v.levelParams us).beta e.getAppArgs)

partial def scan (s : Setting) (depth : Nat) (e : Expr) : MetaM Unit := do
  let go := scan s depth
  s.facts.modify fun f => { f with steps := f.steps + 1 }
  if (← s.facts.get).steps > 200000 then throwError "too large"
  match e with
  | .mdata _ e | .proj _ _ e => go e
  | .lam n t b _ => withLocalDeclD n t fun x => go (b.instantiate1 x)
  -- The left side of an arrow can hold a sign: `a < b → a ≠ b`.
  | .forallE n t b _ => do go t; withLocalDeclD n t fun x => go (b.instantiate1 x)
  | .letE n t v b _ => do go v; withLetDecl n t v fun x => go (b.instantiate1 x)
  | .const .. => look s e
  | .app .. =>
    look s e
    if depth > 0 then if let some b ← followed? s e then scan s (depth - 1) b
    if let .lam .. := e.getAppFn then
      if ← e.getAppArgs.anyM fun a => return (← difference? a).isSome || (← signedDifference? a).isSome then
        go e.headBeta
    for a in e.getAppArgs do
      if a.isSort || (← isProof a) then continue
      if (← isClass? (← inferType a)).isSome then continue
      go a
    unless e.getAppFn.isConst do go e.getAppFn
  | _ => return

/-- The facts of all definitions in `mine`. `named` gives the author's name for one. -/
def facts (mine : Array ConstantInfo) (named : Name → Name) : MetaM Json := do
  let all ← IO.mkRef ({} : Facts)
  let names : NameSet := mine.foldl (fun s ci => s.insert ci.name) {}
  for ci in mine do
    if let .defnInfo v := ci then
      unless v.type.isSort || (← isProp v.type) do
        scan { mine := names, decl := named v.name, facts := all } 2 v.value
  let f ← all.get
  let tests := f.tests.map fun t => json% { model: $(t.decl.toString), less: $(t.less), a: $(t.a), b: $(t.b),
    text: $(t.text), width: $(t.width), compares: $(t.compares), exact: $(t.exact) }
  let longer := (f.longer.filter fun l => l.leaves.any f.signed.contains).map fun l =>
    json% { model: $(l.decl.toString), text: $(l.text), bits: $(l.bits), known: $(l.known) }
  return json% { words: $(f.words), divides: $(f.divides), rounds: $(f.rounds), tests: $tests, longer: $longer }

end Meaning

/-- Constants of the author file below `root`, dependencies first. -/
partial def order (new : Std.HashMap Name ConstantInfo) (root : Name) :
    StateM (NameSet × Array ConstantInfo) Unit := do
  if (← get).1.contains root then return
  let some ci := new[root]? | return
  modify fun (s, a) => (s.insert root, a)
  for n in ci.getUsedConstantsAsSet do order new n
  modify fun (s, a) => (s, a.push ci)

/-- Compiled matches and recursion have names that Lean made. Their print would explain nothing. -/
def own (env : Environment) (value : Expr) : Bool :=
  value.getUsedConstants.all fun n => !n.isInternalDetail && !Usual.recursor env n &&
    !((n matches .str _ "casesOn") && !(env.find? n.getPrefix matches some (.defnInfo _)))

/-- Every operation in brackets, and the type of every conversion and variable. Nothing is cut except proofs. -/
def brackets (o : Options) : Options :=
  ((((o.setBool `pp.parens true).setBool `pp.deepTerms true).set `pp.maxSteps (10000000 : Nat)).setBool `pp.coercions.types true).setBool `pp.funBinderTypes true

/-- `env` holds the libraries and the generated modules with their instances. The author's
definitions join as bare constants, so nothing that the author file registers is in force.
Return the numbers below the model that do not fit their type, the patterns, and Lean's own print of each
definition whose value is still in the author's terms. Last, the facts for the message, or null. -/
def usualModel (env : Environment) (new : Std.HashMap Name ConstantInfo) (mine : Array ConstantInfo)
    (named : Name → Name := id) :
    IO (Array Usual.Misfit × Array Usual.Patterns × Array (Name × String) × Json) := do
  let work : MetaM (Array Usual.Misfit × Array Usual.Patterns × Array (Name × String) × Json) := do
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
        catch e => throwError "definition {v.name} does not have its usual meaning: {e.toMessageData}"
    let kept ← mine.filterMapM fun
      | .defnInfo v => some <$> Usual.patterns new v
      | _ => pure none
    let mut printed := #[]
    for ci in mine do
      if let .defnInfo v := ci then
        if own env v.value && !v.type.isSort then
          let text ← withOptions brackets (Meta.ppExpr v.value)
          printed := printed.push (v.name, text.pretty (width := 110))
    let facts ← tryCatchRuntimeEx (Meaning.facts mine named) fun _ => return .null
    return (← found.get, kept, printed, facts)
  Prod.fst <$> (work.run').toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }

/-- The author's declaration that `decl` comes from. Lean adds names such as `f.match_1` below `f`. -/
def Reading.source? (r : Reading) (decl : Name) : Option (Name × Syntax) := Id.run do
  let mut n := decl
  while !n.isAnonymous do
    if let some d := r.decls.find? (·.1 == n) then return some d
    n := n.getPrefix
  return none

/-- All parts of all names in a text. -/
def nameParts (stx : Syntax) : NameSet := Id.run do
  let mut out : NameSet := {}
  for s in stx.topDown do
    if s.isIdent then out := s.getId.components.foldl (·.insert ·) out
  return out

/-- Is this compiled definition the one that the author wrote as `name`, or a local one in its text? Lean shares compiled
matches and proofs between definitions, so these do not lead back to a text. The author may use such names, too, and
then they stand in the text. -/
def Reading.wrote (r : Reading) (name : Name) (ci : ConstantInfo) : Bool :=
  ci matches .defnInfo _ && (r.source? ci.name).any fun (n, stx) => n == name && (ci.name == name ||
    !ci.name.isInternalDetail || ci.name.components.getLast?.any (nameParts stx).contains)

def mentions (parts : NameSet) (decl : Name) : Bool := decl.components.getLast?.any parts.contains

/-- What a pass shows beside the definitions: the certify line up to the model, and a layout line with a record or structs. -/
def lines (r : Reading) (c : Declared) : Option Syntax × Option Syntax :=
  ((r.stxs.find? fun s => s[0] matches .atom _ "certify" && s[1].getId == c.symbol).bind fun s => do
      let i ← s.getArgs.findIdx? (fun a => a matches .atom _ "models")
      return mkNullNode (s.getArgs.extract 0 (i+2)),
    r.stxs.find? fun s => s[0] matches .atom _ "layout" && ["record", "struct"].any (leaves s).contains)

/-- The arguments of a certify line without the name that stands before each colon. That name is new, so it does not
speak of a definition or a theorem. This goes by the place and never into a term, where `(t : T)` can use a theorem. -/
partial def unnamed (stx : Syntax) : Syntax :=
  if stx.isOfKind nullKind || stx.isOfKind groupKind ||
      stx.getKind matches .str _ "mapArg" | .str _ "structFirst" | .str _ "structNext" then
    let args := stx.getArgs
    stx.setArgs <| args.mapIdx fun i a =>
      if a.isIdent && i > 0 && args[i-1]? matches some (.atom _ "(") && args[i+1]? matches some (.atom _ ":")
      then .missing else unnamed a
  else stx

/-- The author's constants that a reader has to see, and the parts of the names in the texts shown: all constants
below the model, and all below a definition that one of these texts names. Lean can drop such a name. With
`t : 5 = 5 ∧ True` it puts the proof in place of `t.1`, and a function can still take the 5 from the type of that proof.
A local name with the same spelling only shows one definition more. -/
def below (new : Std.HashMap Name ConstantInfo) (r : Reading) (c : Declared) : Array ConstantInfo × NameSet := Id.run do
  let mut found := ((order new c.model).run ({}, #[])).2
  let mut parts : NameSet := {}
  let (line, layout) := lines r c
  -- The symbol names a function of the file with the machine code.
  let line := line.map fun s => unnamed (s.setArg 1 .missing)
  let texts := r.decls.reverse.map fun (n, stx) => (some n, stx)
  -- A text names only what stands above it. The two lines can name everything.
  for (name?, stx) in (line.toArray ++ layout.toArray).map (none, ·) ++ texts do
    if let some name := name? then
      unless !isTheorem stx && found.2.any (r.wrote name) do continue
    let here := nameParts stx
    parts := here.foldl (·.insert ·) parts
    for (other, text) in r.decls do
      if !isTheorem text && mentions here other then found := ((order new other).run found).2
  return (found.2, parts)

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

/-- A number written in a pattern, while Lean kept its remainder. -/
structure Wrapped where
  refusal : Refusal
  number : Nat
  /-- Its place in the text, and the place of its pattern. -/
  spot : Lean.Syntax.Range
  pattern : Lean.Syntax.Range
  /-- Where its declaration ends. -/
  stop : String.Pos.Raw
  /-- No match of the declaration kept the number itself. -/
  sure : Bool

def wrapped (r : Reading) (kept : Array Usual.Patterns) : Array Wrapped := Id.run do
  let mut out := #[]
  for (name, stx) in r.decls do
    let kept := kept.filter fun p => (r.source? p.decl).any (·.1 == name)
    for pattern in patternsOf stx do
      for s in patternNumbers pattern do
        let some n := s.isNatLit? | continue
        let some (_, size, name) := (kept.flatMap (·.words)).find? fun (m, size, _) => n ≥ size && n % size == m
          | continue
        let some spot := s.getRange? | continue
        out := out.push { refusal := ⟨spot.start, Usual.unfit n size name⟩, number := n, spot
                          pattern := pattern.getRange?.getD spot, stop := stx.getTailPos?.getD spot.stop
                          sure := !kept.any (·.numbers.contains n) }
  return out

/-- Names that stand alone in a pattern. A name with arguments, as in `some x`, is a constructor, or Lean refuses it. -/
partial def patternNames (stx : Syntax) : Array Syntax :=
  -- Lean's parser puts an empty name into brackets.
  if stx.isIdent then (if stx.getId.eraseMacroScopes.isAnonymous then #[] else #[stx])
  else if stx.isOfKind ``Term.dotIdent then #[]
  else if stx.isOfKind ``Term.app then patternNames stx[1]
  else if stx.isOfKind ``Term.typeAscription then patternNames stx[1]
  else stx.getArgs.flatMap patternNames

/-- The parts of a pair that is written as one. -/
partial def components (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Term.paren then components stx[1]
  else if stx.isOfKind ``Term.tuple && stx[1].getNumArgs == 3 then #[stx[1][0]] ++ stx[1][2].getSepArgs
  else #[stx]

/-- What a term calls, and with what: `f a b`, `f a <| b`, `f a $ b` and `b |> f a`. -/
partial def called (stx : Syntax) : Syntax × Array Syntax :=
  let more (f : Syntax) (args : Array Syntax) := let (g, first) := called f; (g, first ++ args)
  if stx.isOfKind ``Term.paren then called stx[1]
  else if stx.isOfKind ``Term.app then more stx[0] stx[1].getArgs
  else if stx.isOfKind ``«term_<|_» || stx.isOfKind ``«term_$__» then more stx[0] #[stx[stx.getNumArgs - 1]]
  else if stx.isOfKind ``«term_|>_» then more stx[2] #[stx[0]]
  else (stx, #[])

/-- The patterns of `patternsOf`, one for each value that is matched, with the text of this value. For `fun | b, a => ...` it is
what the `fun` gets at once, or `missing`. The equations of a function name no value. -/
partial def matched (stx : Syntax) : Array (Syntax × Option Syntax) :=
  if stx.isOfKind ``Term.byTactic then #[] else
    let args := stx.getArgs
    let split (pattern value : Syntax) : Array (Syntax × Option Syntax) :=
      let (ps, vs) := (components pattern, components value)
      if ps.size == vs.size then ps.zip (vs.map some) else #[(pattern, some value)]
    let alternatives (alt : Syntax) := alt[1].getSepArgs.map (·.getSepArgs)
    if stx.isOfKind ``Term.match then
      let values := stx[3].getSepArgs.map (·[1])
      let alts := stx[5][0].getArgs
      alts.flatMap (fun alt => (alternatives alt).flatMap fun ps => (ps.zip values).flatMap fun (p, v) => split p v) ++
        (values ++ alts.map (·[3])).flatMap matched
    else if (called stx).1.isOfKind ``Term.fun && (called stx).1[1].isOfKind ``Term.matchAlts then
      let (f, given) := called stx
      let alts := f[1][0].getArgs
      alts.flatMap (fun alt => (alternatives alt).flatMap fun ps => ps.zipIdx.flatMap fun (p, i) => split p (given.getD i .missing)) ++
        (given ++ alts.map (·[3])).flatMap matched
    else
      let here := if stx.isOfKind ``Term.matchAlt then (alternatives stx).flatten.map (·, none)
        else if notation? stx.getKind then
          match args.findIdx? fun a => a matches .atom _ "let" | .atom _ "matches" with
          | some i => if args[i]! matches .atom _ "let" then split stx[i+1] stx[i+3] else split stx[i+1] stx[i-1]
          | none => #[]
        else #[]
      here ++ args.flatMap matched

/-- The author's definitions among these constants, with their texts. Also one whose compiled match the author uses by
hand, as `match_1` below `open f`: then this name stands in one of the shown texts, whose names are `said`. -/
def written (r : Reading) (mine : Array ConstantInfo) (said : NameSet) : Array (Name × Syntax) :=
  r.decls.filter fun (name, stx) => !isTheorem stx && mine.any fun ci => r.wrote name ci ||
    (ci matches .defnInfo _ && mentions said ci.name && (r.source? ci.name).any (·.1 == name))

/-- In a pattern, a name of one part is a new variable that fits every value, unless it is a constructor. So
`| LIMIT, 0 => 1` holds for every first number, also below `def LIMIT := 100`, which the message shows beside it. -/
def renamed (env : Environment) (r : Reading) (shown : Array (Name × Syntax)) : Option Refusal := Id.run do
  let fits := " fits every value, because Lean takes it for a new variable. It does not mean "
  let instead := "Write the value itself, or compare with `if`"
  for (_, stx) in shown do
    for id in (patternsOf stx).flatMap patternNames do
      let n := id.getId.eraseMacroScopes
      unless n.isAtomic do continue
      let at_ := id.getPos?.getD 0
      if let some (own, _) := r.decls.find? fun (d, s) => !isTheorem s && d.components.getLast? == some n then
        return some ⟨at_, s!"in this pattern, {n}{fits}your definition {own}. {instead}"⟩
      let known := (if env.contains n then [n] else []) ++ getAliases env n (skipProtected := false) ++
        ((`CertiFFI :: r.opens).map (· ++ n)).filter env.contains
      if known.any fun k => env.find? k matches some (.ctorInfo _) | some (.thmInfo _) then continue
      if let some k := known.head? then
        return some ⟨at_, s!"in this pattern, {n}{fits}the library's {k}. {instead}"⟩
  return none

/-- A `where` helper `foo.match_1` of `holder` becomes `holder.foo.match_1`. Below another definition
`holder.foo`, `source?` would take it for a part of that one, and no check would read the helper's own text. -/
def dotted (r : Reading) : Option Refusal := Id.run do
  for (_, stx) in r.decls do
    for s in stx.topDown do
      unless s.isOfKind ``Term.letRecDecl do continue
      let some id := s[2].find? (·.isIdent) | continue
      let n := id.getId.eraseMacroScopes
      unless n.isAtomic do
        return some ⟨id.getPos?.getD 0, s!"the helper `{n}` has a dot in its name, so the tool could take it for a " ++
          "part of another definition. Choose a name without a dot"⟩
  return none

/-- The tactic blocks of a definition, without those inside another one and without termination proofs. `‹T›` is one. -/
partial def blocks (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Term.byTactic || stx.isOfKind ``«term‹_›» then #[stx]
  else if stx.isOfKind ``Termination.suffix then #[]
  else stx.getArgs.flatMap blocks

/-- Elaborate the author file again up to the byte `last`, for what Lean knows about places in the text. -/
def again (ctx : InputContext) (env : Environment) (last : Nat) (fault : IO.Error) : IO (Array Elab.InfoTree) := do
  let ctx := mkInputContext (String.Pos.Raw.extract ctx.inputString 0 ⟨last⟩) ctx.fileName
  let (_, start, _) ← parseHeader ctx
  let state := (← Elab.IO.processCommands ctx start
    { Elab.Command.mkState env with infoState.enabled := true }).commandState
  if state.messages.toList.any fun m => m.severity == .error && ctx.fileMap.ofPosition m.pos < ⟨last⟩ then throw fault
  return state.infoState.trees.toArray.map (·.substitute state.infoState.assignment)

/-- A name in a pattern is new, also where an argument, a `let` or a `where` helper has this name already. So
`match x, y with | limit, 0 => limit` gives `x`, below an argument `limit`. Lean knows the older name at this place.
`match xs with | x :: xs` names a part of the same value, which is fine. In the equations of a function no value is
named, and `| x :: xs, acc` below an argument `xs` is common, so there this is only a doubt. -/
def repeated (trees : Array Elab.InfoTree) (shown : Array (Name × Syntax)) : IO (Option Refusal × Array Refusal) := do
  let mut doubts := #[]
  for (_, stx) in shown do
    for (pattern, value?) in matched stx do
      for id in patternNames pattern do
        let n := id.getId.eraseMacroScopes
        let some spot := id.getRange? | continue
        if n.isAtomic && (n.toString (escape := false)).contains '.' then
          return (some ⟨spot.start, s!"in this pattern, `{n}` is a new variable that fits every value. It does not mean " ++
            "something that you defined. Write the value itself, or compare with `if`"⟩, #[])
        if value?.any fun v => v.isIdent && v.getId.eraseMacroScopes == n then continue
        let mut older := false
        for t in trees do
          older := older || (← t.foldInfoM (init := false) fun _ i (out : Bool) => return out || match i with
            | .ofTermInfo i => i.isBinder && i.expr.isFVar && i.stx.getRange? == some spot &&
                i.lctx.any fun d => d.userName == n && d.fvarId != i.expr.fvarId!
            | _ => false)
        unless older do continue
        let why := s!"in this pattern, `{n}` is a new variable that fits every value. It is not the `{n}` that you " ++
          "already have there"
        if value?.isSome then
          return (some ⟨spot.start, s!"{why}. If you mean that one, compare with `if`. Otherwise choose another name"⟩, #[])
        doubts := doubts.push ⟨spot.start, s!"{why}. Check that you mean this"⟩
  return (none, doubts)

/-- One match kept 256 and another kept 0. Compiled matches have no place in the text, so elaborate the file again up
to these declarations, and take the type that Lean gives the number at its own place, or the word around it as in
`256#8`. `env` is what the author file imports, and `read` has let every command through. Nothing but these types is
used afterwards. An error, or a number without a complete type, stops the run. -/
def typed (ctx : InputContext) (env : Environment) (doubts : Array Wrapped) : IO (Option Refusal) := do
  let some last := (doubts.map (·.stop.byteIdx)).max? | return none
  let fault := IO.userError ("the tool reads the author file a second time to check the numbers " ++
    "in patterns, and this second reading failed. Report this to the tool owner")
  let trees ← again ctx env last fault
  for d in doubts do
    let mut known := false
    for t in trees do
      let around ← t.foldInfoM (init := #[]) fun c i (out : Array (Bool × Option (Nat × String))) => do
        let .ofTermInfo i := i | return out
        let some here := i.stx.getRange? | return out
        unless here.start ≤ d.spot.start && d.spot.stop ≤ here.stop &&
            d.pattern.start ≤ here.start && here.stop ≤ d.pattern.stop do return out
        c.runMetaM i.lctx do
          try
            let type ← instantiateMVars (← Meta.inferType i.expr)
            return out.push (i.stx.isOfKind numLitKind && !type.hasExprMVar, ← Usual.size? type)
          catch _ => return out
      known := known || around.any (·.1)
      if let some (size, name) := (around.filterMap (·.2)).find? (d.number ≥ ·.1) then
        return some { d.refusal with why := Usual.unfit d.number size name }
    unless known do throw fault
  return none

/-- A tactic block may prove something, but not choose a value: `by first | exact cap x | exact x` is `x` when the first
does not fit, and the message shows `cap`. Lean says at the place of the block whether its type is a proposition. -/
def chosen (trees : Array Elab.InfoTree) (shown : Array (Name × Syntax)) : IO (Option Refusal) := do
  let found := shown.flatMap fun (_, stx) => (blocks stx).filterMap (·.getRange?)
  -- A tactic can also fill a value that is still open in a local name: `let y : U := _`, and later `exact (rfl : y = x)`.
  -- An open proof is fine.
  let closed (e : Expr) : MetaM Bool := do
    (← Meta.getMVars (← instantiateMVars e)).allM fun m => do Meta.isProp (← m.getType)
  let isProof (type : Expr) : MetaM Bool := do
    let type ← instantiateMVars type
    if type.hasExprMVar || !(← Meta.isProp type) then return false
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        unless (← closed d.type) && (← (d.value? (allowNondep := true)).elim (pure true) closed) do return false
    return true
  for block in found do
    -- The size of each place inside the block, and whether all goals there, or the term, are propositions.
    let mut seen : Array (Nat × Bool) := #[]
    for t in trees do
      seen := seen ++ (← t.foldInfoM (init := #[]) fun c i (out : Array (Nat × Bool)) => do
        let some here := i.stx.getRange? | return out
        unless block.start ≤ here.start && here.stop ≤ block.stop do return out
        let size := here.stop.byteIdx - here.start.byteIdx
        match i with
        | .ofTacticInfo i =>
          let goals : List MVarId := i.goalsBefore
          if goals.isEmpty then return out
          let proof ← { c with mctx := i.mctxBefore }.runMetaM {} <| goals.allM fun (g : MVarId) => g.withContext do
            try isProof (← g.getType) catch _ => return false
          return out.push (size, proof)
        | .ofTermInfo i =>
          unless here.start == block.start && here.stop == block.stop do return out
          return out.push (size, ← c.runMetaM i.lctx do
            try isProof (← Meta.inferType i.expr) catch _ => return false)
        | _ => return out)
    -- The largest place is the block itself or its first tactics. Values inside a proof do not matter.
    let widest := seen.foldl (max · ·.1) 0
    let proofs := (seen.filter (·.1 == widest)).map (·.2)
    if proofs.isEmpty || proofs.contains false then
      return some ⟨block.start, "here Lean chooses a value with a tactic (`by` or `‹ ›`), and the pass message " ++
        "would not show which one. Write the value itself. In a definition, a tactic may only prove something, " ++
        "and it may not fix a value that you left open before, for example with `_`"⟩
  return none

/-- What a name in the author's text can mean: a definition of the file, or what the layout line declares, such as `Row.len`. -/
def meanings (new : Std.HashMap Name ConstantInfo) (r : Reading) : Array Name :=
  let declared := new.toArray.filterMap fun (n, ci) =>
    if ci matches .defnInfo _ && (r.source? n).isNone && !n.isInternalDetail && !r.certs.any (·.symbol.isPrefixOf n)
    then some n else none
  (r.decls.filter (!isTheorem ·.2)).map (·.1) ++ declared.qsort Name.lt

/-- Can the text `name` stand for `full`? `len` can stand for `Row.len`. -/
def shortens (name full : Name) : Bool := !name.isAnonymous && name.components.isSuffixOf full.components

/-- Which of `names` can the text `name` mean at this place? `space` is the namespace around the place, and every level of it
counts, as do the opened namespaces. Where the definition stands in the file does not matter, nor which one Lean takes. -/
def inSight (names : Array Name) (space : Name) (opened : List Name) (name : Name) : Array Name := Id.run do
  let mut spaces := opened
  let mut n := space
  while !n.isAnonymous do
    spaces := n :: spaces
    n := n.getPrefix
  return names.filter fun full => (.anonymous :: spaces).any (· ++ name == full)

def Reading.inSight (r : Reading) (names : Array Name) (decl name : Name) : Array Name :=
  PageOne.inSight names decl.getPrefix ((r.opened.lookup decl).getD []) name

/-- The type `e` without the author's names for types. A struct of the layout line keeps its name if `structs` is false: two
structs of equal places are one type for Lean, but not for a reader. -/
def bareType (new : Std.HashMap Name ConstantInfo) (r : Reading) (structs : Bool) (e : Expr) : Expr := Id.run do
  let mut e := e
  for _ in [0:20] do
    let next := (e.replace fun
      | .const n us => match new[n]? with
        | some (.defnInfo d) => if structs || (r.source? n).isSome then some (d.value.instantiateLevelParams d.levelParams us) else none
        | _ => none
      | _ => none).headBeta
    if next == e then return e
    e := next.replace fun e => if e.isHeadBetaTarget then some e.headBeta else none
  return e

/-- Is `n` a type, or a family of types, of the author or of the layout line? -/
def isTypeName (new : Std.HashMap Name ConstantInfo) (n : Name) : Bool :=
  match new[n]? with
  | some (.defnInfo d) => d.type.getForallBody.consumeMData.isSort
  | _ => false

/-- Are `a` and `b` two names of one type, such as `Row` and `Token` after `abbrev Row := Token`? -/
def sameType (env : Environment) (new : Std.HashMap Name ConstantInfo) (r : Reading) (a b : Name) : Bool := Id.run do
  let ours (e : Expr) := e.consumeMData.getAppFn.constName?.any new.contains
  let (x, y) := (bareType new r false (mkConst a), bareType new r false (mkConst b))
  if x == y then return true
  if ours x && ours y then return false
  let (x, y) := (bareType new r true (mkConst a), bareType new r true (mkConst b))
  if x.isLambda || y.isLambda then
    -- A family of types, such as `abbrev Few (n : Nat) := List U`. The first word decides.
    let head (e : Expr) := Id.run do
      let mut e := e
      while e.isLambda do e := e.bindingBody!
      return e.consumeMData.getAppFn.constName?
    return (head x).isSome && head x == head y
  return x == y || match Kernel.isDefEq env {} x y with
    | .ok same => same
    | .error _ => false

/-- Can a name in the text of `decl`, or a first part of it as `step` in `step.toNat`, mean two of `names`? Then Lean has to
say what it means. `hidden` refuses a definition that has the name of one in the library. -/
def doubtful (new : Std.HashMap Name ConstantInfo) (r : Reading) (names : Array Name) (decl : Name) (stx : Syntax) : Bool := Id.run do
  for s in stx.topDown do
    unless s.isIdent do continue
    let parts := s.getId.eraseMacroScopes.components
    for part in parts do
      -- Behind a dot the namespace is a type, and a type can have two names.
      if (names.filter fun n => n.components.getLast? == some part && isTypeName new n.getPrefix).size > 1 then return true
    for i in [1:parts.length + 1] do
      let part := (parts.take i).foldl (· ++ ·) .anonymous
      if (r.inSight names decl part).isEmpty then continue
      if (names.filter (shortens part)).size > 1 then return true
  return false

/-- The refusal of a name that a reader can take for something else than Lean. `first` is the first line of the author's
text. `known` is false if only Lean's rules for `open` say which one it takes. -/
def twoMeanings (ctx : InputContext) (first : Nat) (r : Reading) (pos : String.Pos.Raw) (name full other : Name)
    (known := true) : Refusal := Id.run do
  let line (p : String.Pos.Raw) := (ctx.fileMap.toPosition p).line + 1 - first
  let place (n : Name) := (r.decls.find? (·.1 == n)).map fun d => line (d.2[1][1].getPos?.getD 0)
  let field (n : Name) := (place n).isNone && !n.getPrefix.isAnonymous
  let mixed := (place full).isNone || (place other).isNone
  let say (n : Name) := match place n with
    | some l => s!"{if mixed then "your definition " else ""}`{n}` (line {l})"
    | none => if field n then s!"the field `{n.replacePrefix n.getPrefix .anonymous}` of `{n.getPrefix}`" else s!"`{n}` of the layout line"
  let early := match place full, place other with
    | none, _ => true
    | _, none => false
    | some a, some b => a ≤ b
  let (a, b) := if early then (full, other) else (other, full)
  let taken := if !known then "Lean chooses one of them by its own rules, and a reader can take the other."
    else s!"Lean takes {if field full then "the field" else if field other then "your definition" else s!"`{full}`"} here, and a reader can take the other."
  return ⟨pos, s!"`{name}` in line {line pos} of the author file can mean two things: {say a} or {say b}. {taken} " ++
    "Give one of the two another name and run the tool again."⟩

/-- The structs of the layout line in a type, from left to right. -/
def structsIn (new : Std.HashMap Name ConstantInfo) (r : Reading) (type : Expr) : List Name := go (bareType new r false type)
where go : Expr → List Name
  | .const n _ => if isTypeName new n then [n] else []
  | .app f a => go f ++ go a
  | .lam _ a b _ | .forallE _ a b _ => go a ++ go b
  | .mdata _ e => go e
  | _ => []

/-- The values that are written with a type, as `(t : Head)`, and the field behind the dot, except in proofs. -/
partial def ascribed (stx : Syntax) (field : Option Name := none) : Array (Syntax × Option Name) :=
  if stx.isOfKind ``Term.byTactic then #[]
  else if stx.isOfKind ``Term.paren then ascribed stx[1] field
  else if stx.isOfKind ``Term.proj || stx.isOfKind ``Term.pipeProj then
    stx.getArgs.flatMap fun a => ascribed a (if stx[2].isIdent then some stx[2].getId else none)
  else (if stx.isOfKind ``Term.typeAscription && stx[3].getNumArgs > 0 then #[(stx, field)] else #[]) ++
    stx.getArgs.flatMap fun a => ascribed a

/-- Two structs with the same places are one type for Lean. It drops the `Head` of `(t : Head).len` and takes the field of the
struct that `t` has, while a reader looks at the `len` of Head. Nothing of this is left in the term. -/
def disguised (ctx : InputContext) (first : Nat) (new : Std.HashMap Name ConstantInfo) (r : Reading)
    (trees : Array Elab.InfoTree) (shown : Array (Name × Syntax)) : IO (Option Refusal) := do
  for (value, field) in shown.flatMap fun (_, stx) => ascribed stx do
    let (whole, type) := (value.getRange?, value[3].getRange?)
    for t in trees do
      let (written, given) ← t.foldInfoM (init := ([], [])) fun c i (written, given) => do
        let .ofTermInfo i := i | return (written, given)
        if i.stx.isOfKind ``Term.typeAscription && i.stx.getRange? == whole then
          let type ← c.runMetaM i.lctx do instantiateMVars (← Meta.inferType i.expr)
          return (written, structsIn new r type :: given)
        if i.stx.getRange? == type then
          return (structsIn new r (instantiateMVarsCore c.mctx i.expr).1 :: written, given)
        return (written, given)
      for a in written do for b in given do
        let some (a, b) := (a.zip b).find? fun (a, b) => a != b | continue
        let text (s : Syntax) := (s.getRange?.map fun x => String.Pos.Raw.extract ctx.inputString x.start x.stop).getD ""
        let pos := value.getPos?.getD 0
        let taken := match field with
          | some f => s!" Lean takes `{b ++ f}` here, and a reader can take `{a ++ f}`."
          | none => ""
        let but := if text value[3] == a.toString then "" else s!", not `{a}`"
        return some ⟨pos, s!"`{text value[1]}` in line {(ctx.fileMap.toPosition pos).line + 1 - first} of the author file is written as " ++
          s!"`{text value[3]}`, but its struct is `{b}`{but}.{taken} Use `{b}` there."⟩
  return none

/-- `len r` below `Row` means the field `Row.len`, also if the message shows a `def len` beside it, and `step` below `Fast`
means `Fast.step` beside a `def step`, but only if `Fast.step` stands above. A text that Lean prints would say so, but a match
or a recursion has no print. So a name is refused if a definition of the author that Lean does not take is in sight, too. A
full name is fine, unless it is also the end of a longer one in sight. A local variable and a `where` helper are fine. The type
of `r` decides what `r.len` means, so there a name is refused only if the type has two names, as after `abbrev Row := Token`,
and both have a `len`. What each name means comes from Lean, not from its spelling. -/
def twofold (ctx : InputContext) (env : Environment) (first : Nat) (new : Std.HashMap Name ConstantInfo) (r : Reading)
    (trees : Array Elab.InfoTree) (names : Array Name)
    (shown : Array (Name × Syntax)) : IO (Option Refusal) := do
  for (decl, stx) in shown do
    unless doubtful new r names decl stx do continue
    let some text := stx.getRange? | continue
    for t in trees do
      let found ← t.foldInfoM (init := none) fun _ i (out : Option Refusal) => do
        if out.isSome then return out
        let .ofTermInfo i := i | return out
        let some here := i.stx.getRange? | return out
        unless !i.isBinder && text.start ≤ here.start && here.stop ≤ text.stop do return out
        -- Lean marks what it takes behind a dot, also for the `len` of the word `r.len`.
        if i.stx.isOfKind `Lean.Parser.Term.identProj then
          let .const full _ := i.expr.getAppFn.consumeMData | return out
          let some last := full.components.getLast? | return out
          unless String.Pos.Raw.extract ctx.inputString here.start here.stop == last.toString do return out
          let found := names.filter fun n => n != full && n.components.getLast? == some last && isTypeName new n.getPrefix
          let some other := found.find? (sameType env new r full.getPrefix ·.getPrefix) | return out
          return some (twoMeanings ctx first r here.start last full other)
        unless i.stx.isIdent do return out
        if String.Pos.Raw.get ctx.inputString (String.Pos.Raw.prev ctx.inputString here.start) == '.' then return out
        let name := i.stx.getId.eraseMacroScopes
        let full? := match i.expr.getAppFn.consumeMData with
          | .const n _ => some n
          | .fvar x => i.lctx.auxDeclToFullName.get? x  -- a definition that calls itself
          | _ => none
        let some full := full? | return out
        unless names.contains full do return out
        let some other := (r.inSight names decl name).find? (· != full) | return out
        return some (twoMeanings ctx first r here.start name full other)
      if found.isSome then return found
  return none

/-- The same for the certify line. It stands outside every namespace, so only `open` shortens a name there. -/
def twofoldLine (ctx : InputContext) (first : Nat) (r : Reading) (names : Array Name) (c : Declared) (line : Syntax) :
    Option Refusal := Id.run do
  let model := c.model
  let opened := (r.opened.lookup c.symbol).getD []
  let mut type := false
  for s in line.topDown do
    match s with
    | .atom _ w => type := w == ":" || w == "returns" || w == "models" || (type && w != "@")
    | .ident .. =>
      let name := s.getId.eraseMacroScopes
      let found := inSight names .anonymous opened name
      if type && found.size > 1 then
        let full := if found.contains model then model else found[0]!
        let some other := found.find? (· != full) | continue
        return some (twoMeanings ctx first r (s.getPos?.getD 0) name full other (known := found.contains model))
    | _ => pure ()
  return none

/-- The name of a parameter, or none if the author gave it none. Lean calls `_`, `fun _ => ...` and the arguments of
`| a, b => ...` all `x`, and an arrow `a`. Such a name is hygienic, and an `x` of the author is not. -/
def authored (n : Name) : Option String :=
  if n.hasMacroScopes || n.isAnonymous || n.isInaccessibleUserName then none else some n.toString

/-- A type such as `Op`, with `abbrev Op := U → U → U`, is a function type. -/
def arrow (env : Environment) (new : Std.HashMap Name ConstantInfo) (type : Expr) : Expr := Id.run do
  let mut e := type.consumeMData
  for _ in [0:20] do
    let .const n _ := e.getAppFn | return e
    let some (.defnInfo d) := new[n]? <|> env.find? n | return e
    e := (d.value.beta e.getAppArgs).consumeMData
  return e

/-- All explicit parameters in their order, also those behind the last name: `:= flip beyond` has two without a name. -/
partial def parameters (env : Environment) (new : Std.HashMap Name ConstantInfo) (type value : Expr) : List (Option String) :=
  let add (bi : BinderInfo) (n : Option String) (rest : List (Option String)) := if bi.isExplicit then n :: rest else rest
  match arrow env new type, value.consumeMData with
  | .forallE t _ b _, .lam n _ v bi => add bi (authored n <|> authored t) (parameters env new b v)
  | .forallE t _ b bi, _ => add bi (authored t) (parameters env new b value)
  | type, .lam n _ v bi => add bi (authored n) (parameters env new type v)
  | _, _ => []

/-- The explicit parameters of a definition of the author, with their names. -/
def namesOf (env : Environment) (new : Std.HashMap Name ConstantInfo) (n : Name) : List (Option String) :=
  match new[n]? with
  | some (.defnInfo d) => parameters env new d.type d.value
  | _ => []

/-- Can the text hold a call that `crossed` reports? It must name a definition and two of its parameters. -/
def crossable (env : Environment) (new : Std.HashMap Name ConstantInfo) (r : Reading) (stx : Syntax) : Bool := Id.run do
  let mut words : Std.HashMap String Nat := {}
  for s in stx.topDown do
    unless s.isIdent do continue
    for part in s.getId.eraseMacroScopes.components do
      let part := (part.toString.dropWhile (· == '_')).toString
      words := words.insert part (words.getD part 0 + 1)
  for (n, ci) in new do
    unless ci matches .defnInfo _ do continue
    let some short := n.components.getLast? | continue
    let some (_, own) := r.source? n | continue
    -- A definition names itself once.
    unless words.getD (short.toString.dropWhile (· == '_')).toString 0 > (if own == stx then 1 else 0) do continue
    let names := (namesOf env new n).filterMap id
    if (names.filter fun p => words.contains (p.dropWhile (· == '_')).toString).length > 1 then return true
  return false

/-- Every call of a definition of the author with the names of the parameters and of the variables that it gets. The runner
looks for exchanged names, as in `beyond a b` for `def beyond (b a : Rect)`. A call in a match or a recursion counts too, so
the calls come from Lean's reading of the text and not from the compiled definition. -/
def crossed (ctx : InputContext) (env : Environment) (first : Nat) (new : Std.HashMap Name ConstantInfo) (r : Reading)
    (trees : Array Elab.InfoTree) (shown : Array (Name × Syntax)) : IO (Array Json) := do
  let mut out := #[]
  for (decl, stx) in shown do
    let some text := stx.getRange? | continue
    unless crossable env new r stx do continue
    for t in trees do
      out ← t.foldInfoM (init := out) fun c i (out : Array Json) => do
        let .ofTermInfo i := i | return out
        let some here := i.stx.getRange? | return out
        unless text.start ≤ here.start && here.stop ≤ text.stop do return out
        let (e, _) := instantiateMVarsCore c.mctx i.expr
        let e := e.consumeMData
        unless e.isApp do return out
        -- Inside its own text a definition is a local constant.
        let callee? : Option (Name × Expr × List (Option String)) := match e.getAppFn.consumeMData with
          | .const n _ => if (r.source? n).any (!isTheorem ·.2) then new[n]?.map fun ci => (n, ci.type, namesOf env new n) else none
          | .fvar x => do
            let n ← i.lctx.auxDeclToFullName.get? x
            let d ← i.lctx.find? x
            let n := (privateToUserName? n).getD n
            return (n, d.type, parameters env new d.type (.sort .zero))
          | _ => none
        let some (name, type, names) := callee? | return out
        let mut type := type
        let mut given := #[]
        for a in e.getAppArgs do
          let .forallE _ _ b bi := arrow env new type | break
          type := b
          unless bi.isExplicit do continue
          let variable? := match a.consumeMData with
            | .fvar x => (i.lctx.find? x).bind (authored ·.userName)
            | _ => none
          given := given.push (variable?.getD "")
        let raw := ((i.stx.getSubstring? (withLeading := false) (withTrailing := false)).map (·.toString)).getD ""
        let said := " ".intercalate ((raw.map fun c => if c.isWhitespace then ' ' else c).splitOn " " |>.filter (· != ""))
        -- For `b |> beyond a` Lean also has the call `beyond a b`, which stands nowhere in the text.
        if said.isEmpty then return out
        let line := (ctx.fileMap.toPosition here.start).line + 1 - first
        let call := json% { «in»: $(decl.toString), line: $line, text: $said, callee: $(name.toString),
                            parameters: $(names.map (·.getD "_")), arguments: $given }
        return if given.size < 2 || out.contains call then out else out.push call
  return out

/-- The names that `fun` binds, in the order of its arguments. `(b a : U)` is two, and Lean reads it like a call of `b`. -/
partial def bound (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Term.explicitBinder then stx[1].getArgs
  else if stx.isOfKind ``Term.typeAscription || stx.isOfKind ``Term.paren then bound stx[1]
  else if stx.isOfKind ``Term.app then #[stx[0]] ++ stx[1].getArgs
  else #[stx]

/-- Where a `let` or a `fun` binds one of the names `own` of the arguments again. A `let` counts if its value uses another
argument, as in `let (a, b) := (b, a)` but not in `let a := a + 1`, and a `fun` if it gets something else at once, as in
`(fun (b a : U) => a - b) a b`. With `all`, each one counts. `repeated` refuses a pattern of `match` or `fun |`. -/
partial def rebound (own : List Name) (all : Bool) (stx : Syntax) : Array Syntax :=
  let name (s : Syntax) := s.getId.eraseMacroScopes
  let mine (pattern : Syntax) := (patternNames pattern).filter fun s => own.contains (name s)
  let pairs (pattern value : Syntax) :=
    let (ps, vs) := (components pattern, components value)
    if ps.size == vs.size then ps.zip vs else #[(pattern, value)]
  let here :=
    if stx.isOfKind ``Term.letIdDecl || stx.isOfKind ``Term.letPatDecl then
      let left := if stx.isOfKind ``Term.letIdDecl then stx[0][0] else stx[0]
      (pairs left stx[4]).flatMap fun (p, v) => (mine p).filter fun s =>
        all || (v.find? fun t => t.isIdent && own.contains (name t).getRoot && (name t).getRoot != name s).isSome
    else
      let (f, args) := called stx
      if f.isOfKind ``Term.fun && f[1].isOfKind ``Term.basicFun then
        let names := f[1][0].getArgs.flatMap bound
        if all then names.flatMap mine else (names.zip args).flatMap fun (p, v) => (pairs p v).flatMap fun (p, v) =>
          (mine p).filter fun s => !(v.isIdent && name v == name s)
      else #[]
  here ++ stx.getArgs.flatMap (rebound own all)

/-- The same for each definition that the message shows, with the line of the first such name. After it, every later `let` or
`fun` with the name of an argument counts, as the second one in `let c := a; let a := b; let b := c`. -/
def reboundIn (ctx : InputContext) (env : Environment) (first : Nat) (new : Std.HashMap Name ConstantInfo)
    (shown : Array (Name × Syntax)) : Array Json :=
  shown.filterMap fun (decl, stx) => do
    let value := stx[1][3]
    let equations := if value.isOfKind ``Command.declValEqns then (matched value).flatMap fun
      | (p, none) => patternNames p |>.map (·.getId.eraseMacroScopes)
      | _ => #[] else #[]
    let own := ((namesOf env new decl).filterMap id).map (·.toName) ++ equations.toList
    let place (s : Syntax) := (s.getPos?.getD 0).byteIdx
    let one ← (rebound own false value).toList.mergeSort (fun a b => place a ≤ place b) |>.head?
    let found := ((rebound own true value).toList.mergeSort fun a b => place a ≤ place b).filter (place one ≤ place ·)
    return json% { «in»: $(decl.toString), line: $((ctx.fileMap.toPosition (one.getPos?.getD 0)).line + 1 - first),
                   names: $((found.map (·.getId.eraseMacroScopes.toString)).eraseDups) }

/-- What only a second reading of the author's text tells about the definitions that the message shows. -/
def reread (ctx : InputContext) (env : Environment) (first : Nat) (new : Std.HashMap Name ConstantInfo) (r : Reading)
    (names : Array Name) (shown : Array (Name × Syntax)) : IO (Option Refusal × Array Refusal × Array Json) := do
  let some last := (shown.filterMap fun (decl, stx) =>
    if (blocks stx).isEmpty && (patternsOf stx).all (patternNames · |>.isEmpty) && !doubtful new r names decl stx && (ascribed stx).isEmpty &&
        !crossable env new r stx then none
    else stx.getTailPos?.map (·.byteIdx)).max? | return (none, #[], #[])
  let trees ← again ctx env last <| IO.userError ("the tool reads the author file a second time to check the " ++
    "names, patterns and tactic blocks in definitions, and this second reading failed. Report this to the tool owner")
  let (bad, doubts) ← repeated trees shown
  return (bad <|> (← chosen trees shown) <|> (← twofold ctx env first new r trees names shown) <|>
    (← disguised ctx first new r trees shown), doubts,
    ← crossed ctx env first new r trees shown)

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

/-- Does a text use the name `f` alone, so not as a field behind a dot? -/
partial def alone (f : Name) (stx : Syntax) : Bool :=
  if stx.isIdent then stx.getId.eraseMacroScopes.getRoot == f
  else if stx.isOfKind ``Term.proj || stx.isOfKind ``Term.pipeProj then
    stx.getArgs.toList.zipIdx.any fun (a, i) => i != 2 && alone f a
  else stx.getArgs.any (alone f)

/-- A field `Token.id` of a struct of the layout line. Its full name counts. Only below `Token`, or with `Token` opened, does
Lean read `id` as this field, and a reader would take it for the library's. -/
def misleadingField (env : Environment) (r : Reading) (field : Name) : Option Refusal := Id.run do
  let known (n : Name) := env.contains n || !(getAliases env n (skipProtected := false)).isEmpty ||
    (`CertiFFI :: r.opens).any fun o => env.contains (o ++ n)
  let (row, short) := (field.getPrefix, field.replacePrefix field.getPrefix .anonymous)
  if known field then
    return some ⟨0, s!"{field} is a name of the library, and a struct of your layout line declares it, too. " ++
      "Choose another name for the struct"⟩
  unless known short do return none
  for (name, stx) in r.decls do
    if !isTheorem stx && (r.opens.contains row || row.isPrefixOf name) && alone short stx then
      return some ⟨stx[1][1].getPos?.getD 0, s!"in {name}, the name {short} alone means the field {field}, which hides " ++
        s!"{short} of the library. Write t.{short} for the field, and put your definition outside of {row}"⟩
  return none

/-- A definition that the model uses and that hides a library name. The model itself may be called
like one, as many functions named max or min are, unless another model uses it. -/
def misleading (env : Environment) (new : Std.HashMap Name ConstantInfo) (r : Reading) (model : Name)
    (mine : Array ConstantInfo) : Option Refusal := Id.run do
  -- An author could write `def Row.structABI` below a record.
  let structs := r.stxs.any fun s => s[0] matches .atom _ "layout" && (leaves s).contains "struct"
  for ci in mine do
    unless ci matches .defnInfo _ && ci.name != model do continue
    if structs && new.contains (ci.name.getPrefix ++ `structABI) && (r.source? ci.name).isNone then
      if let some bad := misleadingField env r ci.name then return some bad
      continue
    if let some lib := hidden env new ci.name then
      if let some (_, stx) := r.source? ci.name then
        return some ⟨stx[1][1].getPos?.getD 0, s!"{ci.name} hides {lib} of the library, and the model " ++
          "uses it. A reader would take it for the library's. Choose another name"⟩
      return some ⟨0, s!"cannot find the declaration of {ci.name}"⟩
  return none

/-- The names of theorems of the author do not say what a value is, and the message does not show them. For
`theorem t : ∃ n : U, n = 5`, the value of `t.choose` stands in the theorem only. Lean can take a proof of the same
statement from another definition, so the names in the texts count too. -/
def leaning (r : Reading) (mine : Array ConstantInfo) (parts : NameSet) : Option Refusal := Id.run do
  for (name, stx) in r.decls do
    if isTheorem stx && mentions parts name then
      return some ⟨stx[1][1].getPos?.getD 0, "the text of the model or of the certify line contains the name " ++
        s!"{name}, and {name} is a theorem of this file. " ++
        "The pass message shows only definitions, so a reader could not see what the model takes from it. " ++
        "Use definitions only. If you mean something else with this name, rename the theorem"⟩
    -- Not in any text, but the compiled model has it.
    if mine.any (fun ci => ci.name == name && ci matches .thmInfo _) then
      return some ⟨stx[1][1].getPos?.getD 0, s!"the model uses the theorem {name}. The pass message shows only " ++
        "definitions, so a reader could not see what the model takes from it. Use definitions only"⟩
  return none

/-- Parameters that the value never mentions. `#2` is the second one, if it has no name. One that it mentions without effect, as in `x * 0`, is not found. -/
def unused (e : Expr) (i : Nat := 1) : List String := match e with
  | .lam n _ b bi =>
    if bi.isExplicit && !b.hasLooseBVar 0 then (authored n).getD s!"#{i}" :: unused b (i + 1)
    else unused b (if bi.isExplicit then i + 1 else i)
  | .mdata _ e => unused e i
  | _ => []

def spelling (stx : Syntax) : String :=
  ((stx.getSubstring? (withLeading := false) (withTrailing := false)).map (·.toString)).getD ""

/-- Names with a letter outside ASCII. A Greek ο looks like an o. Subscripts are fine. -/
def foreign (stx : Syntax) : List String := Id.run do
  let mut out := []
  for s in stx.topDown do
    let some name := if s.isIdent then some s.getId.eraseMacroScopes.toString
      else if s.isOfKind charLitKind || s.isOfKind strLitKind then (match s[0] with | .atom _ t => some t | _ => none) else none | continue
    for c in name.toList do
      if c.val > 127 && !(0x2080 ≤ c.val && c.val ≤ 0x209C) && !"«»✝".contains c then
        let code := (String.ofList (Nat.toDigits 16 c.toNat)).toUpper
        out := s!"`{name}` has the letter {c} (U+{"".pushn '0' (4 - code.length)}{code})" :: out
  return out.reverse.eraseDups

/-- What a reader has to check: the layout line if it declares the fields of a record, the certify line up to the
model, and every definition in `below`, in the words and the order of the file. -/
def shown (new : Std.HashMap Name ConstantInfo) (r : Reading) (c : Declared) (mine : Array ConstantInfo)
    (printed : Array (Name × String)) : Json := Id.run do
  let used : NameSet := mine.foldl (init := {}) fun s ci => match ci with
    | .defnInfo _ => ((r.source? ci.name).map fun d => s.insert d.1).getD s
    | _ => s
  let texts : Array Json := (r.decls.filter fun d => used.contains d.1).map fun (n, stx) =>
    -- A type has no print, because its text says it all.
    let type := (new[n]?.map (·.type.getForallBody.isSort)).getD false
    -- Row 67: a `where` helper has a print of its own, which the message does not show. It is named instead.
    let helpers := mine.filterMap fun ci => if ci.name != n && r.wrote n ci then some ci.name.toString else none
    json% { name: $(n.toString), written: $(stx[1][1][0].getId.toString), text: $(spelling stx),
            printed: $((printed.find? (·.1 == n)).map (·.2)), type: $type, helpers: $helpers }
  let (line?, layout?) := lines r c
  let line := line?.map spelling
  let letters := ((line?.map foreign).getD [] ++
    ((r.decls.filter fun d => used.contains d.1).toList.flatMap fun d => foreign d.2)).eraseDups
  let layout := layout?.map spelling
  return json% { layout: $(layout.getD ""), certify: $(line.getD ""), definitions: $texts, letters: $letters,
                 unused: $(((new[c.model]?.bind (·.value?)).map unused).getD []) }

/-- Inspect every model. `consts` are the constants of the compiled author file. -/
def inspect (ctx : InputContext) (start : Nat) (env : Environment) (r : Reading)
    (consts : Array (Name × ConstantInfo)) : IO Json := do
  let new := .ofList consts.toList
  -- Once more with the names that Lean declared, such as `Demo.f.g` for a local `f.g` of a definition `Demo`.
  for (name, _) in consts do
    let name := (privateToUserName? name).getD name
    if r.certs.any fun c => (c.symbol ++ `certified).isPrefixOf name then continue
    -- Lean also puts equations of generated definitions here, such as `Demo.f.value.eq_1`. No text of the author's
    -- file has them. Every definition and theorem of the author is in `decls`.
    let some (_, stx) := r.source? name | continue
    if let some why := reserved r name then
      return located ctx start ⟨stx[1][1].getPos?.getD ⟨start⟩, why⟩
  if let some bad := dotted r then return located ctx start bad
  let mut unsure := #[]
  let mut calls := #[]
  let mut again := #[]
  let mut parts := #[]
  let mut meaning := #[]
  for c in r.certs do
    let (mine, said) := below new r c
    let (misfits, kept, printed, facts) ← usualModel env new mine fun n => ((r.source? n).map (·.1)).getD n
    meaning := meaning.push facts
    let first := (ctx.fileMap.toPosition ⟨start⟩).line
    unsure := unsure ++ (misfits.filter (!·.sure)).map fun m =>
      let (at_, others) := pointed ctx r m
      let lines := ((ctx.fileMap.toPosition at_.pos).line :: others).map fun l => toString (l + 1 - first)
      s!"line {" or ".intercalate lines}: {m.why}"
    let patterns := wrapped r kept
    if let some bad := (misfits.find? (·.sure)).map (misplaced ctx start r) <|>
        (patterns.find? (·.sure)).map (·.refusal) then return located ctx start bad
    if let some bad ← typed ctx env patterns then return located ctx start bad
    let texts := written r mine said
    if let some bad := renamed env r texts then return located ctx start bad
    if let some bad := misleading env new r c.model mine <|> leaning r mine said then return located ctx start bad
    let names := meanings new r
    let (bad, doubts, here) ← reread ctx env first new r names texts
    if let some bad := bad <|> (lines r c).1.bind (twofoldLine ctx first r names c) then return located ctx start bad
    calls := calls ++ here
    again := again ++ reboundIn ctx env first new texts
    unsure := unsure ++ doubts.map fun d => s!"line {(ctx.fileMap.toPosition d.pos).line + 1 - first}: {d.why}"
    parts := parts.push (shown new r c mine printed)
  let names := r.certs.map fun c =>
    ((new[c.model]?.bind fun ci => ci.value?.map (parameters env new ci.type ·)).map (·.map (·.getD "_"))).getD []
  return (((text r).setObjVal! "shown" (toJson parts)).setObjVal! "parameters" (toJson names)
    |>.setObjVal! "unsure" (toJson unsure.toList.eraseDups)).setObjVal! "meaning" (toJson meaning)
    |>.setObjVal! "calls" (toJson calls.toList.eraseDups)
    |>.setObjVal! "rebound" (toJson again.toList.eraseDups)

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
      let element := match type with
        | "Nat" => mkConst ``Nat
        | "pair" => mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
        | _ => mkConst (certifyKinds ++ type.toName)
      list element <$> xs.mapM shapeTerm
    | "pair", [a, b] =>
      return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (← shapeTerm a) (← shapeTerm b)
    | name, xs => return mkAppN (mkConst (certifyKinds ++ name.toName)) (← xs.mapM shapeTerm).toArray
  | _ => throw "unexpected shape"

def fail (why : String) : IO α := throw <| .userError why

/-! ## Structs behind pointers: everything here is built from the request, never from the generated modules -/

def claimKinds : Name := `CertiFFI.Card.Entry.CallSafety.Claim

/-- A field of a declared struct. `type` is the word of the header, such as "U32". Offset and size count bytes. -/
structure FieldView where
  name : String
  type : String
  offset : Nat
  size : Nat
  count : Nat
  deriving BEq

/-- An argument that points to a struct. `name` is the name of the struct. -/
structure StructView where
  name : String
  size : Nat
  align : Nat
  fields : List FieldView
  reg : Nat
  null : Bool
  deriving BEq

structure StructHeader where
  structs : List StructView
  /-- Register and bits, in header order. -/
  numbers : List (Nat × Nat)
  bits : Nat
  result : Nat

def isStruct (interface : Json) : Bool :=
  match interface with
  | .arr items => items[0]? == some (.str "StructShape.mk")
  | _ => false

/-- Read a declared `StructShape`. `Claim.headerSound` checks places, alignment and registers later. -/
def structHeader (interface : Json) : Except String StructHeader := do
  let bad (what : String) := s!"{what}. Report this to the tool owner"
  let items (type : String) (j : Json) : Except String (List Json) := do
    match (← j.getArr?).toList with
    | .str "list" :: .str found :: rest =>
      if found == type then return rest else throw (bad s!"expected a list of {type}")
    | _ => throw (bad s!"expected a list of {type}")
  let [.str "StructShape.mk", structs, numbers, bits, result, .num 0] := (← interface.getArr?).toList
    | throw (bad "not a struct shape with frame 0")
  let sizes : List (String × Nat) :=
    [("U8", 1), ("I8", 1), ("U16", 2), ("I16", 2), ("U32", 4), ("I32", 4), ("U64", 8), ("I64", 8)]
  let structs ← (← items "StructArg" structs).mapM fun j => do
    let .arr #[.str "StructArg.mk", .str name, size, align, fields, reg, .bool null] := j
      | throw (bad "invalid struct argument")
    let fields ← (← items "StructField" fields).mapM fun j => do
      let .arr #[.str "StructField.mk", .str name, .str type, offset, size, count] := j
        | throw (bad "invalid struct field")
      let f : FieldView := { name, type, offset := ← offset.getNat?, size := ← size.getNat?, count := ← count.getNat? }
      unless sizes.contains (f.type, f.size) do throw (bad s!"field {f.name}: {f.type} does not have {f.size} bytes")
      return f
    if fields.isEmpty then throw (bad s!"struct {name} has no field")
    let s : StructView := { name, size := ← size.getNat?, align := ← align.getNat?, fields, reg := ← reg.getNat?, null }
    return s
  -- One name, one layout. Otherwise a reader could not tell which of the two an argument has.
  for a in structs do
    for b in structs do
      if a.name == b.name && a != { b with reg := a.reg, null := a.null } then
        throw (bad s!"two layouts for struct {a.name}")
  let numbers ← (← items "pair" numbers).mapM fun j => do
    let .arr #[.str "pair", reg, bits] := j | throw (bad "invalid number argument")
    return (← reg.getNat?, ← bits.getNat?)
  return { structs, numbers, bits := ← bits.getNat?, result := ← result.getNat? }

def listTerm (type : Expr) (items : List Expr) : Expr :=
  items.foldr (mkApp3 (mkConst ``List.cons [0]) type) (mkApp (mkConst ``List.nil [0]) type)

/-- The fields as `List Claim.Part`. -/
def partsTerm (fields : List FieldView) : Expr :=
  listTerm (mkConst (claimKinds ++ `Part)) <| fields.map fun f =>
    mkApp3 (mkConst (claimKinds ++ `Part.mk)) (mkRawNatLit f.offset) (mkRawNatLit f.size) (mkRawNatLit f.count)

/-- The struct arguments as `List Claim.Block`. -/
def blocksTerm (structs : List StructView) : Expr :=
  listTerm (mkConst (claimKinds ++ `Block)) <| structs.map fun b =>
    mkAppN (mkConst (claimKinds ++ `Block.mk)) #[mkRawNatLit b.reg, mkRawNatLit b.size, mkRawNatLit b.align,
      partsTerm b.fields, mkConst (if b.null then ``true else ``false)]

/-- The function `fn` as `Claim.Code`, at the address of the request. `sameCode` compared its listing with the program file. -/
def codeTerm (fn : Name) (address : Nat) : Expr :=
  mkApp3 (mkConst (claimKinds ++ `Code.mk)) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit address))
    (mkConst (fn ++ `listing)) (mkConst (fn ++ `width))

/-- What `satisfiable` of `Gen.Witnesses` has to prove. A generator that wrote this statement could shorten the list of
structs, so it is written here. -/
def satisfiableClaim (fn : Name) (address : Nat) (interface : Json) : Except String Expr := do
  let header ← structHeader interface
  return mkApp2 (mkConst (claimKinds ++ `ReadsBlocks.Satisfiable)) (codeTerm fn address) (blocksTerm header.structs)

/-- What the layout line made of each struct, against the shape. The type `Contents` does not depend on the offsets, so
the projections alone would not show a wrong one: `parts` and `structABI` are compared as well. -/
def checkStructs (env : Kernel.Environment) (interface : Json) : IO Unit := do
  let header ← IO.ofExcept (structHeader interface)
  let nat := mkConst ``Nat
  let string := mkConst ``String
  let prod (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
  let pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
  let same (name : Name) (type expected : Expr) (why : String) : IO Unit := do
    let value := mkApp2 (mkConst ``Eq.refl [1]) type expected
    let type := mkApp3 (mkConst ``Eq [1]) type (mkConst name) expected
    match env.addDeclCore 0 0 (.thmDecl { name := `PageOneProjection ++ name, levelParams := [], type, value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"{name} is not {why}. Report this to the tool owner"
  for s in header.structs do
    let row := s.name.toName
    let parts := partsTerm s.fields
    same (row ++ `parts) (mkApp (mkConst ``List [0]) (mkConst (claimKinds ++ `Part))) parts
      s!"the list of places of the declared struct {s.name}"
    let field := mkConst (certifyKinds ++ `StructField)
    let fields := listTerm field <| s.fields.map fun f => mkAppN (mkConst (certifyKinds ++ `StructField.mk))
      #[mkStrLit f.name, mkStrLit f.type, mkRawNatLit f.offset, mkRawNatLit f.size, mkRawNatLit f.count]
    let all := mkApp (mkConst ``List [0]) field
    same (row ++ `structABI) (prod string (prod nat (prod nat all)))
      (pair string (prod nat (prod nat all)) (mkStrLit s.name)
        (pair nat (prod nat all) (mkRawNatLit s.size) (pair nat all (mkRawNatLit s.align) fields)))
      s!"the declared layout of struct {s.name}"
    let dom := mkApp (mkConst (claimKinds ++ `Contents)) parts
    let mut rest := mkBVar 0
    for f in s.fields do
      let word := mkApp (mkConst ``BitVec) (mkRawNatLit (f.size * 8))
      let vector := Expr.proj ``Prod 0 rest
      -- A plain field is element 0 of a vector with one element. An array field is the vector itself.
      let (type, value) := if f.count == 1 then
          (word, mkApp4 (mkConst ``Vector.get [0]) word (mkRawNatLit 1) vector
            (mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 1) (mkRawNatLit 0)
              (mkApp (mkConst ``Nat.zero_lt_succ) (mkRawNatLit 0))))
        else (mkApp2 (mkConst ``Vector [0]) word (mkRawNatLit f.count), vector)
      same (row ++ f.name.toName) (mkForall `x .default dom type) (mkLambda `x .default dom value)
        s!"the field of struct {s.name} at offset {f.offset}"
      rest := Expr.proj ``Prod 1 rest

/-- Independently reconstruct both sets of projections in header order. Names and
widths alone would miss a transposition between fields of the same type. -/
def checkProjections (env : Kernel.Environment) (fn : Name) (shape : Json) : IO Unit := do
  if isStruct shape then
    checkStructs env shape
    return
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

/-- `Token` abbreviates a product, so the kernel takes two structs with equal field sizes for one type. Here it reads the
model again with every struct of the header as an unknown type, and only the declared fields as functions on it. A model
that takes one struct for another, or a place without the name of a field, has no type then. -/
def checkStructModel (library : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (model : Name)
    (interface : Json) : IO Unit := do
  let header ← IO.ofExcept (structHeader interface)
  let word (n : Nat) := mkApp (mkConst ``BitVec) (mkRawNatLit n)
  let mut names : Std.HashMap Name ConstantInfo := {}
  for s in header.structs do
    let row := s.name.toName
    let unknown (name : Name) (type : Expr) := ConstantInfo.axiomInfo { name, levelParams := [], type, isUnsafe := false }
    names := names.insert row (unknown row (mkSort 1))
    for f in s.fields do
      let one := word (f.size * 8)
      let type := if f.count == 1 then one else mkApp2 (mkConst ``Vector [0]) one (mkRawNatLit f.count)
      names := names.insert (row ++ f.name.toName) (unknown (row ++ f.name.toName) (mkForall `x .default (mkConst row) type))
  -- What the model uses, without looking below a struct or a declared field.
  let mut used := names
  let mut todo := [model]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if used.contains n then continue
    let some ci := new[n]? | continue
    used := used.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  let why := s!"the model {model} does not use the structs as the certify line declares them. Each argument needs the struct " ++
    "that the certify line names for it, and a field is read by its name, for example t.len"
  let env ← match ← (library.replay used).toBaseIO with
    | .ok env => pure env
    | .error e => fail s!"{why} ({e})"
  let types := (header.structs.map fun s =>
    let row := mkConst s.name.toName
    if s.null then mkApp (mkConst ``Option [0]) row else row) ++ header.numbers.map fun (_, bits) => word bits
  let type := types.foldr (mkForall `x .default) (word header.bits)
  let again : DefinitionVal :=
    { name := `PageOneModel, levelParams := [], type, value := mkConst model, hints := .opaque, safety := .safe }
  match env.addDeclCore 0 0 (.defnDecl again) none with
  | .ok _ => pure ()
  | .error _ => fail why

/-- What the caller says about the widths, which some shapes do not contain. The kernel compares them. -/
structure Widths where
  form : String
  sizes : List Nat
  bits : Nat
  keys : List Nat

/-- What the runner asks for one certify line. -/
structure Request where
  symbol : Name
  model : Name
  interface : Json
  shape : Expr
  cases : List Name
  /-- Address and instruction words from the second ELF reader. `none` only if the request says "not compared". -/
  code : Option (Nat × List Nat)
  /-- For a scalar function: bits of the arguments, bits of the result, functions that it reaches. -/
  scalar : Option (List Nat × Nat × List Name)
  /-- For a function with arrays, tables or a value loop. -/
  widths : Option Widths
  /-- For a caller with an array (form "calls"): the functions that it reaches, from the call graph of the program
  file. A scalar function has them in `scalar`. -/
  reaches : List Name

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
    let reaches ← match j.getObjVal? "reaches" with
      | .error _ => pure []
      | .ok c => do pure ((← (← c.getArr?).mapM (·.getStr?)).toList.map String.toName)
    return { symbol := (← j.getObjValAs? String "symbol").toName
             model := (← j.getObjValAs? String "model").toName
             interface, shape := ← shapeTerm interface
             cases := (← cases.toList.mapM (·.getStr?)).map String.toName, code, scalar, reaches
             widths := ← match j.getObjVal? "widths" with
               | .error _ => pure none
               | .ok c => do
                 let [form, sizes, bits, keys] := (← c.getArr?).toList | throw "invalid widths entry"
                 let numbers (x : Json) := do (← x.getArr?).toList.mapM (·.getNat?)
                 pure (some ⟨← form.getStr?, ← numbers sizes, ← bits.getNat?, ← numbers keys⟩) }
  if out.isEmpty then throw "no certificate requested"
  unless (out.map (·.symbol)).eraseDups.length == out.length do throw "a symbol is requested twice"
  return out

/-- What must hold for the condition of an interrupted result that names its access plan (`premise`, as a function of the environment):
if the instructions of these functions lie in memory at their addresses, it is true. Otherwise the result would say nothing. The statement is written here. Only functions of the request can occur. Where the request holds the code,
`sameCode` compared the same listing with the program file. `uses` are the hypotheses of the generated proof. They only
select the functions and their order. -/
def planStatement (ns layout : Name) (asked : List Request) (uses : Expr) (premise : Expr) : Expr :=
  let nat := mkConst ``Nat
  let env := mkConst `CertiFFI.Card.Walk.Region.Env
  let E := mkFVar ⟨`PageOnePlan.E⟩
  let inMemory (r : Request) : Expr :=
    let listing := mkConst (ns ++ layout ++ r.symbol ++ `listing)
    let text (field : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ field)) listing
    let base := mkApp (mkConst (ns ++ `Image ++ Name.mkSimple s!"{r.symbol}PC")) (mkConst (ns ++ `image))
    mkForall `i .default nat <|
      mkForall `h .default (mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (mkBVar 0) (text `count)) <|
        mkApp3 (mkConst `CertiFFI.Card.Walk.Region.Env.code) E
          (mkApp3 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.pc) base listing (mkBVar 1))
          (mkApp (text `words) (mkBVar 1))
  let rec functions : Expr → List Request
    | .forallE _ ty b _ =>
      (asked.find? fun r => (ty.find? (·.isConstOf (ns ++ layout ++ r.symbol ++ `listing))).isSome).toList ++ functions b
    | _ => []
  let body := (functions uses).foldr (fun r rest => mkForall `h .default (inMemory r) rest) (premise.instantiate1 E)
  mkForall `E .default env (body.abstract #[E])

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

def listShape (items : Json) : Except String (List Json) := do
  return ((← items.getArr?).extract 2 (← items.getArr?).size).toList

/-- What a declared shape names: registers with an argument, with a length or an end, with the result, and the
bits of numbers and elements. The definitions in `Claim.lean` say nothing useful about a register above x30, a
number without bits, or two arguments in one register. -/
structure Named where
  arguments : List Nat := []
  bounds : List Nat := []
  results : List Nat := []
  bits : List Nat := []

def Named.join (a b : Named) : Named :=
  ⟨a.arguments ++ b.arguments, a.bounds ++ b.bounds, a.results ++ b.results, a.bits ++ b.bits⟩

partial def named (shape : Json) : Except String Named := do
  let all (xs : List Json) := do return (← xs.mapM named).foldl Named.join {}
  let nat (x : Json) := x.getNat?
  match (← shape.getArr?).toList with
  | [.str "BoundShape.mk", _, input, bound, result, _] =>
    let bounds ← match bound with
      | .arr #[.str "some", b] => pure [← nat b]
      | _ => pure []
    return { arguments := [← nat input], bounds, results := [← nat result] }
  | [.str "WordArrayShape.mk", input, bound, more, result, _] =>
    return { arguments := (← nat input) :: (← (← listShape more).mapM nat), bounds := [← nat bound]
             results := [← nat result] }
  | [.str "MultiShape.mk", inputs, result, _] =>
    return { arguments := ← (← listShape inputs).mapM nat, results := [← nat result] }
  | .str "RecordShape.mk" :: input :: bound :: key :: result :: _ =>
    return { arguments := [← nat input, ← nat key], bounds := [← nat bound], results := [← nat result] }
  | [.str "ValueShape.mk", args, result, _] =>
    return (← all (← listShape args)).join { results := [← nat result] }
  | .str "StructShape.mk" :: _ =>
    let header ← structHeader shape
    return { arguments := header.structs.map (·.reg) ++ header.numbers.map (·.1), results := [header.result]
             bits := header.bits :: header.numbers.map (·.2) }
  | [.str "WriteShape.mk", args, result, _, _] | [.str "MapShape.mk", args, result, _, _]
  | [.str "ExitShape.mk", args, result, _] => return (← all (← listShape args)).join (← named result)
  | [.str "Arg.scalar", bits, r] => return { arguments := [← nat r], bits := [← nat bits] }
  | [.str "Arg.ro", bits, r, bound] | [.str "Arg.wo", bits, r, bound] | [.str "Arg.rw", bits, r, bound] =>
    return (← named bound).join { arguments := [← nat r], bits := [← nat bits] }
  | [.str "ExitArg.scalar", r] => return { arguments := [← nat r] }
  | [.str "ExitArg.array", r, bound] => return (← named bound).join { arguments := [← nat r] }
  | [.str "Bound.length", r] | [.str "Bound.endAt", r] | [.str "ExitBound.length", r]
  | [.str "ExitBound.endAt", r] => return { bounds := [← nat r] }
  | [.str "Bound.fixed", _] | [.str "ExitBound.sameLength", _] | [.str "Result.void"] => return {}
  | [.str "Result.ptr", _, r] | [.str "ExitResult.value", r] | [.str "ExitResult.pointer", _, r]
  | [.str "ExitResult.pointerOrNull", _, r] => return { results := [← nat r] }
  | _ => throw "a shape with an unknown part. Report this to the tool owner"

/-- Input registers, result register, frame and type of a declared scalar shape. -/
def scalarShape (interface : Json) : Except String (List Nat × Nat × Nat × Expr) := do
  match (← interface.getArr?).toList with
  | [.str "BoundShape.mk", .bool false, input, .arr #[.str "none"], result, frame] =>
    return ([← input.getNat?], ← result.getNat?, ← frame.getNat?,
      mkApp (mkConst (certifyKinds ++ `BoundShape)) (mkConst ``false))
  | [.str "MultiShape.mk", inputs, result, frame] =>
    let inputs ← ((← inputs.getArr?).extract 2 (← inputs.getArr?).size).mapM (·.getNat?)
    return (inputs.toList, ← result.getNat?, ← frame.getNat?, mkConst (certifyKinds ++ `MultiShape))
  | _ => throw "not a scalar shape"

/-- Is this the declared shape of a scalar function? Read from the shape, not from what the caller says. -/
def isScalar (interface : Json) : Bool :=
  match interface with
  | .arr #[.str "BoundShape.mk", _, _, .arr #[.str "none"], _, _] => true
  | .arr items => items[0]? == some (.str "MultiShape.mk")
  | _ => false

/-- See `Named`. The runner refuses all of this at the `certify` line. This is a second look at the request. -/
def checkNamed (r : Request) : IO Unit := do
  let n ← IO.ofExcept (named r.interface)
  let own := "Report this to the tool owner"
  unless (n.arguments ++ n.bounds ++ n.results).all (· < 31) do fail s!"{r.symbol}: a register above x30. {own}"
  -- Two arrays may share a length. An argument has a register of its own.
  let used := n.arguments ++ n.bounds.eraseDups
  unless used.eraseDups.length == used.length do fail s!"{r.symbol}: two arguments in one register. {own}"
  let scalar := (r.scalar.map fun (bits, result, _) => result :: bits).getD []
  let (sizes, bits) := (r.widths.map fun w => (w.sizes, w.bits :: w.keys)).getD ([], [])
  unless (n.bits ++ scalar ++ bits).all [8, 16, 32, 64].contains && sizes.all [1, 2, 4, 8].contains do
    fail s!"{r.symbol}: a number or an element of an unknown size. {own}"

/-- The code of one requested function: the address that the second ELF reader found, and the listing of the
generated image (`sameCode` compares the two). Every code that a claim says is loaded comes from here, its own and
those of the functions that it reaches. `E.Safe.low` puts every instruction of loaded code below 2^55, so code above
would make `Claim.Called` false and the claim empty. Also returns where the code begins and ends. -/
def checkedCode (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (symbol : Name) :
    IO (Expr × Nat × Nat) := do
  let claim : Name := `CertiFFI.Card.Entry.CallSafety.Claim
  let some (address, words) := (asked.find? (·.symbol == symbol)).bind (·.code)
    | fail s!"the code of {symbol} was not compared with the program file. Report this to the tool owner"
  unless address % 4 == 0 && !words.isEmpty && decide (address + 4 * words.length ≤ 2^55) do
    fail (s!"the code of {symbol} at {address} does not lie aligned below 2^55, so no machine can load it. " ++
      "Report this to the tool owner")
  let fn := ns ++ layout ++ symbol
  let pc := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit address)
  let made := mkApp3 (mkConst (claim ++ `Code.mk)) pc (mkConst (fn ++ `listing)) (mkConst (fn ++ `width))
  let bool := mkConst ``Bool
  let yes := mkConst ``true
  -- Also for the functions that it reaches: they need not be of the same form.
  let type := mkApp3 (mkConst ``Eq [1]) bool (mkApp (mkConst (claim ++ `Code.aligned)) made) yes
  let value := mkApp2 (mkConst ``Eq.refl [1]) bool yes
  unless (env.addDeclCore 0 0 (.thmDecl { name := `PageOneClaim, levelParams := [], type, value }) none).toBool do
    fail s!"{symbol}: the generated code states another alignment than its instructions need. Report this to the tool owner"
  return (made, address, address + 4 * words.length)

/-- The codes for `Claim.Called`: that of `symbol` and the list of those that it `reaches`. The runner takes
`reaches` from the call graph of the program file. Each code is checked by `checkedCode`, and no two overlap:
`CodeDet` allows one word at one address, so a second code at the caller's address would make the claim empty. -/
def loadedCodes (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (symbol : Name)
    (reaches : List Name) : IO (Expr × Expr) := do
  let claim : Name := `CertiFFI.Card.Entry.CallSafety.Claim
  unless (symbol :: reaches).eraseDups.length == reaches.length + 1 do
    fail s!"{symbol}: a function is listed twice among the code that is loaded. Report this to the tool owner"
  let mut seen : List (Name × Nat × Nat) := []
  let mut codes : Array Expr := #[]
  for n in symbol :: reaches do
    let (made, start, stop) ← checkedCode env ns layout asked n
    for (other, a, b) in seen do
      unless decide (stop ≤ a) || decide (b ≤ start) do
        fail (s!"the code of {n} and of {other} overlap in the program file, so no machine can load both. " ++
          "Report this to the tool owner")
    seen := (n, start, stop) :: seen
    codes := codes.push made
  let codeType := mkConst (claim ++ `Code)
  let others := codes.toList.tail.foldr (mkApp3 (mkConst ``List.cons [0]) codeType)
    (mkApp (mkConst ``List.nil [0]) codeType)
  return (codes[0]!, others)

/-- The message when no `kept` up to 18 fits. `Claim.Kept` has no bound of its own. -/
def keptMessage (symbol : Name) (what : String) : String :=
  s!"the generated claim of {symbol} {what} with x0 to x18 as its first kept register. A claim that does not keep " ++
    "x18 to x30 is refused. Report this to the tool owner"

/-- Put the call of the example `name` of `r` into `claim`: what `claim` says of this call, and whether each array of the call has
an element. `none` if the example does not meet every condition of `claim`. The text of the example is the generator's, and it could
leave a condition out or say less than the certificate. So take only the state and the proofs that it gives to `certified`, and let the
kernel give the same to `claim`. -/
def exampleCall (env : Kernel.Environment) (ns : Name) (r : Request) (certified : Name) (claim : Expr) (name : Name) :
    Option (Expr × Bool) := do
  let example_ := ns ++ `Concrete ++ r.symbol ++ name
  let mut e := mkConst (example_ ++ `witnessed)
  -- `witnessed` is `concrete_run certified`, and that uses `certified.2 plan machine start ...`.
  for n in [example_ ++ `witnessed, example_ ++ `concrete_run] do
    if e.getAppFn.isConstOf n then
      let some (.thmInfo proof) := env.find? n | none
      e := proof.value.beta e.getAppArgs
  let use ← e.find? fun x => x.isAppOf ``And.right && !x.hasLooseBVars && x.getAppArgs[2]? == some (mkConst certified)
  let given := use.getAppArgs.extract 3 use.getAppNumArgs
  let lean := Environment.ofKernelEnv env
  let whnf (e : Expr) := (Kernel.whnf lean {} e).toOption.getD e
  let some_ (e : Expr) := let e := whnf e
    e.isAppOf ``List.cons || e.isAppOf ``Nat.succ || match e with | .lit (.natVal n) => n != 0 | _ => false
  let mut elements := true
  let mut rest := claim
  for x in given do
    let .forallE _ type body _ := whnf rest | none
    let type := whnf type
    if type.isAppOf ``List then elements := elements && some_ x
    if let .const kind _ := type then
      -- The arguments of a function that writes: first a list or the number of elements.
      if kind.getString! == "Request" then elements := elements && some_ (.proj kind 0 x)
    rest := body.instantiate1 x
  if (whnf rest).isForall then none  -- a condition without a proof
  if (env.addDeclCore 0 0 (.thmDecl { name := `PageOneExample, levelParams := [], type := mkForall `h .default claim rest
                                      value := mkLambda `h .default claim (mkAppN (mkBVar 0) given) }) none).toBool then
    return (rest, elements)
  none

/-! ## A limit on the number of instructions

Every claim ends in `Claim.Returns` with a step count, or in `Claim.Stops` without one. `bound` finds numbers `a` and `b` with `count ≤ a + b * n`, where
`n` is the number of elements. `make` writes `Claim.Always` under the conditions of the claim, and the proof. The kernel
checks it. So a mistake here can lose a limit, but it can't show a wrong one. The instances of the library are not
loaded in this program, so every argument is written out. -/
namespace Limits
open Lean.Meta

def claims : Name := `CertiFFI.Card.Entry.CallSafety.Claim
def known (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst (claims ++ `Limit ++ n)) args
def lit := mkRawNatLit

/-- `proof` shows `count ≤ a + b * n`. -/
structure Found where
  count : Expr
  a : Nat
  b : Nat
  proof : Expr

structure Context where
  /-- The number of elements, or 0 for a function without any. -/
  n : Expr
  /-- Without elements, the limit of a definition holds for all its arguments. Branches meet again, so the same
  definition comes often. -/
  seen : Option (IO.Ref (Std.HashMap Name Found)) := none
  /-- Conditions of the claim: a list, and a proof that it has `n` elements. -/
  lengths : Array (Expr × Expr) := #[]

def natural? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal k))) _ => some k
  | _ => none

partial def number (e : Expr) : MetaM Nat := do
  let e := e.consumeMData
  if let some k := natural? e then return k
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) => return (← number x) + (← number y)
  | _ => throwError "not a number: {e}"

/-- `x ≤ y` for numbers that the kernel computes. -/
def least (x y : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) x y (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- `a + b * n` -/
def line (a b : Nat) (n : Expr) : Expr := mkNatAdd (lit a) (mkNatMul (lit b) n)

def Found.raise (f : Found) (n : Expr) (a b : Nat) : Expr :=
  if f.a == a && f.b == b then f.proof else
    known `more #[f.count, lit f.a, lit f.b, lit a, lit b, n, f.proof, least (lit f.a) (lit a), least (lit f.b) (lit b)]

/-- One step closer to a form that `bound` knows. -/
def open? (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  return (← delta? e).map (·.headBeta)

def same (x y : Expr) : MetaM Bool := do
  return (Kernel.isDefEq (← getEnv) (← getLCtx) x y).toOption.getD false

def refl (x : Expr) : Expr := mkApp (mkConst ``Nat.le_refl) x
def trans (x y z p q : Expr) : Expr := mkAppN (mkConst ``Nat.le_trans) #[x, y, z, p, q]
def size (type xs : Expr) : Expr := mkApp2 (mkConst ``List.length [0]) type xs

/-- A proof of `count ≤ n` for a number of elements or visits. -/
partial def visited (c : Context) (count : Expr) (fuel : Nat := 40) : MetaM Expr := do
  if fuel == 0 then throwError "the number of visits is too deep"
  match count.consumeMData.getAppFnArgs with
  | (``Min.min, #[_, _, m, k]) => return trans count m c.n (known `atLeft #[m, k]) (← visited c m (fuel - 1))
  | (`CertiFFI.Card.Entry.CallSafety.Loop.visits, #[type, hit, xs]) =>
    return trans count (size type xs) c.n (known `visits #[type, hit, xs]) (← visited c (size type xs) (fuel - 1))
  | (``List.length, #[_, xs]) =>
    if let (``List.zip, #[t, u, ys, zs]) := xs.consumeMData.getAppFnArgs then
      return trans count (size t ys) c.n (known `zipped #[t, u, ys, zs]) (← visited c (size t ys) (fuel - 1))
    if ← same count c.n then return refl c.n
    for (xs, h) in c.lengths do
      if ← same count xs then return mkApp3 (mkConst ``Nat.le_of_eq) xs c.n h
    throwError "the number of visits {count} is not known to be at most {c.n}"
  | _ =>
    if ← same count c.n then return refl c.n
    let some count' ← open? count | throwError "the number of visits {count} is not known to be at most {c.n}"
    visited c count' (fuel - 1)

/-- `place ≤ length` for the place of the first hit. The kernel compares the length with the list's. -/
partial def inside (place : Expr) (fuel : Nat := 20) : MetaM Expr := do
  match place.consumeMData.getAppFnArgs with
  | (``List.findIdx, #[type, p, xs]) =>
    if let (``List.zip, #[t, u, ys, zs]) := xs.consumeMData.getAppFnArgs then return known `foundZipped #[t, u, p, ys, zs]
    return known `found #[type, p, xs]
  | _ =>
    let some place' ← open? place | throwError "nothing is known about the place {place}"
    if fuel == 0 then throwError "the place is too deep"
    inside place' (fuel - 1)

/-- No argument is a function. -/
def plain : Expr → Bool
  | .forallE _ t b _ => !t.isForall && plain b
  | _ => true

mutual
partial def bound (c : Context) (e : Expr) (fuel : Nat := 5000) : MetaM Found := do
  let e := e.consumeMData
  if fuel == 0 then throwError "the step count is too deep"
  if let some k := natural? e then return ⟨e, k, 0, known `number #[lit k, c.n]⟩
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, x, y]) =>
    let f ← bound c x (fuel - 1)
    let g ← bound c y (fuel - 1)
    return ⟨e, f.a + g.a, f.b + g.b, known `add #[x, y, lit f.a, lit f.b, lit g.a, lit g.b, c.n, f.proof, g.proof]⟩
  | (``ite, #[_, p, inst, x, y]) =>
    let f ← bound c x (fuel - 1)
    let g ← bound c y (fuel - 1)
    let (a, b) := (max f.a g.a, max f.b g.b)
    return ⟨e, a, b, known `branch #[p, inst, x, y, line a b c.n, f.raise c.n a b, g.raise c.n a b]⟩
  | (``Option.rec, #[type, _, none_, some_, x]) =>
    let f ← bound c none_ (fuel - 1)
    withLocalDeclD `x type fun v => do
      let g ← bound c (some_.beta #[v]) (fuel - 1)
      let (a, b) := (max f.a g.a, max f.b g.b)
      return ⟨e, a, b, known `option #[type, none_, some_, line a b c.n, f.raise c.n a b,
        ← mkLambdaFVars #[v] (g.raise c.n a b), x]⟩
  | (`CertiFFI.Card.Entry.CallSafety.Loop.returnCost, #[skip, enter, d, final, m]) =>
    let (back, p) ← every c d (fuel - 1)
    let (last, q) ← every c final (fuel - 1)
    let a := max (← number skip) ((← number enter) + last - back)
    return ⟨e, a, back, known `loop #[skip, enter, lit last, lit a, lit back, m, c.n, d, final, ← visited c m, p, q,
      least skip (lit a), least (mkNatAdd enter (lit last)) (mkNatAdd (lit a) (lit back))]⟩
  | (`CertiFFI.Card.Entry.CallSafety.Exit.steps, #[skip, enter, back, hit, last, m, j]) =>
    let b ← number back
    let a := max (← number skip) ((← number enter) + max (← number hit) (← number last) - b)
    let fits := mkNatAdd (lit a) back
    return ⟨e, a, b, known `search #[skip, enter, back, hit, last, lit a, m, c.n, j, ← visited c m, least skip (lit a),
      least (mkNatAdd enter hit) fits, least (mkNatAdd enter last) fits]⟩
  | (`CertiFFI.Card.Entry.CallSafety.Exit.headSteps, #[enter, back, hit, last, m, j]) =>
    let b ← number back
    let i ← number enter
    let a := max (i + (← number last)) (i + (← number hit) - b)
    return ⟨e, a, b, known `headed #[enter, back, hit, last, lit a, m, c.n, j, ← visited c m, ← inside j,
      least (mkNatAdd enter hit) (mkNatAdd (lit a) back), least (mkNatAdd enter last) (lit a)]⟩
  | (name, args) =>
    -- Each definition once, for all arguments. Not for the helper of a `match`: its branches are arguments.
    if let (some seen, some info) := (c.seen, (← getEnv).find? name) then
      if !args.isEmpty && info.type.getNumHeadForalls == args.size && plain info.type then
        if let some f := (← seen.get)[name]? then return { f with count := e, proof := mkAppN f.proof args }
        let f ← forallTelescope info.type fun xs _ => do
          let some body ← open? (mkAppN e.getAppFn xs) | throwError "no limit is known for {name}"
          let f ← bound c body (fuel - 1)
          return { f with proof := ← mkLambdaFVars xs f.proof }
        seen.modify (·.insert name f)
        return { f with count := e, proof := mkAppN f.proof args }
    let some e' ← open? e | throwError "no limit is known for this step count: {e}"
    return { ← bound c e' (fuel - 1) with count := e }

/-- The largest value of a cost that may depend on the visit. -/
partial def every (c : Context) (d : Expr) (fuel : Nat) : MetaM (Nat × Expr) :=
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let f ← bound c (d.beta #[i]) fuel
    unless f.b == 0 do throwError "the cost of one visit depends on the number of elements"
    return (f.a, ← mkLambdaFVars #[i] (known `flat #[f.count, lit f.a, c.n, f.proof]))
end

/-- Through the conditions of the claim, down to `Returns` or `Stops`. `use` gets the conditions, the parts of that and
its proof. -/
partial def under {α : Type} (claim proof : Expr) (use : Array Expr → Array Expr → Expr → MetaM α)
    (xs : Array Expr := #[]) : MetaM α := do
  let claim := claim.consumeMData.headBeta
  if claim.isAppOfArity (claims ++ `Returns) 6 || claim.isAppOfArity (claims ++ `Stops) 5 then return ← use xs claim.getAppArgs proof
  if let .forallE x t b bi := claim then
    return ← withLocalDecl x bi t fun v => under (b.instantiate1 v) (mkApp proof v).headBeta use (xs.push v)
  let some claim' ← open? claim | throwError "the claim ends neither in Returns nor in Stops"
  under claim' proof use xs

/-- The number of elements: the first number, or the length of the first list, among the conditions. -/
def elements (xs : Array Expr) : MetaM (Option Expr) := do
  for x in xs do
    let type ← inferType x
    let type := (Kernel.whnf (← getEnv) (← getLCtx) type).toOption.getD type
    if type.isConstOf ``Nat then return x
    if type.isAppOfArity ``List 1 then return size type.appArg! x
  return none

structure Limit where
  a : Nat
  b : Nat
  type : Expr
  proof : Expr

/-- The limit for a claim whose conditions are `xs`: the two numbers, the statement about the number of instructions, and
its proof. `a` and `b` may be named instead, for the tests: then the proof is still the one for the limit that was found,
so the kernel must refuse a lower one. -/
def fitting (xs parts : Array Expr) (named : Option (Nat × Nat) := none) : MetaM (Nat × Nat × Expr × Expr) := do
  let #[_, _, _, _, steps, _] := parts | throwError "decreases"
  let n ← elements xs
  let seen ← if n.isNone then some <$> IO.mkRef {} else pure none
  let n := n.getD (lit 0)
  let mut lengths := #[]
  for x in xs do
    let type ← inferType x
    if let some (_, l, m) := type.eq? then if m == n then lengths := lengths.push (l, x)
    if type.isAppOfArity (claims ++ `Readable) 6 then
      let h := mkApp (mkAppN (mkConst (claims ++ `Readable.count)) type.getAppArgs) x
      if let some (_, l, m) := (← inferType h).eq? then if m == n then lengths := lengths.push (l, h)
  let f ← bound { n, seen, lengths } steps
  let (a, b) := named.getD (f.a, f.b)
  let (goal, le) := if f.b == 0 then (lit a, known `flat #[steps, lit f.a, n, f.proof]) else (line a b n, f.proof)
  return (a, b, .lam `steps (mkConst ``Nat) (mkNatLE (.bvar 0) goal) .default, le)

/-- `Always` with the limit, for a claim and its proof. -/
def make (claim proof : Expr) (named : Option (Nat × Nat) := none) : MetaM Limit :=
  under claim proof fun xs parts returns => do
    let (a, b, fits, le) ← fitting xs parts named
    let #[plan, E, s, scope, steps, done] := parts | throwError "decreases"
    let shown := mkAppN (mkConst (claims ++ `Returns.always)) #[plan, E, s, scope, steps, fits, done, returns, le]
    return ⟨a, b, ← mkForallFVars xs (mkAppN (mkConst (claims ++ `Always)) #[plan, E, s, scope, fits, done]),
      ← mkLambdaFVars xs shown⟩

/-- `Always` without a limit. -/
def unlimited (claim proof : Expr) : MetaM Limit :=
  under claim proof fun xs parts ends => do
    let fits := .lam `steps (mkConst ``Nat) (mkConst ``True) .default
    let (done, shown) := if parts.size == 6
      then (parts[5]!, mkAppN (mkConst (claims ++ `Returns.always))
        #[parts[0]!, parts[1]!, parts[2]!, parts[3]!, parts[4]!, fits, parts[5]!, ends, mkConst ``True.intro])
      else (parts[4]!, mkAppN (mkConst (claims ++ `Stops.always)) #[parts[0]!, parts[1]!, parts[2]!, parts[3]!, parts[4]!, ends])
    return ⟨0, 0, ← mkForallFVars xs (mkAppN (mkConst (claims ++ `Always)) (parts[:4].toArray ++ #[fits, done])),
      ← mkLambdaFVars xs shown⟩

/-- A condition of a claim for `cleared E`, from the same condition `h` for `E`. The kernel checks it. A condition that is
not listed must not depend on the difference. -/
def carried (E h : Expr) : MetaM Expr := do
  let type ← inferType h
  if !type.containsFVar E.fvarId! then return h
  let plans := `CertiFFI.Card.Entry.CallSafety.RetryPlan
  let memory := claims ++ `Memory
  -- The stack is asked for only if the function uses some.
  if let .forallE _ _ b _ := type then
    if b.isAppOfArity (memory ++ `StackGiven) 3 && !b.hasLooseBVars then
      return mkAppN (mkConst (memory ++ `stack_cleared)) #[b.getArg! 1, b.getArg! 2, b.getArg! 0, h]
  -- The theorem, and where its implicit arguments stand in the condition.
  let found : Option (Name × List Nat) := match type.getAppFn.constName? with
    | some `CertiFFI.Card.Entry.CallSafety.Claim.Memory.All => some (memory ++ `all_cleared, [0, 1, 2, 3])
    | some `CertiFFI.Card.Entry.CallSafety.Claim.Memory.Supply => some (memory ++ `supply_cleared, [0, 1, 2, 3])
    | some `CertiFFI.Card.Walk.Region.Env.Safe => some (plans ++ `safe_cleared, [0])
    | some `CertiFFI.Card.Walk.CalleeFrame.ByteBudget => some (plans ++ `budget_cleared, [0, 1, 2, 3])
    | some `CertiFFI.Card.Entry.CallSafety.Claim.Loaded => some (claims ++ `loaded_cleared, [1, 0, 2])
    | some `CertiFFI.Card.Entry.CallSafety.Claim.FourBytes => some (claims ++ `fourBytes_cleared, [2, 3, 0, 1, 4])
    | some `CertiFFI.Card.Entry.CallSafety.Claim.Destination => some (claims ++ `destination_cleared, [4, 5, 0, 1, 3, 6, 2])
    | some `CertiFFI.Card.Entry.CallSafety.Claim.Overlapping => some (claims ++ `overlapping_cleared, [3, 4, 0, 1, 2, 5])
    | _ => none
  let some (theorem_, places) := found | return h
  let args := type.getAppArgs
  return mkApp (mkAppN (mkConst theorem_) (places.map (args[·]!)).toArray) h

/-- The claim for calls that Linux interrupts (`Claim.InterruptibleFrom`), with the same conditions and the same result. It
also covers real starts in which declared pages are absent; `InterruptibleFrom.own` gives `Claim.Interruptible`. It
is made from the claim of the library, so it needs no generated text and holds for every form. The access plan is the one of
the functions in `Loaded`. With `limit`, it contains the limit of `make`. -/
def interrupted (claim proof : Expr) (limit : Bool) : MetaM Limit :=
  under claim proof fun xs parts _ => do
    let some plan := xs[0]? | throwError "the claim has no access plan"
    let some E := xs[1]? | throwError "the claim has no environment"
    let find (what : String) (p : Expr → Bool) : MetaM Expr := do
      for x in xs do if p (← inferType x) then return x
      throwError "the claim has no condition on {what}"
    let loaded ← inferType (← find "the code" (·.isAppOfArity (claims ++ `Loaded) 3))
    let good ← find "safety" (·.isAppOf `CertiFFI.Card.Walk.Region.Env.Safe)
    let start ← find "the first instruction" (·.isAppOf `CertiFFI.Card.Walk.Region.At)
    let functions := loaded.appArg!
    let own := mkApp (mkConst (claims ++ `planOf)) functions
    let cleared := mkApp (mkConst `CertiFFI.Card.Entry.Interrupted.cleared) E
    let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
    let (a, b, fits, le) ← if limit then fitting xs parts
      else pure (0, 0, .lam `steps (mkConst ``Nat) (mkConst ``True) .default, mkConst ``True.intro)
    let pc := (← inferType start).getAppArgs[1]!
    let given ← xs.mapM fun x => if x == plan then pure own else if x == E then pure cleared else carried E x
    let ends := mkAppN proof given
    let s := parts[2]!
    let scope := parts[3]!
    let done := parts.back!
    let shown := if parts.size == 6
      then mkAppN (mkConst (claims ++ `Returns.interruptibleFrom)) #[E, s, scope, done, pc, functions, parts[4]!, fits, ends, le, yes, good, start]
      else mkAppN (mkConst (claims ++ `Stops.interruptibleFrom)) #[E, s, scope, done, pc, functions, ends, yes, good, start]
    let type := mkAppN (mkConst (claims ++ `InterruptibleFrom)) #[E, s, scope, fits, done]
    if type.containsFVar plan.fvarId! then throwError "the result names the access plan"
    let rest := xs.erase plan
    return ⟨a, b, (← mkForallFVars rest type).replaceFVar plan own, (← mkLambdaFVars rest shown).replaceFVar plan own⟩

def compute (env : Kernel.Environment) (find : MetaM Limit) : IO Limit :=
  Prod.fst <$> (find.run').toIO
    { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000
      options := ({} : Options).setBool `smartUnfolding false } { env := .ofKernelEnv env }

end Limits

/-- What a comparison with the library gives: the answer in words, the claim for the author's model, and its proof
from the certificate. The kernel has checked the comparison, and it checks the use of this proof again. -/
structure Compared where
  text : String
  claim : Expr
  proof : Expr

/-- `Spec` of a scalar function is a definition of `Claim.lean`, filled in here. The kernel compares. The
answer names the definition and the first register that is kept. No constant of the author's file occurs. -/
def scalarClaim (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (r : Request)
    (bits : List Nat) (resultBits : Nat) (reaches : List Name) : IO Compared := do
  let claim : Name := `CertiFFI.Card.Entry.CallSafety.Claim
  let (inputs, result, frame, shapeType) ← IO.ofExcept (scalarShape r.interface)
  unless inputs.length == bits.length do fail s!"{r.symbol}: a width for every argument is needed. Report this to the tool owner"
  let word (n : Nat) := mkApp (mkConst ``BitVec) (mkRawNatLit n)
  let holds (e : Expr) (type left right : Expr) : Bool :=
    let type := mkApp3 (mkConst ``Eq [1]) type left right
    (env.addDeclCore 0 0 (.thmDecl { name := `PageOneClaim, levelParams := [], type, value := e }) none).toBool
  let refl (type e : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type e
  unless r.reaches.isEmpty do
    fail s!"{r.symbol}: a scalar function lists what it reaches in `scalar`. Report this to the tool owner"
  let (own, others) ← loadedCodes env ns layout asked r.symbol reaches
  -- The type of machine states, as `Claim.arg` has it.
  let some (.defnInfo arg) := env.find? (claim ++ `arg) | fail "the library has no Claim.arg. Report this to the tool owner"
  let .forallE _ _ (.forallE _ state _ _) _ := arg.type | fail "unexpected type of Claim.arg. Report this to the tool owner"
  let steps := mkConst (ns ++ layout ++ r.symbol ++ `steps)
  let some stepsInfo := env.find? (ns ++ layout ++ r.symbol ++ `steps) | fail s!"{r.symbol} has no step count. Report this to the tool owner"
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
  -- `Spec` is `shape = abi ∧ claim`.
  let proof := Expr.proj ``And 1 (mkConst (layout ++ r.symbol ++ `certified))
  let given (body : Expr) := body.instantiate #[mkConst r.model, r.shape]
  if frame == 0 && resultBits == 64 && reaches.isEmpty then
    let exact := mkAppN (mkConst (claim ++ `Exact)) #[own, num result, steps, value]
    if holds (refl type spec) type spec (declared exact) then return ⟨"Exact", given exact, proof⟩
  let form := if frame == 0 then "Scalar" else if reaches.isEmpty then "Frame" else "Calls"
  for kept in [:19] do  -- x18 to x30 belong to the caller or the platform, so 18 is the largest.
    let body := if frame == 0 then
        mkAppN (mkConst (claim ++ `Scalar)) #[num resultBits, own, others, num kept, num result, steps, value]
      else if !reaches.isEmpty then
        mkAppN (mkConst (claim ++ `Calls)) #[num resultBits, own, others, num kept, num result, num frame, steps, value]
      else mkAppN (mkConst (claim ++ `Frame)) #[num resultBits, own, num kept, num result, num frame, steps, value]
    if holds (refl type spec) type spec (declared body) then
      -- If no caller could lend the frame, the claim would cover no call, and every model would pass.
      let claim := given body
      unless frame == 0 || r.cases.any (exampleCall env ns r (layout ++ r.symbol ++ `certified) claim · |>.isSome) do
        fail (s!"{r.symbol}: no example shows that a caller can provide the {frame} bytes of stack that `frame {frame}` asks for. Such a " ++
          "certificate may cover no call at all. Write after `frame` the number of bytes that the function uses below SP. " ++
          "If the number is right, report this to the tool owner")
      let with_ := if reaches.isEmpty then "" else
        s!", with {", ".intercalate (reaches.map (·.toString))} loaded"
      return ⟨s!"{form}, keeps x{kept} to x30{with_}", claim, proof⟩
  fail (keptMessage r.symbol "is not the scalar claim of the library")

/-- Pointer, end or count, its register, further arguments, result, frame of a declared array. -/
def arrayShape (interface : Json) : Except String (Nat × Bool × Nat × List Nat × Nat × Nat) := do
  match (← interface.getArr?).toList with
  | [.str "BoundShape.mk", .bool ends, input, .arr #[.str "some", bound], result, frame] =>
    return (← input.getNat?, ends, ← bound.getNat?, [], ← result.getNat?, ← frame.getNat?)
  | [.str "WordArrayShape.mk", input, bound, more, result, frame] =>
    let more ← ((← more.getArr?).extract 2 (← more.getArr?).size).mapM (·.getNat?)
    return (← input.getNat?, false, ← bound.getNat?, more.toList, ← result.getNat?, ← frame.getNat?)
  | _ => throw "not an array shape"

/-- For a caller: the statement that one start state meets every premise of its claim, and the name of the theorem
of `Gen.Cases` that must prove it. The statement is built here from the request, never taken from the generator,
which could leave a premise out: the code of the function at the address that was compared with the program file and
the codes of the functions that it reaches (`loadedCodes`, as for the claim), and size, registers and frame of the
certify line. `none` for a function that calls nothing. A scalar caller with a frame has `Claim.Calls.Satisfiable`,
one without (a tail call) `Claim.Scalar.Satisfiable`, both with the example `scalarCase`. A caller with an array has
`Claim.ArrayCalls.Satisfiable` with the example `oneCase`, of one element. -/
def callerSatisfiable (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (r : Request) :
    IO (Option (Name × Expr)) := do
  let claim : Name := `CertiFFI.Card.Entry.CallSafety.Claim
  let num := mkRawNatLit
  let proof (c : Name) := ns ++ `Concrete ++ r.symbol ++ c ++ `satisfiable
  -- The theorem gives `frame ≤ SP ≤ 2^55` as well. This says it in plain words first.
  let frameLow (frame : Nat) : IO Unit := do
    unless decide (frame ≤ 2^55) do
      fail (s!"{r.symbol}: the frame of {frame} bytes is larger than 2^55, so no stack pointer can lend it. " ++
        "Report this to the tool owner")
  if let some (_, _, reaches) := r.scalar then
    if reaches.isEmpty then return none
    let (_, _, frame, _) ← IO.ofExcept (scalarShape r.interface)
    let (f, others) ← loadedCodes env ns layout asked r.symbol reaches
    if frame == 0 then
      return some (proof `scalarCase, mkApp2 (mkConst (claim ++ `Scalar.Satisfiable)) f others)
    frameLow frame
    return some (proof `scalarCase, mkApp3 (mkConst (claim ++ `Calls.Satisfiable)) f others (num frame))
  let some w := r.widths | return none
  unless w.form == "calls" do return none
  let (ptr, ends, bound, _, _, frame) ← IO.ofExcept (arrayShape r.interface)
  frameLow frame
  let (f, others) ← loadedCodes env ns layout asked r.symbol r.reaches
  return some (proof `oneCase, mkAppN (mkConst (claim ++ `ArrayCalls.Satisfiable))
    #[num (w.sizes.headD 0), f, others, num ptr, mkConst (if ends then ``true else ``false), num bound, num frame])

/-- `λ` or `∀` with a named variable. -/
def under (bind : Name → BinderInfo → Expr → Expr → Expr) (name : Name) (type : Expr) (body : Expr → Expr) : Expr :=
  bind name .default type ((body (.fvar ⟨name⟩)).abstract #[.fvar ⟨name⟩])

abbrev Bind := Name → Expr → (Expr → Expr) → Expr

/-- A form of functions: the claim of the library for a model, and why `Spec` gives it. -/
structure Goal where
  name : Name
  /-- The type of the model. -/
  domain : Expr
  /-- First kept register and model. -/
  claim : Nat → Expr → Expr
  /-- First kept register, model, plan, environment and state. The last argument is `Spec` for these: it takes
  the contents and the conditions of `Spec`. -/
  proof : Nat → Expr → Expr → Expr → Expr → (Array Expr → Array Expr → Expr) → Expr
  note : String := ""
  /-- What else must hold for the first kept register that was found. It refuses with a text of its own. -/
  check : Nat → IO Unit := fun _ => pure ()

/-- What `impliedClaim` says of a shape for which the library has no claim. It depends on the certify line alone,
never on the generated text or on the rest of the request (see `fits`). Such a function is reported as not
compared; every other error refuses the run. -/
def noClaim (r : Request) : String := s!"{r.symbol}: this shape has no claim in the library"

/-- Do form and widths of the request belong to this shape? If not, the request is wrong, and the run is refused.
It must not end as a shape without a claim. -/
def fits (w : Widths) (shape : List Json) : Bool :=
  let mentions (s : String) := shape.any fun j => (j.compress.splitOn s!"\"{s}\"").length > 1
  let plain := w.sizes.isEmpty && w.keys.isEmpty && w.bits == 64
  match w.form, shape with
  | "array", .str head :: _ =>
    (head == "BoundShape.mk" || head == "WordArrayShape.mk") && w.sizes.length == 1 && w.keys.isEmpty && w.bits == 64
  -- A caller with an array lends stack bytes, so its frame is not 0.
  | "calls", .str head :: _ =>
    (head == "BoundShape.mk" || head == "WordArrayShape.mk") && w.sizes.length == 1 && w.keys.isEmpty &&
      w.bits == 64 && shape.getLast? != some (.num 0)
  | "search", [.str "ExitShape.mk", args, answer, _] =>
    match listShape args with
    | .error _ => false
    | .ok args =>
      let count (kind : String) := (args.filter fun | .arr a => a[0]? == some (.str kind) | _ => false).length
      count "ExitArg.array" == w.sizes.length && count "ExitArg.scalar" == w.keys.length &&
        match answer with
        | .arr a => a[0]? == some (.str "ExitResult.value") || w.bits == 64
        | _ => false
  | "table", .str "ValueShape.mk" :: _ => mentions "Bound.fixed" && w.sizes.isEmpty && w.keys.isEmpty
  | "loop", .str "ValueShape.mk" :: _ => !mentions "Bound.fixed" && plain
  | "fixed", .str "WriteShape.mk" :: _ => !mentions "Relation.overlap" && plain
  | "overlap", .str "WriteShape.mk" :: _ => mentions "Relation.overlap" && plain
  | "record", .str "RecordShape.mk" :: _ => plain
  | "struct", [.str "StructShape.mk", _, _, bits, _, .num 0] =>
    w.sizes.isEmpty && w.keys.isEmpty && bits == .num w.bits
  | "map", .str "MapShape.mk" :: _ => plain
  | _, _ => false

/-- `Spec` implies a definition of `Claim.lean`, for every model. `Spec` often has structures of its own for the
caller's part, so the two are not equal. The kernel checks a short proof instead: the caller's part in the library
gives the one in `Spec`, field by field, and the rest is equal. It also checks the other direction for the
caller's part. The examples of `Gen.Witnesses` meet the one in `Spec`. So the library asks no more, and a caller
can meet it. -/
def impliedClaim (env : Kernel.Environment) (ns layout : Name) (asked : List Request) (r : Request) (w : Widths) :
    IO Compared := do
  let library : Name := `CertiFFI.Card.Entry.CallSafety
  let claim := library ++ `Claim
  let lib (n : Name) (args : Array Expr) := mkAppN (mkConst (claim ++ n)) args
  let unknown := noClaim r
  let some (address, _) := r.code | fail s!"the code of {r.symbol} was not compared with the program file. Report this to the tool owner"
  let fn := ns ++ layout ++ r.symbol
  let num := mkRawNatLit
  let bool := mkConst ``Bool
  let truth (b : Bool) := mkConst (if b then ``true else ``false)
  let adds (type value : Expr) : Bool :=
    (env.addDeclCore 0 0 (.thmDecl { name := `PageOneClaim, levelParams := [], type, value }) none).toBool
  let own := codeTerm fn address
  -- Only a table that may start at any byte allows an access without alignment.
  let checkAligned (anyAddress : Bool) : IO Unit := do
    let aligned := mkConst (claim ++ if anyAddress then `Code.alignedTables else `Code.aligned)
    unless adds (mkApp3 (mkConst ``Eq [1]) bool (mkApp aligned own) (truth true))
        (mkApp2 (mkConst ``Eq.refl [1]) bool (truth true)) do
      fail s!"{r.symbol}: the generated code states another alignment than its instructions need. Report this to the tool owner"
  -- The types of plan, environment and state, as the library has them.
  let some (.defnInfo called) := env.find? (claim ++ `Called) | fail "the library has no Claim.Called. Report this to the tool owner"
  let some (planType, envType, state) := callTypes called.type | fail "unexpected form of Claim.Called. Report this to the tool owner"
  let some (.defnInfo spec) := env.find? (fn ++ `Spec) | fail s!"{r.symbol} has no Spec. Report this to the tool owner"
  let nat := mkConst ``Nat
  let word (n : Nat) := mkApp (mkConst ``BitVec) (num n)
  let listOf (t : Expr) := mkApp (mkConst ``List [0]) t
  let contents (size : Nat) := listOf (word (size * 8))
  let length (bits : Nat) (xs : Expr) := mkApp2 (mkConst ``List.length [0]) (word bits) xs
  let arg (bits : Nat) (s : Expr) (reg : Nat) := lib `arg #[num bits, s, num reg]
  let lam : Bind := under mkLambda
  let all : Bind := under mkForall
  let arrows (types : List Expr) (last : Expr) := types.foldr (fun t rest => mkForall `x .default t rest) last
  let fields (type : Name) (n : Nat) (h : Expr) := (Array.range n).map fun i => Expr.proj type i h
  let ofJson {α : Type} (x : Except String α) : IO α := IO.ofExcept x
  -- The other direction for the caller's part. `pick` takes the type and the proof.
  let noMore (body : Bind → (Expr → Expr → Expr) → Expr) : IO Unit := do
    unless adds (body all fun type _ => type) (body lam fun _ proof => proof) do
      fail (s!"{r.symbol}: the library asks more of the caller than the generated claim. " ++
        "Report this to the tool owner")
  let input (name : Name) (params count : Nat) : IO Expr := do
    let some (.ctorInfo c) := env.find? (name ++ `mk) | fail s!"{r.symbol} has no {name}. Report this to the tool owner"
    unless c.numParams == params && c.numFields == count do fail s!"{r.symbol}: unexpected fields of Input. Report this to the tool owner"
    return mkConst c.name
  let steps ← match env.find? (fn ++ `steps) with
    | some info => pure (some (mkConst (fn ++ `steps), info.type))
    | none => pure none
  let counted : IO (Expr × Expr) := match steps with
    | some x => pure x
    | none => fail s!"{r.symbol} has no step count. Report this to the tool owner"
  let shape ← ofJson (r.interface.getArr?.map (·.toList))
  unless fits w shape do
    fail s!"{r.symbol}: the request does not fit the shape of the certify line. Report this to the tool owner"
  unless w.form == "table" do checkAligned false
  -- A caller with an array: the codes of the functions that it reaches, each compared with the program file, and an
  -- example state with an array and a stack. Its `kept` is bounded by the loop below, as for every form.
  unless r.reaches.isEmpty || w.form == "calls" do
    fail s!"{r.symbol}: only a caller lists the functions that it reaches. Report this to the tool owner"
  let others : Option Expr ← if w.form != "calls" then pure none else do
    if r.reaches.isEmpty then
      fail s!"{r.symbol}: the request names no function that it calls. Report this to the tool owner"
    unless (env.find? (claim ++ `ArrayCalls)).isSome do
      fail "the library has no Claim.ArrayCalls. Report this to the tool owner"
    if r.cases.isEmpty then
      fail (s!"{r.symbol}: Gen.Witnesses has no example state with an array and a stack for it, so nothing shows " ++
        "that its premises can be met. Report this to the tool owner")
    -- Each example applies `Spec` to a concrete state, with the proof that its array lies apart from the stack.
    for c in r.cases do
      let case := ns ++ `Concrete ++ r.symbol ++ c
      let apart := ns ++ `Concrete ++ r.symbol ++ Name.mkSimple (c.toString.replace "Case" "Apart")
      let some run := env.find? (case ++ `concrete_run)
        | fail s!"{r.symbol}: Gen.Witnesses has no example {c}. Report this to the tool owner"
      unless run.getUsedConstantsAsSet.contains apart do
        fail (s!"{r.symbol}: the example {c} of Gen.Witnesses has no array apart from a stack. " ++
          "Report this to the tool owner")
    pure (some (← loadedCodes env ns layout asked r.symbol r.reaches).2)
  -- The first array of a function that only reads: its condition in the library, and the one in `Spec`.
  let elements (size ptr : Nat) (ends : Bool) (bound : Nat) (s xs : Expr) :=
    lib `Elements #[num size, num ptr, truth ends, num bound, s, xs]
  let elementsMk (size ptr : Nat) (ends : Bool) (bound : Nat) (s xs : Expr) (proofs : Array Expr) :=
    lib `Elements.mk (#[num size, num ptr, truth ends, num bound, s, xs] ++ proofs)
  let own1 (size ptr : Nat) (ends : Bool) (bound : Nat) : IO (Expr → Expr → Expr → Expr) := do
    let made ← input (fn ++ `Input) 2 4
    noMore fun bind pick => bind `s state fun s => bind `xs (contents size) fun xs =>
      bind `input (mkApp2 (mkConst (fn ++ `Input)) s xs) fun h =>
        pick (elements size ptr ends bound s xs)
          (elementsMk size ptr ends bound s xs (fields (fn ++ `Input) 4 h))
    return fun s xs h => mkAppN made (#[s, xs] ++ fields (claim ++ `Elements) 4 h)
  let refl (bits : Nat) (s : Expr) (reg : Nat) := mkApp2 (mkConst ``Eq.refl [1]) (word bits) (arg bits s reg)
  let number : Json → Except String (Nat × Nat)
    | .arr #[.str "Arg.scalar", bits, reg] => do return (← bits.getNat?, ← reg.getNat?)
    | _ => throw unknown
  let goal : Goal ← match w.form, shape with
    | "array", [.str "BoundShape.mk", .bool ends, ptr, .arr #[.str "some", bound], result, .num 0] =>
      let (ptr, bound, result) ← ofJson do return (← ptr.getNat?, ← bound.getNat?, ← result.getNat?)
      arrayGoal lib num truth word contents length lam own state counted own1 arrows arg elements
        (w.sizes.headD 0) ptr ends bound [] result none
    | "array", [.str "WordArrayShape.mk", ptr, bound, more, result, .num 0] =>
      let (ptr, bound, result) ← ofJson do return (← ptr.getNat?, ← bound.getNat?, ← result.getNat?)
      let more ← ofJson do (← listShape more).mapM (·.getNat?)
      arrayGoal lib num truth word contents length lam own state counted own1 arrows arg elements
        (w.sizes.headD 0) ptr false bound more result none
    -- `call_paths` hands on an array with a length only, so `ends` is false.
    | "calls", [.str "BoundShape.mk", .bool false, ptr, .arr #[.str "some", bound], result, frame] =>
      let (ptr, bound, result, frame) ← ofJson do
        return (← ptr.getNat?, ← bound.getNat?, ← result.getNat?, ← frame.getNat?)
      arrayGoal lib num truth word contents length lam own state counted own1 arrows arg elements
        (w.sizes.headD 0) ptr false bound [] result (others.map (·, frame))
    | "calls", [.str "WordArrayShape.mk", ptr, bound, more, result, frame] =>
      let (ptr, bound, result, frame) ← ofJson do
        return (← ptr.getNat?, ← bound.getNat?, ← result.getNat?, ← frame.getNat?)
      let more ← ofJson do (← listShape more).mapM (·.getNat?)
      arrayGoal lib num truth word contents length lam own state counted own1 arrows arg elements
        (w.sizes.headD 0) ptr false bound more result (others.map (·, frame))
    | "search", [.str "ExitShape.mk", args, answer, .num 0] =>
      let args ← ofJson (listShape args)
      let arrays := args.filterMap fun
        | .arr #[.str "ExitArg.array", reg, .arr #[.str kind, bound]] => some (reg, kind, bound)
        | _ => none
      let keys ← ofJson <| (args.drop arrays.length).mapM fun
        | .arr #[.str "ExitArg.scalar", reg] => reg.getNat?
        | _ => throw unknown
      unless keys.length == w.keys.length && arrays.length == w.sizes.length do fail unknown
      let keys := w.keys.zip keys
      let (c, _) ← counted
      let numbers (s : Expr) := (keys.map fun (bits, reg) => arg bits s reg).toArray
      -- For an address: how it follows from the position, and that the position lies in the array.
      let index (kind : Nat) (name inside : Name) (range : Expr) (at_ result : Json) :
          Except String (Expr × Nat × Option (Expr × Expr)) := do
        let i ← at_.getNat?
        let some (reg, _) := arrays[i]? | throw unknown
        let some size := w.sizes[i]? | throw unknown
        let reg ← reg.getNat?
        unless kind == w.bits do throw unknown
        return (range, ← result.getNat?, some (lib name #[num size, num reg], mkConst (claim ++ inside)))
      let read : Except String (Expr × Nat × Option (Expr × Expr)) := match answer with
        | .arr #[.str "ExitResult.value", result] => do
          return (word w.bits, ← result.getNat?, none)
        | .arr #[.str "ExitResult.pointer", i, result] => index 64 `element `upTo nat i result
        | .arr #[.str "ExitResult.pointerOrNull", i, result] =>
          index 64 `found `within (mkApp (mkConst ``Option [0]) nat) i result
        | _ => throw unknown
      let (range, result, place) ← ofJson read
      let keyTypes := keys.map fun (bits, _) => word bits
      match arrays, w.sizes with
      | [(ptr, kind, bound)], [size] =>
        let (ptr, bound) ← ofJson do return (← ptr.getNat?, ← bound.getNat?)
        let ends := kind == "ExitBound.endAt"
        unless ends || kind == "ExitBound.length" do fail unknown
        let made ← own1 size ptr ends bound
        let count := lam `s state fun s => lam `xs (contents size) fun xs => mkAppN (mkApp c xs) (numbers s)
        let value (f : Expr) := lam `s state fun s => lam `xs (contents size) fun xs =>
          mkAppN (mkApp f xs) (numbers s)
        pure { name := if place.isSome then `Search else `Array
               domain := arrows (contents size :: keyTypes) range
               claim := fun kept f => match place with
                 | some (address, inside) => lib `Search #[range, num size, own, num ptr, truth ends, num bound,
                   num kept, num result, address, inside, count, value f]
                 | none => lib `Array #[num size, own, num ptr, truth ends, num bound, num w.bits,
                   num kept, num result, count, value f]
               proof := fun _ _ _ _ s use => lam `xs (contents size) fun xs =>
                 lam `h (elements size ptr ends bound s xs) fun h => use #[xs] #[made s xs h] }
      | [(ptr, kind, bound), (ptr', kind', bound')], [size, size'] =>
        let (ptr, bound, ptr') ← ofJson do return (← ptr.getNat?, ← bound.getNat?, ← ptr'.getNat?)
        let ends := kind == "ExitBound.endAt"
        unless ends || kind == "ExitBound.length" do fail unknown
        -- The claim gives the second array as many elements as the first. It does not mention another register.
        unless kind' == "ExitBound.sameLength" || !ends && kind' == kind && bound' == (toJson bound) do
          fail (s!"{r.symbol}: the second array has an end or a length of its own, and the claim does not speak of it. Both " ++
            "arrays must have the same number of elements. If the first array has `length`, give the second the same length register. " ++
            "If the first has `endAt`, write `sameLength` and the name of the first array for the second one")
        let made ← input (fn ++ `Input) 3 8
        let beside (s xs ys : Expr) := lib `Beside #[num size', num ptr', length (size * 8) xs, s, ys]
        -- Fields of `Input`: count, same, then low, aligned and read of either array.
        noMore fun bind pick => bind `s state fun s => bind `xs (contents size) fun xs =>
          bind `ys (contents size') fun ys => bind `h (mkApp3 (mkConst (fn ++ `Input)) s xs ys) fun h =>
            let p (i : Nat) := Expr.proj (fn ++ `Input) i h
            let a := elements size ptr ends bound s xs
            let b := beside s xs ys
            pick (mkApp2 (mkConst ``And) a b) (mkApp4 (mkConst ``And.intro) a b
              (elementsMk size ptr ends bound s xs #[p 0, p 2, p 3, p 4])
              (lib `Beside.mk #[num size', num ptr', length (size * 8) xs, s, ys, p 1, p 5, p 6, p 7]))
        let two (body : Expr → Expr → Expr → Expr) := lam `s state fun s => lam `xs (contents size) fun xs =>
          lam `ys (contents size') fun ys => body s xs ys
        let over (f : Expr) := two fun s xs ys => mkAppN (mkApp2 f xs ys) (numbers s)
        pure { name := if place.isSome then `SearchTwo else `TwoArrays
               domain := arrows (contents size :: contents size' :: keyTypes) range
               claim := fun kept f => match place with
                 | some (address, inside) => lib `SearchTwo #[range, num size, own, num ptr, truth ends, num bound,
                   num size', num ptr', num kept, num result, address, inside, over c, over f]
                 | none => lib `TwoArrays #[num size, own, num ptr, truth ends, num bound, num size',
                   num ptr', num w.bits, num kept, num result, over c, over f]
               proof := fun _ _ _ _ s use => lam `xs (contents size) fun xs =>
                 lam `h (elements size ptr ends bound s xs) fun h => lam `ys (contents size') fun ys =>
                 lam `k (beside s xs ys) fun k =>
                   let p := fields (claim ++ `Elements) 4 h
                   let q := fields (claim ++ `Beside) 4 k
                   use #[xs, ys] #[mkAppN made (#[s, xs, ys, p[0]!, q[0]!] ++ p.extract 1 4 ++ q.extract 1 4)] }
      | _, _ => fail unknown
    | "loop", [.str "ValueShape.mk", args, result, .num 0] =>
      let result ← ofJson result.getNat?
      match ← ofJson (listShape args) with
      | .arr #[.str "Arg.ro", bits, ptr, .arr #[.str "Bound.length", bound]] :: rest =>
        let (size, ptr, bound) ← ofJson do return ((← bits.getNat?) / 8, ← ptr.getNat?, ← bound.getNat?)
        let rest ← ofJson (rest.mapM number)
        let made ← own1 size ptr false bound
        let numbers (s : Expr) := (rest.map fun (bits, reg) => arg bits s reg).toArray
        pure { name := `ArrayLoop, domain := arrows (contents size :: rest.map (word ·.1)) (word 64)
               claim := fun kept f => lib `ArrayLoop #[num size, own, num ptr, num bound, num kept, num result,
                 lam `s state fun s => lam `xs (contents size) fun xs => mkAppN (mkApp f xs) (numbers s)]
               proof := fun _ _ _ _ s use => lam `xs (contents size) fun xs =>
                 lam `h (elements size ptr false bound s xs) fun h =>
                   use (#[xs] ++ numbers s) (#[made s xs h] ++ (rest.map fun (b, reg) => refl b s reg)) }
      | args =>
        let args ← ofJson (args.mapM number)
        let numbers (s : Expr) := (args.map fun (bits, reg) => arg bits s reg).toArray
        pure { name := `NumberLoop, domain := arrows (args.map (word ·.1)) (word 64)
               claim := fun kept f => lib `NumberLoop #[own, num kept, num result,
                 lam `s state fun s => mkAppN f (numbers s)]
               proof := fun _ _ _ _ s use => use (numbers s) (args.map fun (b, reg) => refl b s reg).toArray }
    | "table", [.str "ValueShape.mk", args, result, .num 0] =>
      let result ← ofJson result.getNat?
      let args ← ofJson (listShape args)
      let tables ← ofJson <| args.filterMapM fun
        | .arr #[.str "Arg.ro", bits, reg, .arr #[.str "Bound.fixed", count]] => do
          return some (← reg.getNat?, (← bits.getNat?) / 8, ← count.getNat?)
        | _ => pure none
      let numbers ← ofJson ((args.drop tables.length).mapM number)
      -- The alignment is read from `Spec`. The kernel checks it with the rest, and the answer names it.
      let aligns := alignments (library ++ `Table) spec.value
      unless aligns.length == tables.length do fail s!"{r.symbol}: a table without a condition. Report this to the tool owner"
      let tables := (tables.zip aligns).map fun ((reg, size, count), align) => (reg, size, count, align)
      unless tables.all fun (_, size, _, align) => align == 1 || align == size do
        fail s!"{r.symbol}: unexpected alignment of a table. Report this to the tool owner"
      checkAligned (tables.any fun (_, size, _, align) => align != size)
      let one := mkConst (claim ++ `Fixed)
      let these := tables.foldr (fun (reg, size, count, align) l => mkApp3 (mkConst ``List.cons [0]) one
        (lib `Fixed.mk #[num reg, num size, num count, num align]) l) (mkApp (mkConst ``List.nil [0]) one)
      let (c, _) ← counted
      let rec overTables (body : Array Expr → Expr) : List (Nat × Nat × Nat × Nat) → Array Expr → Expr
        | [], xs => body xs
        | (reg, size, _, _) :: rest, xs => lam (.num `xs reg) (contents size) fun x => overTables body rest (xs.push x)
      let rec given (s : Expr) (use : Array Expr → Array Expr → Expr) :
          List (Nat × Nat × Nat × Nat) → Array Expr → Array Expr → Expr
        | [], xs, hs => use xs hs
        | (reg, size, count, align) :: rest, xs, hs => lam (.num `xs reg) (contents size) fun x =>
          lam (.num `h reg) (mkAppN (mkConst (library ++ `Table ++ `InputAt))
            #[s, arg 64 s reg, num size, num count, num align, x]) fun h => given s use rest (xs.push x) (hs.push h)
      pure { name := `Tables
             domain := arrows (tables.map (contents ·.2.1) ++ numbers.map (word ·.1)) (word w.bits)
             claim := fun kept f => lib `Tables #[num w.bits, own, these, num kept, num result, c,
               lam `s state fun s => overTables (fun xs => mkAppN (mkAppN f xs)
                 (numbers.map fun (bits, reg) => arg bits s reg).toArray) tables #[]]
             proof := fun _ _ _ _ s use => given s use tables #[] #[]
             note := String.join (tables.map fun (reg, size, _, align) =>
               if align == size then "" else s!", x{reg} may have any address") }
    | "fixed", [.str "WriteShape.mk", args, .arr #[.str "Result.void"], .arr #[.str "Relation.single"], .num 0] =>
      let [.arr #[.str "Arg.rw", .num 32, ptr, .arr #[.str "Bound.fixed", count]]] ← ofJson (listShape args)
        | fail unknown
      let (ptr, count) ← ofJson do return (← ptr.getNat?, ← count.getNat?)
      let some n := runSteps spec.value | fail s!"{r.symbol} has no step count. Report this to the tool owner"
      let name := fn ++ `FixedLoop.Input
      let made ← input name 3 5
      let given (e s xs : Expr) := lib `FourBytes #[num count, num ptr, e, s, xs]
      noMore fun bind pick => bind `E envType fun e => bind `s state fun s => bind `xs (contents 4) fun xs =>
        bind `h (mkApp3 (mkConst name) e s xs) fun h => pick (given e s xs)
          (lib `FourBytes.mk (#[num count, num ptr, e, s, xs] ++ fields name 5 h))
      pure { name := `InPlace, domain := arrows [contents 4] (contents 4)
             claim := fun kept f => lib `InPlace #[num count, own, num ptr, num kept, n, f]
             proof := fun _ _ _ e s use => lam `xs (contents 4) fun xs => lam `h (given e s xs) fun h =>
               use #[xs] #[mkAppN made (#[e, s, xs] ++ fields (claim ++ `FourBytes) 5 h)] }
    | "overlap", [.str "WriteShape.mk", args, .arr #[.str "Result.void"],
        .arr #[.str "Relation.overlap", .num 0, .num 1], .num 0] =>
      let [.arr #[.str "Arg.rw", .num 32, ptr, .arr #[.str "Bound.length", bound]],
           .arr #[.str "Arg.ro", .num 32, src, .arr #[.str "Bound.length", bound']]] ← ofJson (listShape args)
        | fail unknown
      let (ptr, src, bound, bound') ← ofJson do
        return (← ptr.getNat?, ← src.getNat?, ← bound.getNat?, ← bound'.getNat?)
      unless bound == bound' do fail unknown
      let name := fn ++ `WordLoop.Input
      let made ← input name 3 9
      let given (e s xs : Expr) := lib `Overlapping #[num ptr, num src, num bound, e, s, xs]
      noMore fun bind pick => bind `E envType fun e => bind `s state fun s => bind `xs (contents 4) fun xs =>
        bind `h (mkApp3 (mkConst name) e s xs) fun h => pick (given e s xs)
          (lib `Overlapping.mk (#[num ptr, num src, num bound, e, s, xs] ++ fields name 9 h))
      let choice (xs : Expr) := listOf (mkApp (mkConst (library ++ `StoreLoop.Source32)) (length 32 xs))
      pure { name := `Overlap
             domain := all `xs (contents 4) fun xs => arrows [choice xs] (contents 4)
             claim := fun kept f => lib `Overlap #[own, num ptr, num src, num bound, num kept,
               mkConst (fn ++ `WordLoop.cost), f]
             proof := fun _ _ _ e s use => lam `xs (contents 4) fun xs => lam `h (given e s xs) fun h =>
               use #[xs] #[mkAppN made (#[e, s, xs] ++ fields (claim ++ `Overlapping) 9 h)] }
    | "record", [.str "RecordShape.mk", ptr, bound, key, result, .num 0, size, .str _, fs] =>
      let (ptr, bound, key, result, size) ← ofJson do
        return (← ptr.getNat?, ← bound.getNat?, ← key.getNat?, ← result.getNat?, ← size.getNat?)
      let fs : List (Nat × Nat) ← ofJson <| (← ofJson (listShape fs)).mapM fun
        | .arr #[.str "RecordField.mk", _, .str type, offset] => do
          let some bits := (type.drop 1).toNat? | throw unknown
          return (← offset.getNat?, bits / 8)
        | _ => throw unknown
      let align := num (fs.foldl (fun a f => max a f.2) 1)
      let field := mkConst (claim ++ `Field)
      let one (f : Nat × Nat) := lib `Field.mk #[num f.1, num f.2]
      let these := fs.foldr (fun f l => mkApp3 (mkConst ``List.cons [0]) field (one f) l)
        (mkApp (mkConst ``List.nil [0]) field)
      let row := lib `Row #[these]
      let made ← input (fn ++ `Input) 3 (4 + fs.length)
      let given (s xs : Expr) := lib `RecordArray #[num size, align, these, num ptr, num bound, s, xs]
      -- Fields of `Input`: count, low, aligned, the number in the register, and one read for each field.
      let rec glue (s xs h : Expr) (at_ : Nat) (get : Expr) : List (Nat × Nat) → Expr
        | f :: g :: more =>
          let rest := more.foldr (fun f l => mkApp3 (mkConst ``List.cons [0]) field (one f) l)
            (mkApp (mkConst ``List.nil [0]) field)
          lib `ReadsFields.cons #[row, num size, num ptr, s, xs, one f, one g, rest, get, Expr.proj (fn ++ `Input) at_ h,
            glue s xs h (at_ + 1) (lam `x row fun x => Expr.proj ``Prod 1 (mkApp get x).headBeta) (g :: more)]
        | _ => Expr.proj (fn ++ `Input) at_ h
      noMore fun bind pick => bind `s state fun s => bind `xs (listOf row) fun xs => bind `key (word 32) fun k =>
        bind `h (mkApp3 (mkConst (fn ++ `Input)) s xs k) fun h => pick (given s xs)
          (lib `RecordArray.mk (#[num size, align, these, num ptr, num bound, s, xs] ++
            #[Expr.proj (fn ++ `Input) 0 h, Expr.proj (fn ++ `Input) 1 h, Expr.proj (fn ++ `Input) 2 h,
              glue s xs h 4 (lam `x row id) fs]))
      let (c, _) ← counted
      let over (f : Expr) := lam `s state fun s => lam `xs (listOf row) fun xs => mkApp2 f xs (arg 32 s key)
      pure { name := `Records, domain := arrows [listOf row, word 32] (word 64)
             claim := fun kept f => lib `Records #[num size, align, these, own, num ptr, num bound, num kept,
               num result, over c, over f]
             proof := fun _ _ _ _ s use => lam `xs (listOf row) fun xs => lam `h (given s xs) fun h =>
               let p := fields (claim ++ `RecordArray) 4 h
               let reads := (List.range fs.length).map fun i =>
                 let tail := i.repeat (fun e => Expr.proj ``And 1 e) p[3]!
                 if i + 1 < fs.length then Expr.proj ``And 0 tail else tail
               use #[xs, arg 32 s key] #[mkAppN made (#[s, xs, arg 32 s key] ++ p.extract 0 3 ++
                 #[refl 32 s key] ++ reads.toArray)] }
    | "struct", .str "StructShape.mk" :: _ =>
      let header ← ofJson (structHeader r.interface)
      let these := blocksTerm header.structs
      let ins := lib `Ins #[these]
      let (c, _) ← counted
      -- The model's arguments: the structs in header order, then the numbers.
      let value (f s xs : Expr) :=
        let structs := (List.range header.structs.length).map fun i =>
          Expr.proj ``Prod 0 (i.repeat (fun e => Expr.proj ``Prod 1 e) xs)
        mkAppN f (structs ++ header.numbers.map fun (reg, bits) => arg bits s reg).toArray
      let types := (header.structs.map fun b =>
        let held := lib `Contents #[partsTerm b.fields]
        if b.null then mkApp (mkConst ``Option [0]) held else held) ++ header.numbers.map fun (_, bits) => word bits
      let registers := listTerm nat (header.numbers.map fun (reg, _) => num reg)
      pure { name := `ReadsBlocks, domain := arrows types (word w.bits)
             claim := fun kept f => lib `ReadsBlocks #[num w.bits, own, these, num kept, num header.result, c,
               lam `s state fun s => lam `xs ins fun xs => value f s xs]
             proof := fun _ _ _ _ s use => lam `xs ins fun xs => lam `given (lib `All #[s, these, xs]) fun given =>
               use #[xs] #[given]
             check := fun kept => do
               let sound := lib `headerSound #[num w.bits, these, registers, num kept, num header.result]
               unless adds (mkApp3 (mkConst ``Eq [1]) bool sound (truth true))
                   (mkApp2 (mkConst ``Eq.refl [1]) bool (truth true)) do
                 fail (s!"{r.symbol}: the library does not allow this certify line with this `struct` line: places, alignment or registers. " ++
                   "Report this to the tool owner") }
    | "map", [.str "MapShape.mk", args, answer, relations, .num 0] =>
      let args ← ofJson (listShape args)
      let some (.arr #[.str view, bits, ptr, .arr #[.str kind, bound]]) := args.head? | fail unknown
      let (size, ptr, bound) ← ofJson do return ((← bits.getNat?) / 8, ← ptr.getNat?, ← bound.getNat?)
      let update := view == "Arg.rw"
      let ends := kind == "Bound.endAt"
      unless (update || view == "Arg.wo") && (ends || kind == "Bound.length") do fail unknown
      let back ← match answer with
        | .arr #[.str "Result.void"] => pure false
        | .arr #[.str "Result.ptr", .num 0, reg] => do
          unless (← ofJson reg.getNat?) == ptr do fail unknown
          pure true
        | _ => fail unknown
      let relations ← ofJson (listShape relations)
      -- The arguments behind the destination: a number, or a source with register, bytes and whether it may be the destination.
      let mut rest : List (Sum (Nat × Nat) (Nat × Nat × Bool)) := []
      for (a, i) in (args.drop 1).zipIdx 1 do
        rest := rest ++ [← match a with
          | .arr #[.str "Arg.ro", bits, reg, .arr #[.str k, b]] => do
            unless k == kind && (← ofJson b.getNat?) == bound do fail unknown
            let same ← match relations.filter fun | .arr #[_, _, n] => n == .num i | _ => false with
              | [.arr #[.str "Alias.disjoint", .num 0, _]] => pure false
              | [.arr #[.str "Alias.disjointOrSame", .num 0, _]] => pure true
              | _ => fail unknown
            ofJson do return .inr (← reg.getNat?, (← bits.getNat?) / 8, same)
          | a => .inl <$> ofJson (number a)]
      let sources := rest.filterMap fun | .inr x => some x | _ => none
      let numbers := rest.filterMap fun | .inl x => some x | _ => none
      let source := mkConst (claim ++ `Source)
      let sourceMk (t : Nat × Nat × Bool) := lib `Source.mk #[num t.1, num t.2.1, truth t.2.2]
      let these := sources.foldr (fun t l => mkApp3 (mkConst ``List.cons [0]) source (sourceMk t) l)
        (mkApp (mkConst ``List.nil [0]) source)
      let name := fn ++ `MapLoop.Input
      let lists := sources.length + if update then 1 else 0
      let made ← input name 3 (4 + (lists - 1) + (if update then 1 else 0) + 3 * sources.length + numbers.length)
      let request (n s : Expr) (xs : List Expr) := mkAppN (mkConst (fn ++ `MapLoop.Request.mk)) <|
        (if xs.isEmpty then #[n] else xs.toArray) ++ (numbers.map fun (b, reg) => arg b s reg).toArray
      let destination (e s n : Expr) := lib `Destination #[num size, num ptr, truth ends, num bound, e, s, n]
      let readable (s n : Expr) (t : Nat × Nat × Bool) (xs : Expr) :=
        lib `Readable #[num size, num ptr, n, sourceMk t, s, xs]
      let words (s xs : Expr) := mkApp4 (mkConst (library ++ `StoreLoop.Words)) (lib `memory #[s]) (arg 64 s ptr)
        (num size) xs
      -- The model with its arguments in the order of the header.
      let model (f n s : Expr) (xs : List Expr) : Expr := Id.run do
        let mut left := xs
        let mut out := f
        if update then
          out := mkApp out left.head!
          left := left.tail!
        else out := mkApp out n
        for a in rest do
          match a with
          | .inl (b, reg) => out := mkApp out (arg b s reg)
          | .inr _ =>
            out := mkApp out left.head!
            left := left.tail!
        return out
      let cost (n s : Expr) (xs : List Expr) := mkApp (mkConst (fn ++ `MapLoop.cost)) (request n s xs)
      let final (kept : Nat) (f p e s n : Expr) (xs : List Expr) := lib `Fills #[p, e, s,
        lib `touched #[num size, num ptr, n, these, s], num size, num ptr, truth back, num kept, n, cost n s xs,
        model f n s xs]
      -- `Input` from the parts. Its fields: count, low, aligned, the lengths of all lists but the first, the old
      -- contents, then apart, aligned and read of each source, the numbers, and write.
      let whole (e s n t : Expr) (old : Option Expr) (xs : List Expr) (rs : List Expr) :=
        let d := fields (claim ++ `Destination) 4 t
        let part (i : Nat) (h : Expr) := Expr.proj (claim ++ `Readable) i h
        mkAppN made <| #[e, s, request n s xs, d[0]!, d[1]!, d[2]!] ++
          ((if update then rs else rs.drop 1).map (part 0)).toArray ++ old.toArray ++
          (rs.flatMap fun h => [part 1 h, part 2 h, part 3 h]).toArray ++
          (numbers.map fun (b, reg) => refl b s reg).toArray ++ #[d[3]!]
      -- Binders for sources with `n` elements and their conditions.
      let rec over (bind : Bind) (s n : Expr) (body : List Expr → List Expr → Expr) :
          List (Nat × Nat × Bool) → List Expr → List Expr → Expr
        | [], xs, hs => body xs hs
        | t :: ts, xs, hs => bind (.num `xs t.1) (contents t.2.1) fun x => bind (.num `h t.1) (readable s n t x) fun h =>
          over bind s n body ts (xs ++ [x]) (hs ++ [h])
      let atLength (size : Nat) (xs n h p proof : Expr) := lib `atLength #[word (size * 8), xs, n, h, p, proof]
      let types := (if update then contents size else nat) :: rest.map fun
        | .inl (b, _) => word b
        | .inr (_, size, _) => contents size
      let contentsOver (body : Expr → Expr → List Expr → Expr) := lam `s state fun s => lam `n nat fun n =>
        let rec go : List Nat → List Expr → Expr
          | [], xs => body s n xs
          | size :: more, xs => lam (.num `ys xs.length) (contents size) fun x => go more (xs ++ [x])
        go ((if update then [size] else []) ++ sources.map (·.2.1)) []
      -- The other direction: `Input` gives the condition of the destination and of every source.
      let q := mkConst (fn ++ `MapLoop.Request)
      let get (i : Nat) (x : Expr) := Expr.proj (fn ++ `MapLoop.Request) i x
      let from_ := 3 + (lists - 1) + if update then 1 else 0
      let last := from_ + 3 * sources.length + numbers.length
      let count (x : Expr) := if lists == 0 then get 0 x else
        length ((if update then size else (sources.head?.map (·.2.1)).getD 0) * 8) (get 0 x)
      noMore fun bind pick => bind `E envType fun e => bind `s state fun s => bind `x q fun x =>
        bind `h (mkApp3 (mkConst name) e s x) fun h => pick (destination e s (count x))
          (lib `Destination.mk #[num size, num ptr, truth ends, num bound, e, s, count x,
            Expr.proj name 0 h, Expr.proj name 1 h, Expr.proj name 2 h, Expr.proj name last h])
      for (t, i) in sources.zipIdx do
        let at_ := i + if update then 1 else 0
        noMore fun bind pick => bind `E envType fun e => bind `s state fun s => bind `x q fun x =>
          bind `h (mkApp3 (mkConst name) e s x) fun h => pick (readable s (count x) t (get at_ x))
            (lib `Readable.mk #[num size, num ptr, count x, sourceMk t, s, get at_ x,
              if at_ == 0 then mkApp2 (mkConst ``Eq.refl [1]) nat (count x) else Expr.proj name (2 + at_) h,
              Expr.proj name (from_ + 3 * i) h, Expr.proj name (from_ + 3 * i + 1) h,
              Expr.proj name (from_ + 3 * i + 2) h])
      let form := if update then `Updates else `Writes
      pure { name := form, domain := arrows types (contents size)
             claim := fun kept f => lib form #[num size, own, num ptr, truth ends, num bound, truth back, these,
               num kept, contentsOver fun s n xs => cost n s xs, contentsOver fun s n xs => model f n s xs]
             proof := fun kept f p e s use => lam `n nat fun n => lam `t (destination e s n) fun t =>
               let direct (n t : Expr) (old : Option Expr) (xs hs : List Expr) :=
                 use #[request n s xs] #[whole e s n t old xs hs]
               if update then
                 lam `old (contents size) fun old =>
                 lam `len (mkApp3 (mkConst ``Eq [1]) nat (length (size * 8) old) n) fun len =>
                   let goal := lam `m nat fun m => all `u (destination e s m) fun _ => all `v (words s old) fun _ =>
                     over all s m (fun xs _ => final kept f p e s m xs) sources [old] []
                   let m := length (size * 8) old
                   mkApp (atLength size old n len goal <| lam `u (destination e s m) fun u =>
                     lam `v (words s old) fun v => over lam s m (direct m u (some v)) sources [old] []) t
               else match sources with
                 | [] => direct n t none [] []
                 | a :: more => lam `first (contents a.2.1) fun x => lam `have_ (readable s n a x) fun h =>
                   let goal := lam `m nat fun m => all `u (destination e s m) fun _ => all `v (readable s m a x) fun _ =>
                     over all s m (fun xs _ => final kept f p e s m xs) more [x] []
                   let m := length (a.2.1 * 8) x
                   mkApp2 (atLength a.2.1 x n (Expr.proj (claim ++ `Readable) 0 h) goal <|
                     lam `u (destination e s m) fun u => lam `v (readable s m a x) fun v =>
                       over lam s m (direct m u none) more [x] [v]) t h }
    | _, _ => fail unknown
  -- `Spec` begins with `shape = abi`. For any other shape it is false, and the library's claim would follow from it.
  let some (.defnInfo abi) := env.find? (fn ++ `abi) | fail s!"{r.symbol} has no abi. Report this to the tool owner"
  unless adds (mkApp3 (mkConst ``Eq [1]) abi.type r.shape (mkConst abi.name))
      (mkApp2 (mkConst ``Eq.refl [1]) abi.type r.shape) do
    fail (s!"{r.symbol}: the generated claim is about another shape than the certify line. " ++
      "Report this to the tool owner")
  let specFor (f : Expr) := mkApp3 (mkConst (fn ++ `Spec)) (mkConst (ns ++ `image)) r.shape f
  let region := `CertiFFI.Card.Walk.Region
  let code := mkConst (claim ++ `Code)
  let codes := mkApp3 (mkConst ``List.cons [0]) code own (others.getD (mkApp (mkConst ``List.nil [0]) code))
  let goal := if w.form == "calls" then
      { goal with note := s!", with {", ".intercalate (r.reaches.map (·.toString))} loaded" } else goal
  let entry := mkApp3 (mkConst (library ++ `Layout.pc)) (lib `Code.pc #[own]) (lib `Code.text #[own]) (num 0)
  for kept in [:19] do
    let type := all `f goal.domain fun f => all `spec (specFor f) fun _ => goal.claim kept f
    let proof := lam `f goal.domain fun f => lam `spec (specFor f) fun h => lam `plan planType fun p =>
      lam `E envType fun e => lam `s state fun s => lam `loaded (lib `Loaded #[p, e, codes]) fun l =>
      lam `safe (mkApp (mkConst (region ++ `Env.Safe)) e) fun a =>
      lam `det (mkApp (mkConst `CertiFFI.Card.Walk.OpStep.CodeDet) (mkApp (mkConst (region ++ `Env.code)) e)) fun d =>
      lam `at (mkApp3 (mkConst (region ++ `At)) e entry s) fun b =>
        goal.proof kept f p e s fun args conditions =>
          mkAppN (Expr.proj ``And 1 h) (#[p, e, s] ++ args ++ #[l, a, d, b] ++ conditions)
    if adds type proof then
      goal.check kept
      let model := mkConst r.model
      return ⟨s!"{goal.name}, keeps x{kept} to x30{goal.note}", goal.claim kept model,
        mkApp2 proof model (mkConst (layout ++ r.symbol ++ `certified))⟩
  fail (keptMessage r.symbol "does not give the claim of the library for its form")
where
  callTypes : Expr → Option (Expr × Expr × Expr)
    | .forallE _ _ (.forallE _ _ (.forallE _ plan (.forallE _ environment (.forallE _ state _ _) _) _) _) _ =>
      some (plan, environment, state)
    | _ => none
  natural : Expr → Option Nat
    | .lit (.natVal n) => some n
    | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
    | _ => none
  /-- The alignments of the tables, in the order of `Spec`. -/
  alignments (table : Name) : Expr → List Nat
    | .lam _ _ b _ => alignments table b
    | .app (.app (.const ``And _) _) b => alignments table b
    | .forallE _ t b _ =>
      let args := t.getAppArgs
      let here := if t.isAppOf (table ++ `InputAt) then args[4]?.bind natural
        else if t.isAppOf (table ++ `Input) then args[2]?.bind natural else none
      here.toList ++ alignments table b
    | _ => []
  /-- The number of steps that `Spec` writes out. -/
  runSteps (e : Expr) : Option Expr :=
    (e.find? fun x => x.isAppOfArity `CertiFFI.Card.Walk.Region.Run 4).bind fun x =>
      (natural x.getAppArgs[1]!).map mkRawNatLit
  arrayGoal (lib : Name → Array Expr → Expr) (num : Nat → Expr) (truth : Bool → Expr) (word contents : Nat → Expr)
      (length : Nat → Expr → Expr) (lam : Bind) (own state : Expr) (counted : IO (Expr × Expr))
      (own1 : Nat → Nat → Bool → Nat → IO (Expr → Expr → Expr → Expr)) (arrows : List Expr → Expr → Expr)
      (arg : Nat → Expr → Nat → Expr) (elements : Nat → Nat → Bool → Nat → Expr → Expr → Expr)
      (size ptr : Nat) (ends : Bool) (bound : Nat) (more : List Nat) (result : Nat)
      (calls : Option (Expr × Nat)) : IO Goal := do
    let made ← own1 size ptr ends bound
    let (c, type) ← counted
    let byLength := type matches .forallE _ (.const ``Nat _) _ _
    -- A caller counts from its state, too: `steps s xs` (call_paths `_array_statement`).
    let count := lam `s state fun s => lam `xs (contents size) fun xs =>
      if calls.isSome then mkApp2 c s xs else mkApp c (if byLength then length (size * 8) xs else xs)
    let value (f : Expr) : Expr := lam `s state fun s => lam `xs (contents size) fun xs =>
      mkAppN (mkApp f xs) (more.map fun reg => arg 64 s reg).toArray
    -- Both forms take the array and its condition. A caller's stack conditions and `Apart` stay as `Spec` has
    -- them: the kernel compares them with those of `ArrayCalls`.
    let proof : Nat → Expr → Expr → Expr → Expr → (Array Expr → Array Expr → Expr) → Expr :=
      fun _ _ _ _ s use => lam `xs (contents size) fun xs =>
      lam `h (elements size ptr ends bound s xs) fun h => use #[xs] #[made s xs h]
    let domain := arrows (contents size :: more.map fun _ => word 64) (word 64)
    return match calls with
      | none => { name := `Array, domain, proof
                  claim := fun kept f => lib `Array #[num size, own, num ptr, truth ends, num bound, num 64,
                    num kept, num result, count, value f] }
      | some (others, frame) => { name := `ArrayCalls, domain, proof,
                                  claim := fun kept f => lib `ArrayCalls #[num size, own, others, num ptr, truth ends, num bound,
                    num 64, num kept, num result, num frame, count, value f] }

/-- Every run without interruption does what the claim says of one run: a theorem that the kernel has checked. With a
limit on the number of instructions, or with the reason why the message shows none. -/
def always (env : Kernel.Environment) (name : Name) (c : Compared) :
    IO (Except String Limits.Limit × Kernel.Environment) := do
  let add (l : Limits.Limit) := env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type := l.type, value := l.proof }) none
  let why ← match ← (Limits.compute env (Limits.make c.claim c.proof)).toBaseIO with
    | .ok l => match add l with
      | .ok e => return (.ok l, e)
      | .error _ => pure "the kernel does not accept the limit"
    | .error e => pure e.toString
  match add (← Limits.compute env (Limits.unlimited c.claim c.proof)) with
  | .ok e => return (.error why, e)
  | .error _ => fail "the kernel does not accept that every run without interruption returns"

/-- The claim for calls that Linux interrupts: a theorem that the kernel has checked, or why there is none. `loaded` is the
generated proof that the code is loaded with this access plan, and the statement it must have. Without it the theorem
might say nothing. -/
def interruptible (env : Kernel.Environment) (name : Name) (c : Compared) (limit : Bool)
    (loaded : Option (Name × (Expr → Expr))) : IO (Except String Kernel.Environment) := do
  match ← (Limits.compute env (Limits.interrupted c.claim c.proof limit)).toBaseIO with
  | .error e => return .error e.toString
  | .ok l =>
    let add (env : Kernel.Environment) (name : Name) (type value : Expr) :=
      env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value }) none
    let .ok env := add env name l.type l.proof | return .error "the kernel does not accept it"
    let .forallE _ _ (.forallE _ _ (.forallE _ premise _ _) _) _ := l.type | return .error "unexpected conditions"
    let some (proof, statement) := loaded | return .error "no proof that the code is loaded with its access plan"
    match add env (name ++ `loaded) (statement (premise.lowerLooseBVars 1 1)) (mkConst proof) with
    | .ok env => return .ok env
    | .error _ => return .error "the access plan is not shown to be the one of the code"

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
  -- The author's file sees these two, and what they add to Lean was in force while it was read.
  for m in [ns ++ `Gen.Paths, ns ++ `Gen.Image] do checkEntries ns m
  -- Replay. Only modules outside this run are imported.
  let mods := [ns ++ `Gen.Paths, ns ++ `Gen.Image, ns ++ `Author, ns ++ `Gen.Cases, ns ++ `Gen.Witnesses]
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
    -- No name of the author may stand where the examples are written.
    if m == ns ++ `Gen.Cases &&
        imps.any fun i => ns.isPrefixOf i.module && i.module != ns ++ `Gen.Image then
      fail s!"{m} is not separate from the author module"
    for i in imps do
      if mods.contains i.module then continue
      if ns.isPrefixOf i.module then fail s!"unexpected module {i.module}"
      -- `checkEntries` has looked at the imports of the first two, and the author's are checked above.
      unless [ns ++ `Gen.Paths, ns ++ `Gen.Image, ns ++ `Author].contains m || (laterImports ns m).contains i.module do
        fail (s!"the generated module {m.componentsRev.head!} imports a module that this tool does not allow there " ++
          s!"({i.module}). This is a fault of the tool, not of your file. Report this to the tool owner")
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
  if asked.any fun r => r.scalar.isSome || r.widths.isSome then
    for m in [`CertiFFI.Card.Entry.CallSafety.Claim, `CertiFFI.Card.Entry.CallSafety.StepLimit,
        `CertiFFI.Card.Entry.CallSafety.InterruptedClaim, `CertiFFI.Card.Entry.InterruptedTwin] do
      imports := imports.push { module := m }
  -- Also if the generated modules do not import them: otherwise they could define these names themselves.
  if asked.any fun r => isStruct r.interface then
    for m in [`CertiFFI.Card.Entry.CallSafety.StructClaim, `CertiFFI.Card.Entry.CallSafety.StructCertify] do
      unless imports.any (·.module == m) do imports := imports.push { module := m }
  -- `Claim.ArrayCalls` and the `Satisfiable` statements of callers have a module of their own, below `Claim`.
  if asked.any fun r => r.widths.any (·.form == "calls") ||
      (match r.scalar with | some (_, _, reaches) => !reaches.isEmpty | none => false) then
    imports := imports.push { module := `CertiFFI.Card.Entry.CallSafety.ArrayCalls }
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
    if isStruct r.interface then
      checkStructModel library.toKernelEnv new r.model r.interface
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
  -- Theorems beside the certificates. Only their axioms count below.
  let mut plans := []
  -- The `satisfiable` theorems compared here, by name: the pass message names only these.
  let mut satisfied : List Name := []
  let mut certificates := #[]
  let mut claims := #[]
  -- Functions whose claim is the generator's text and was compared with nothing.
  let mut unclaimed := #[]
  let mut compared := #[]
  let mut limits := #[]
  -- For each function, whether there is a theorem about interrupted calls, or why not.
  let mut interrupted := #[]
  for r in asked do
    let fn := ns ++ layout ++ r.symbol
    -- `certify` begins its proof with the generated `prove`, by a short name. That theorem asks for more than `Spec`
    -- says, for instance that a position is in the array. Another theorem of this name would not ask for it.
    -- A proof of any other form is refused. A missing certificate is reported below.
    let mut claim? : Option Compared := none
    if let some cert := new[layout ++ r.symbol ++ `certified]? then
      -- Lean gives the proof of a theorem only with this option.
      let some proof := cert.value? (allowOpaque := true)
        | fail (s!"the tool finds no proof in {layout ++ r.symbol ++ `certified}. This is a fault of the tool, " ++
          "not of your file. Report this to the tool owner")
      unless proof.consumeMData.getAppFn.consumeMData.isConstOf (fn ++ `prove) do
        fail (s!"the proof of {layout ++ r.symbol ++ `certified} does not use the theorem {fn ++ `prove} that the tool " ++
          "generated for it. If a theorem of yours has a name that ends in `prove`, choose another name and run the " ++
          "tool again. Otherwise report this to the tool owner")
    checkProjections env fn r.interface
    if let some (address, words) := r.code then sameCode env ns fn r.symbol address words
    checkNamed r
    if let some (bits, result, reaches) := r.scalar then
      let c ← scalarClaim env ns layout asked r bits result reaches
      claims := claims.push s!"{r.symbol}: {c.text}"
      claim? := some c
    else if let some w := r.widths then
      match ← (impliedClaim env ns layout asked r w).toBaseIO with
      | .ok c =>
        claims := claims.push s!"{r.symbol}: {c.text}"
        claim? := some c
        compared := compared.push r.symbol
      | .error e =>
        unless toString e == noClaim r do throw e
        unclaimed := unclaimed.push (noClaim r)
    else
      unclaimed := unclaimed.push s!"{r.symbol}: {if isScalar r.interface then "scalar" else "other form"}"
    if isStruct r.interface then
      unless r.widths.isSome do fail s!"{r.symbol}: the request names no form for the structs. Report this to the tool owner"
      -- One example with every struct, and one for each choice of the `or null` arguments that are 0.
      let null := ((← IO.ofExcept (structHeader r.interface)).structs.filter (·.null)).length
      let needed := `structCase :: (List.range (2 ^ min null 8 - 1)).map fun i => Name.mkSimple s!"nullCase{i + 1}"
      unless r.cases == needed do
        fail (s!"{r.symbol}: the examples should be {", ".intercalate (needed.map (·.toString))}, but the request names " ++
          s!"{", ".intercalate (r.cases.map (·.toString))}. Report this to the tool owner")
      let some (address, _) := r.code
        | fail s!"the code of {r.symbol} was not compared with the program file. Report this to the tool owner"
      let proof := ns ++ `Concrete ++ r.symbol ++ `structCase ++ `satisfiable
      unless machine.contains proof do fail s!"{proof} is missing. Report this to the tool owner"
      let type ← IO.ofExcept (satisfiableClaim fn address r.interface)
      let name := `PageOneSatisfiable ++ proof
      match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := mkConst proof }) none with
      | .ok e =>
        env := e
        plans := name :: plans
      | .error _ => fail (s!"{proof} does not show that a call can meet all conditions of {r.symbol} with every struct " ++
          "present. Report this to the tool owner")
    -- A caller: one start state meets all premises of its claim, so that the claim is not empty. The statement is made
    -- here from the request. A `witnessed` alone could prove less.
    if let some (proof, type) := (← callerSatisfiable env ns layout asked r) then
      unless machine.contains proof do fail s!"{proof} is missing. Report this to the tool owner"
      let name := `PageOneSatisfiable ++ proof
      match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := mkConst proof }) none with
      | .ok e =>
        env := e
        plans := name :: plans
        satisfied := satisfied ++ [proof]
      | .error _ => fail (s!"{proof} does not show that one call of {r.symbol} can meet all conditions of its " ++
          "certificate. Report this to the tool owner")
    let cert := layout ++ r.symbol ++ `certified
    let model := mkConst r.model
    let spec := mkApp3 (mkConst (fn ++ `Spec)) (mkConst (ns ++ `image)) r.shape model
    let concrete := r.cases.map fun c =>
      let k := ns ++ `Concrete ++ r.symbol ++ c
      (k ++ `witnessed, mkApp2 (mkConst (k ++ `Result)) model (mkConst cert))
    -- The same model and the same interface as in the certificate.
    for (proof, type) in (cert, spec) :: concrete do
      let name := `PageOneAccepted ++ proof
      match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := mkConst proof }) none with
      | .ok e => env := e
      | .error _ => fail s!"{proof} does not state the result for {r.model}"
    -- The certificate holds. Every uninterrupted run then has a limit, in a theorem of its own.
    if let some c := claim? then
      let name := `PageOneAlways ++ cert
      let (found, e) ← always env name c
      env := e
      plans := name :: plans
      limits := limits.push <| match found with
        | .ok l => json% { symbol: $(r.symbol.toString), constant: $(l.a), each: $(l.b) }
        | .error why => json% { symbol: $(r.symbol.toString), why: $(why) }
      -- What holds when Linux interrupts the call. Without this theorem the certificate still counts.
      let plan := if machine.contains (fn ++ `jointPlan) then fn ++ `linked else fn ++ `loaded
      let uses := if machine.contains plan then new[plan]? else none
      let name := `PageOneInterrupted ++ cert
      match ← interruptible env name c (found matches .ok _) (uses.map fun u => (plan, planStatement ns layout asked u.type)) with
      | .ok e =>
        env := e
        plans := name :: (name ++ `loaded) :: plans
        interrupted := interrupted.push (json% { symbol: $(r.symbol.toString) })
      | .error why => interrupted := interrupted.push (json% { symbol: $(r.symbol.toString), why: $(why) })
    proofs := proofs ++ cert :: concrete.map (·.1)
    certificates := certificates.push (json% { "theorem": $(cert.toString), "model": $(r.model.toString) })
  -- One walk covers all of them. Every axiom in the union must be allowed.
  -- The author's unused lemmas are included, so no `sorry` can sit beside a pass.
  let mine := new.fold (init := []) fun l n ci =>
    if machine.contains n || ci.isUnsafe || ci.isPartial then l else n :: l
  let (axioms, below) ← match axiomsBelow env (proofs.map (`PageOneAccepted ++ ·) ++ plans ++ mine) with
    | .ok r => pure r
    | .error e => fail e
  for x in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains x do
      fail s!"the certificate, its witnesses or the author file depend on axiom {x}"
  -- `impliedClaim` and `scalarClaim` show that `Spec` asks the same of the caller as the claim of the library. If no call with an
  -- element could meet the conditions of `Spec`, every model would pass.
  for r in asked do
    let cert := layout ++ r.symbol ++ `certified
    let body := new[ns ++ layout ++ r.symbol ++ `Spec]?.bind (·.value?) |>.map (·.beta #[mkConst (ns ++ `image), r.shape, mkConst r.model])
    let some (``And, #[_, conditions]) := body.map (·.getAppFnArgs) | fail s!"{r.symbol}.Spec has no conditions. Report this to the tool owner"
    let calls := r.cases.map fun c => (ns ++ `Concrete ++ r.symbol ++ c ++ `witnessed, exampleCall env ns r cert conditions c)
    if compared.contains r.symbol && !calls.any (fun (_, call) => call matches some (_, true)) then
      fail (s!"{r.symbol}: no example shows that a call with at least one element in each array can meet the conditions of the " ++
        "certificate, so it might cover no such call at all. The tool makes these examples itself. Check the sizes in the certify line. " ++
        "If they are right, this is a fault of the tool, not of your file. Report this to the tool owner")
    for (proof, call) in calls do
      let some (type, _) := call
        | fail (s!"the example {proof} is not a call that meets the conditions of the certificate. This is a fault of the tool, " ++
          "not of your file. Report this to the tool owner")
      -- `Result` is the generator's text and could say less.
      unless (env.addDeclCore 0 0 (.thmDecl { name := `PageOneExample, levelParams := [], type, value := mkConst proof }) none).toBool do
        fail (s!"the example {proof} does not state what the certificate says of its call. This is a fault of the tool, not of " ++
          "your file. Report this to the tool owner")
  return .mkObj [("certificates", toJson certificates), ("replayed", new.size),
    ("theorems", toJson (proofs.map (·.toString))), ("constants", below),
    ("satisfiable", toJson (satisfied.map (·.toString))),
    ("axioms", toJson (axioms.map (·.toString))),
    ("claims", toJson claims), ("unclaimed", toJson unclaimed), ("limits", toJson limits),
    ("interrupted", toJson interrupted),
    ("code", toJson ((asked.filter (·.code.isSome)).map (·.symbol.toString)))]

/-! ## Functions that write a struct: the whole statement is built from the request

Not fully reviewed: only the author has examined how the author file is read, and how the types module and the request are treated.

The generated theorem `certified` has the type `Certified ...` of the library. Here this type is written once more, from the
request alone, and the kernel compares the two. From the generated modules come only the listing (compared with the program file),
the number of steps and `kept`. The last two stand in the statement, so they cannot be wrong; `named` limits what they look at. -/

def memoryKinds : Name := claimKinds ++ `Memory

structure NumberView where
  name : String
  reg : Nat
  bits : Nat

/-- An array whose pointer and length are fields of a struct of the header. -/
structure PointedView where
  name : String
  size : Nat
  block : Nat
  pointer : Nat
  length : Nat
  lengthSize : Nat
  use : String

/-- What `requires` may compare, read as natural numbers. -/
inductive Term where
  | field (arg field : String)
  | number (arg : String)
  | const (n : Nat)

inductive Condition where
  | yes
  | and (a b : Condition)
  | le (x y : Term)
  | lt (x y : Term)

structure WriteHeader where
  /-- Name of the argument, `update` or `read`, and the struct. -/
  structs : List (String × String × StructView)
  arrays : List PointedView
  numbers : List NumberView
  /-- Register and bits. `none` is `void`. -/
  result : Option (Nat × Nat)
  condition : Condition
  disjoint : List (String × String)
  /-- The names of all arguments as the certify line lists them. The model takes them in this order. -/
  order : List String

/-- The parts of a JSON object, by name. A part that is missing or that this version does not know is refused by its name, so nothing in a
request can be overlooked. -/
def parts (what : String) (j : Json) (names : List String) : Except String (String → Json) := do
  let .obj all := j | throw s!"{what} is not an object. Report this to the tool owner"
  for (n, _) in all.toList do
    unless names.contains n do throw s!"{what}: this version does not know the part `{n}`. Report this to the tool owner"
  for n in names do
    unless all.contains n do throw s!"{what}: the part `{n}` is missing. Report this to the tool owner"
  return fun n => (all.get? n).getD .null

partial def readTerm : Json → Except String Term
  | .arr #[.str "field", .str a, .str f] => return .field a f
  | .arr #[.str "number", .str a] => return .number a
  | .arr #[.str "const", n] => return .const (← n.getNat?)
  | _ => throw "invalid term in `requires`. Report this to the tool owner"

partial def readCondition : Json → Except String Condition
  | .arr #[.str "true"] => return .yes
  | .arr #[.str "and", a, b] => return .and (← readCondition a) (← readCondition b)
  | .arr #[.str "le", x, y] => return .le (← readTerm x) (← readTerm y)
  | .arr #[.str "lt", x, y] => return .lt (← readTerm x) (← readTerm y)
  | _ => throw "invalid condition in `requires`. Report this to the tool owner"

/-- Read the header part of a request: the memory areas, the numbers, the condition and the result, all by name. What
`Works.headerSound` cannot see is refused here: names used twice, a number in the register of a pointer, a pair without `disjoint`. -/
def writeHeader (interface : Json) : Except String WriteHeader := do
  let bad (what : String) := s!"{what}. Report this to the tool owner"
  let list (j : Json) : Except String (List Json) := return (← j.getArr?).toList
  let get ← parts "the header" interface ["structs", "arrays", "numbers", "order", "overlap", "requires", "result", "stack", "ends"]
  unless get "stack" == .num 0 do throw (bad "this version takes no function with a stack frame")
  unless get "ends" == .str "counted" do throw (bad "this version takes only functions with a known number of steps")
  let sizes : List (String × Nat) := [("U8", 1), ("U16", 2), ("U32", 4), ("U64", 8)]
  let used (name : String) (j : Json) : Except String String := do
    let use ← j.getStr?
    unless use == "update" || use == "read" do throw (bad s!"{name}: use {use} is not supported")
    return use
  let register (name : String) (j : Json) : Except String Nat := do
    let .arr #[.str "reg", r] := j | throw (bad s!"{name}: this version takes only a pointer in a register")
    r.getNat?
  let structs ← (← list (get "structs")).mapM fun j => do
    let one ← parts "a struct" j ["name", "type", "use", "at", "size", "align", "null", "fields"]
    let name ← (one "name").getStr?
    let fields ← (← list (one "fields")).mapM fun j => do
      let f ← parts s!"a field of {name}" j ["name", "type", "offset", "size", "count"]
      return Json.arr #[.str "StructField.mk", f "name", f "type", f "offset", f "size", f "count"]
    -- The reader of the read-only structs checks names, types and sizes of the fields.
    let old (type : String) (xs : List Json) := Json.arr (#[.str "list", .str type] ++ xs.toArray)
    let h ← structHeader (.arr #[.str "StructShape.mk", old "StructArg" [.arr #[.str "StructArg.mk", one "type", one "size", one "align",
      old "StructField" fields, toJson (← register name (one "at")), one "null"]], old "pair" [], .num 64, .num 0, .num 0])
    let [s] := h.structs | throw (bad "invalid written struct")
    unless (s.fields.map (·.name)).eraseDups.length == s.fields.length do throw (bad s!"struct {s.name} has two fields of one name")
    return (name, ← used name (one "use"), s)
  let [(owner, use, s)] := structs | throw (bad "this version takes exactly one struct")
  let arrays ← (← list (get "arrays")).mapM fun j => do
    let one ← parts "an array" j ["name", "element", "use", "at", "length"]
    let name ← (one "name").getStr?
    let type ← (one "element").getStr?
    let some size := sizes.lookup type | throw (bad s!"{name}: elements of type {type} are not supported")
    let field (what : String) (j : Json) : Except String FieldView := do
      let .arr #[.str "field", .str a, .str f] := j | throw (bad s!"{name}: this version takes the {what} of an array only from a field")
      unless a == owner do throw (bad s!"{name}: no such struct")
      let some g := s.fields.find? (·.name == f) | throw (bad s!"{name}: {a} has no field {f}")
      return g
    let pointer ← field "address" (one "at")
    let length ← field "length" (one "length")
    unless pointer.type == "U64" && pointer.count == 1 do throw (bad s!"{name}: no U64 field of {s.name} holds its address")
    unless length.type.startsWith "U" && length.count == 1 do throw (bad s!"{name}: no unsigned field of {s.name} holds its length")
    return { name, size, block := 0, pointer := pointer.offset, length := length.offset, lengthSize := length.size, use := ← used name (one "use") : PointedView }
  if arrays.length > 1 then throw (bad "this version takes at most one array")
  if s.null && !arrays.isEmpty then throw s!"{owner}: `or null` beside an array is not supported yet"
  let numbers ← (← list (get "numbers")).mapM fun j => do
    let one ← parts "a number" j ["name", "reg", "bits"]
    let name ← (one "name").getStr?
    let n : NumberView := { name, reg := ← (one "reg").getNat?, bits := ← (one "bits").getNat? }
    unless n.reg < 8 && [8, 16, 32, 64].contains n.bits do throw (bad s!"{name}: invalid register or width")
    return n
  -- One register, one meaning. `headerSound` does not see the numbers of the header.
  let registers := s.reg :: numbers.map (·.reg)
  unless registers.eraseDups.length == registers.length do throw (bad "two arguments in one register")
  let names := owner :: arrays.map (·.name) ++ numbers.map (·.name)
  unless names.eraseDups.length == names.length do throw (bad "two arguments of one name")
  let result ← match get "result" with
    | .arr #[] => pure none
    | .arr #[.arr #[.str "bits", reg, bits]] => do
      let bits ← bits.getNat?
      unless [8, 16, 32, 64].contains bits do throw (bad "invalid width of the result")
      pure (some (← reg.getNat?, bits))
    | _ => throw (bad "this version does not know this kind of result")
  unless use == "update" || arrays.any (·.use == "update") do throw (bad "nothing in this certify line is written")
  let pairs ← (← list (get "overlap")).mapM fun
    | .arr #[.str "disjoint", .str a, .str b] => return (a, b)
    | _ => throw (bad "this version knows only `disjoint` for two areas")
  -- Struct and array share no byte, or the claim is silent. The reader of the certify line must see the word.
  for a in arrays do
    if use == "update" || a.use == "update" then
      unless pairs.contains (owner, a.name) || pairs.contains (a.name, owner) do throw s!"write `disjoint {owner} {a.name}` in the certify line"
  for (a, b) in pairs do
    unless names.contains a && names.contains b && a != b && !(numbers.any fun n => n.name == a || n.name == b) do
      throw (bad s!"`disjoint {a} {b}` does not name two areas")
  let condition ← readCondition (get "requires")
  let known : Term → Except String Unit
    | .field a f => unless a == owner && s.fields.any (fun g => g.name == f && g.type.startsWith "U" && g.count == 1) do
        throw s!"`requires` names {a}.{f}, which is no single unsigned field of the certify line"
    | .number a => unless numbers.any (·.name == a) do throw s!"`requires` names {a}, which is no number of the certify line"
    | .const _ => pure ()
  let rec walk : Condition → Except String Unit
    | .yes => pure ()
    | .and a b => do walk a; walk b
    | .le x y | .lt x y => do known x; known y
  walk condition
  if s.null && !(condition matches .yes) then throw s!"{owner}: `or null` beside `requires` is not supported yet"
  let order ← (← list (get "order")).mapM (·.getStr?)
  unless order.length == names.length && names.all order.contains do throw (bad "the order of the arguments does not name each argument once")
  return { structs, arrays, numbers, result, condition, disjoint := pairs, order }

/-- The constant expressions of one header. `s`, `xs` and `ys` are the state, the structs and the arrays at the call. -/
structure WriteTerms where
  blocks : Expr
  arrays : Expr
  answer : Expr
  /-- `fun s xs ys => ...` with these types. -/
  over : Expr → (Expr → Expr → Expr → Expr) → Expr
  /-- The condition of the header. -/
  allowed : Expr → Expr → Expr → Expr
  /-- What the model returns for the arguments of the header. -/
  returned : Expr → Expr → Expr → Expr
  /-- The value for the claim, made of `returned`. -/
  value : Expr → Expr → Expr → Expr
  /-- For each written area its name and: the model changes it. -/
  changes : List (String × (Expr → Expr → Expr → Expr))
  /-- Types of the model's arguments and of its result. A struct is `T` for `T` of the header. -/
  domain : List Expr
  range : Expr

def writeTerms (h : WriteHeader) (model : Expr) : WriteTerms := Id.run do
  let lib (n : Name) (args : Array Expr) := mkAppN (mkConst (memoryKinds ++ n)) args
  let num := mkRawNatLit
  let nat := mkConst ``Nat
  let word (n : Nat) := mkApp (mkConst ``BitVec) (num n)
  let no := mkConst ``false
  let yesNo (b : Bool) := if b then mkConst ``true else no
  let use (u : String) := lib (`Use ++ u.toName) #[]
  let place (reg : Nat) := lib `Place.reg #[num reg]
  let parts (s : StructView) := listTerm (lib `Part #[]) <| s.fields.map fun f =>
    lib `Part.mk #[num f.offset, num f.size, num f.count, mkApp (mkConst ``List.nil [0]) (mkApp2 (mkConst ``Prod [0, 0]) nat nat)]
  let block := lib `Block #[]
  let blockTerms := h.structs.map fun (_, u, s) =>
    lib `Block.mk #[place s.reg, num s.size, num s.align, parts s, use u, yesNo s.null, no]
  let arrayType := lib `ArrayArg #[]
  let arrayTerms := h.arrays.map fun a =>
    let base := place ((h.structs[a.block]?.map (·.2.2.reg)).getD 0)
    lib `ArrayArg.mk #[num a.size, lib `Place.stored #[base, num a.pointer],
      lib `Length.stored #[base, num a.length, num a.lengthSize], use a.use]
  let blocks := listTerm block blockTerms
  let arrays := listTerm arrayType arrayTerms
  let proj (i : Nat) (e : Expr) := Expr.proj ``Prod 0 (i.repeat (fun e => Expr.proj ``Prod 1 e) e)
  let row (s : StructView) := mkConst s.name.toName
  -- With `or null` the model takes and returns an `Option`. `none` is the NULL pointer.
  let given (s : StructView) := if s.null then mkApp (mkConst ``Option [0]) (row s) else row s
  let elements (a : PointedView) := mkApp (mkConst ``List [0]) (word (a.size * 8))
  let arg (n : NumberView) (s : Expr) := mkAppN (mkConst (claimKinds ++ `arg)) #[num n.bits, s, num n.reg]
  let inOrder (all : List (String × Expr)) := h.order.filterMap (List.lookup · all)
  let returned (s xs ys : Expr) := mkAppN model <| (inOrder <| (h.structs.map (·.1)).zipIdx.map (fun (n, i) => (n, proj i xs)) ++
    (h.arrays.map (·.name)).zipIdx.map (fun (n, i) => (n, proj i ys)) ++ h.numbers.map fun n => (n.name, arg n s)).toArray
  -- What comes back: the number, each written struct, each written array. One thing alone stands without a pair.
  let back := (h.result.toList.map fun (_, bits) => word bits) ++
    ((h.structs.filter (·.2.1 == "update")).map fun (_, _, s) => given s) ++ ((h.arrays.filter (·.use == "update")).map elements)
  let count := back.length
  let piece (i : Nat) (t : Expr) := if count == 1 then t else
    let rest := i.repeat (fun e => Expr.proj ``Prod 1 e) t
    if i + 1 == count then rest else Expr.proj ``Prod 0 rest
  let range := match back.reverse with
    | [] => mkConst ``Unit
    | last :: before => before.foldl (fun rest t => mkApp2 (mkConst ``Prod [0, 0]) t rest) last
  let unit := mkConst ``Unit.unit
  let answer := match h.result with
    | none => lib `Answer.void #[]
    | some (reg, bits) => lib `Answer.bits #[num reg, num 0, num bits]
  let first := if h.result.isSome then 1 else 0
  -- The nested pairs that `Outs` and `Results` ask for: a value for each written area, `()` for the others.
  let nest (type : Expr → Expr) (list : List Expr → Expr) (head : Expr → Expr) (all : List (Expr × Option Nat)) (t : Expr) : Expr :=
    let rec go : List (Expr × Option Nat) → Expr
      | [] => unit
      | (b, i) :: more => mkApp4 (mkConst ``Prod.mk [0, 0]) (head b) (type (list (more.map (·.1))))
          ((i.map (piece · t)).getD unit) (go more)
    go all
  let mut at_ := first
  let mut blockPlaces := []
  for ((_, u, _), b) in h.structs.zip blockTerms do
    blockPlaces := blockPlaces ++ [(b, if u == "update" then some at_ else none)]
    if u == "update" then at_ := at_ + 1
  let mut arrayPlaces := []
  for (a, b) in h.arrays.zip arrayTerms do
    arrayPlaces := arrayPlaces ++ [(b, if a.use == "update" then some at_ else none)]
    if a.use == "update" then at_ := at_ + 1
  let backOf (use null : Expr) (type : Expr) := lib `Back #[use, null, type]
  let outs (t : Expr) := nest (fun l => lib `Outs #[l]) (listTerm block)
    (fun b => backOf (b.getArg! 4) (b.getArg! 5) (lib `Contents #[b.getArg! 3])) blockPlaces t
  let results (t : Expr) := nest (fun l => lib `Results #[l]) (listTerm arrayType)
    (fun a => backOf (a.getArg! 3) no (mkApp (mkConst ``List [0]) (mkApp (mkConst ``BitVec)
      (mkApp6 (mkConst ``HMul.hMul [0, 0, 0]) nat nat nat (mkApp2 (mkConst ``instHMul [0]) nat (mkConst ``instMulNat)) (a.getArg! 0) (num 8))))) arrayPlaces t
  let pair (a b x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) a b x y
  let outsType := lib `Outs #[blocks]
  let resultsType := lib `Results #[arrays]
  let value (s xs ys : Expr) :=
    let t := returned s xs ys
    pair (lib `Answer.Value #[answer]) (mkApp2 (mkConst ``Prod [0, 0]) outsType resultsType) (if h.result.isSome then piece 0 t else unit)
      (pair outsType resultsType (outs t) (results t))
  let term (s xs : Expr) : Term → Expr
    | .const n => num n
    | .number a => match h.numbers.find? (·.name == a) with
      | some n => mkApp2 (mkConst ``BitVec.toNat) (num n.bits) (arg n s)
      | none => num 0
    | .field a f => ((List.range h.structs.length).zip h.structs |>.findSome? fun (i, name, _, t) =>
        if name != a then none else (t.fields.find? (·.name == f)).map fun g =>
          mkApp2 (mkConst ``BitVec.toNat) (num (g.size * 8)) (mkApp (mkConst (t.name.toName ++ f.toName)) (proj i xs))).getD (num 0)
  let rec holds (s xs : Expr) : Condition → Expr
    | .yes => mkConst ``True
    | .and a b => mkApp2 (mkConst ``And) (holds s xs a) (holds s xs b)
    | .le x y => mkApp4 (mkConst ``LE.le [0]) nat (mkConst ``instLENat) (term s xs x) (term s xs y)
    | .lt x y => mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) (term s xs x) (term s xs y)
  let differ (type a b : Expr) := mkApp3 (mkConst ``Ne [1]) type a b
  let equal (type a b : Expr) := mkApp3 (mkConst ``Eq [1]) type a b
  let mut changes := []
  for ((name, _, t), (_, place), i) in h.structs.zip (blockPlaces.zipIdx) do
    if let some k := place then
      changes := changes ++ [(name, fun s xs ys =>
        let new := piece k (returned s xs ys)
        let one (new old : Expr) (f : FieldView) :=
          let type := if f.count == 1 then word (f.size * 8) else mkApp2 (mkConst ``Vector [0]) (word (f.size * 8)) (num f.count)
          let get := mkConst (t.name.toName ++ f.name.toName)
          differ type (mkApp get new) (mkApp get old)
        let some_ (new old : Expr) := match (t.fields.map (one new old)).reverse with
          | [] => mkConst ``False
          | last :: before => before.foldl (fun rest e => mkApp2 (mkConst ``Or) e rest) last
        if !t.null then some_ new (proj i xs) else
          -- The struct is there before and after the call, and a field differs.
          let isSome (e : Expr) (x : Expr) := equal (given t) e (mkApp2 (mkConst ``Option.some [0]) (row t) x)
          let there (name : Name) (body : Expr → Expr) := mkApp2 (mkConst ``Exists [1]) (row t) (under mkLambda name (row t) body)
          there `x fun x => there `y fun y => mkApp2 (mkConst ``And) (isSome (proj i xs) x) (mkApp2 (mkConst ``And) (isSome new y) (some_ y x)))]
  for (a, (_, place), i) in h.arrays.zip (arrayPlaces.zipIdx) do
    if let some k := place then
      changes := changes ++ [(a.name, fun s xs ys => differ (elements a) (piece k (returned s xs ys)) (proj i ys))]
  return {
    blocks, arrays, answer, value, returned, range, changes
    allowed := fun s xs _ => holds s xs h.condition
    domain := inOrder <| h.structs.map (fun (n, _, s) => (n, given s)) ++ h.arrays.map (fun a => (a.name, elements a)) ++
      h.numbers.map fun n => (n.name, word n.bits)
    over := fun state body => under mkLambda `s state fun s => under mkLambda `xs (lib `Ins #[blocks]) fun xs =>
      under mkLambda `ys (lib `Rows #[arrays]) fun ys => body s xs ys }

/-- The names that the layout line gives for one struct, each with its type and value. -/
def structNames (s : StructView) : List (Name × Expr × Expr × String) := Id.run do
  let num := mkRawNatLit
  let nat := mkConst ``Nat
  let word (f : FieldView) := mkApp (mkConst ``BitVec) (num (f.size * 8))
  let vector (f : FieldView) := mkApp2 (mkConst ``Vector [0]) (word f) (num f.count)
  let part := mkConst (memoryKinds ++ `Part)
  let ranges := mkApp2 (mkConst ``Prod [0, 0]) nat nat
  let parts (fs : List FieldView) := listTerm part <| fs.map fun f =>
    mkApp4 (mkConst (memoryKinds ++ `Part.mk)) (num f.offset) (num f.size) (num f.count) (mkApp (mkConst ``List.nil [0]) ranges)
  let contents (fs : List FieldView) := mkApp (mkConst (memoryKinds ++ `Contents)) (parts fs)
  let row := s.name.toName
  let dom := contents s.fields
  let type (f : FieldView) := if f.count == 1 then word f else vector f
  -- A plain field is element 0 of a vector with one element. An array field is the vector itself.
  let wrap (f : FieldView) (v : Expr) := if f.count != 1 then v else
    let list := mkApp3 (mkConst ``List.cons [0]) (word f) v (mkApp (mkConst ``List.nil [0]) (word f))
    mkApp4 (mkConst ``Vector.mk [0]) (word f) (num 1) (mkApp2 (mkConst ``Array.mk [0]) (word f) list)
      (mkApp2 (mkConst ``Eq.refl [1]) nat (num 1))
  let held (i : Nat) (x : Expr) := Expr.proj ``Prod 0 (i.repeat (fun e => Expr.proj ``Prod 1 e) x)
  let build (values : List (FieldView × Expr)) : Expr :=
    let rec go : List (FieldView × Expr) → Expr
      | [] => mkConst ``Unit.unit
      | (f, v) :: more => mkApp4 (mkConst ``Prod.mk [0, 0]) (vector f) (contents (more.map (·.1))) v (go more)
    go values
  let mut out := [(row ++ `parts, mkApp (mkConst ``List [0]) part, parts s.fields, "the list of places"),
    (row, mkSort 1, dom, "the contents")]
  for (f, i) in s.fields.zipIdx do
    let get := under mkLambda `x dom fun x => if f.count != 1 then held i x else
      mkApp4 (mkConst ``Vector.get [0]) (word f) (num 1) (held i x)
        (mkApp3 (mkConst ``Fin.mk) (num 1) (num 0) (mkApp (mkConst ``Nat.zero_lt_succ) (num 0)))
    out := out ++ [(row ++ f.name.toName, mkForall `x .default dom (type f), get, s!"the field at offset {f.offset}")]
    let set := under mkLambda `x dom fun x => under mkLambda `v (type f) fun v =>
      build (s.fields.zipIdx.map fun (g, j) => (g, if i == j then wrap f v else held j x))
    out := out ++ [(row ++ Name.mkSimple s!"with_{f.name}", mkForall `x .default dom (mkForall `v .default (type f) dom), set,
      s!"the struct with a new {f.name}")]
  -- `T.of` takes the fields in order.
  let var (i : Nat) := mkFVar ⟨.num `PageOneField i⟩
  let all := build (s.fields.zipIdx.map fun (f, i) => (f, wrap f (var i)))
  let bind (b : Name → BinderInfo → Expr → Expr → Expr) (e : Expr) :=
    s.fields.zipIdx.foldr (fun (f, i) e => b `v .default (type f) (e.abstract #[var i])) e
  return out ++ [(row ++ `of, bind mkForall dom, bind mkLambda all, "the struct made of all fields")]

/-- Each name of the layout line means what the request says. `Buf.with_len` that sets another field would change the model
that the user reads. -/
def checkWrittenStructs (env : Kernel.Environment) (h : WriteHeader) : IO Unit := do
  for (_, _, s) in h.structs do
    for (name, type, value, what) in structNames s do
      let some (.defnInfo _) := env.find? name | fail s!"{name} is missing in the generated types. Report this to the tool owner"
      let level := if name == s.name.toName then Level.succ (.succ .zero) else .succ .zero
      let same := mkApp3 (mkConst ``Eq [level]) type (mkConst name) value
      match env.addDeclCore 0 0 (.thmDecl { name := `PageOneProjection ++ name, levelParams := [], type := same
                                            value := mkApp2 (mkConst ``Eq.refl [level]) type value }) none with
      | .ok _ => pure ()
      | .error _ => fail s!"{name} is not {what} of struct {s.name}. Report this to the tool owner"

/-- The model once more, with every struct as an unknown type and only the names of the layout line on it. A model that takes a
struct apart in another way has no type then. The definitions of the author are taken as they are. -/
def checkWrittenModel (library : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (model : Name) (h : WriteHeader) : IO Unit := do
  let mut names : Std.HashMap Name ConstantInfo := {}
  for (_, _, s) in h.structs do
    let row := s.name.toName
    let unknown (name : Name) (type : Expr) := ConstantInfo.axiomInfo { name, levelParams := [], type, isUnsafe := false }
    for (name, type, _, _) in structNames s do
      if name == row ++ `parts then continue
      let dom := match type with | .forallE _ d _ _ => some d | _ => none
      let contents := (structNames s).findSome? fun (n, _, v, _) => if n == row then some v else none
      -- The contents, written out, become the unknown type.
      let type := match contents, dom with
        | some c, _ => type.replace fun e => if e == c then some (mkConst row) else none
        | none, _ => type
      names := names.insert name (unknown name type)
  let mut used := names
  let mut todo := [model]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if used.contains n then continue
    let some ci := new[n]? | continue
    used := used.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
  let why := s!"the model {model} does not use the structs as the certify line declares them. It takes the arguments in the order of the " ++
    "certify line and returns the number, then each written struct, then each written array. A field is read by its name, for " ++
    "example b.len, and changed with b.with_len. With `or null` the struct is an Option"
  let env ← match ← (library.replay used).toBaseIO with
    | .ok env => pure env
    | .error e => fail s!"{why} ({e})"
  let t := writeTerms h (mkConst model)
  match env.addDeclCore 0 0 (.defnDecl { name := `PageOneModel, levelParams := [], type := t.domain.foldr (mkForall `x .default) t.range
                                         value := mkConst model, hints := .opaque, safety := .safe }) none with
  | .ok _ => pure ()
  | .error _ => fail why

/-- Address, instruction words and widths of the listing against the program file. The kernel computes both sides. -/
def sameWords (env : Kernel.Environment) (fn symbol : Name) (address : Nat) (words : List Nat) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let type (w : Nat) := mkApp (mkConst ``BitVec) (mkRawNatLit w)
  let listing := mkConst (fn ++ `listing)
  let text (field : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ field)) listing
  let all := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Nat) (type 32) (text `words) (mkApp (mkConst ``List.range) (text `count))
  let list := listTerm (type 32) (words.map (bits 32))
  let lists := mkApp (mkConst ``List [0]) (type 32)
  let test := mkApp4 (mkConst ``instDecidableEqList [0]) (type 32) (mkApp (mkConst ``instDecidableEqBitVec) (mkRawNatLit 32)) all list
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let entry := mkApp3 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.pc) (bits 64 address) listing (mkRawNatLit 0)
  let differ (what : String) := s!"the {what} of {symbol} in the generated listing and in the program file differ"
  let rows := mkApp2 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.rowsOK) listing (mkConst (fn ++ `width))
  for (what, type, left, right, value) in [
      (differ "address", type 64, entry, bits 64 address, mkApp2 (mkConst ``Eq.refl [1]) (type 64) (bits 64 address)),
      (differ "instructions", lists, all, list, mkApp3 (mkConst ``of_decide_eq_true) (mkApp3 (mkConst ``Eq [1]) lists all list) test yes),
      (s!"a decoded row of {symbol} in the generated listing does not fit its word", mkConst ``Bool, rows, mkConst ``true, yes)] do
    match env.addDeclCore 0 0 (.thmDecl { name := `PageOneCode, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) type left right, value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"{what}. Report this to the tool owner"

/-- What was accepted for one function that writes. -/
structure Written where
  kept : Nat
  /-- For each written area: is there a covered call in which the model changes it? -/
  changes : List (String × Bool)
  /-- The claim about runs without interruption, with its proof, and the functions whose code it speaks about. -/
  works : Compared
  functions : Expr

/-- The two kinds of statements, from the header, the model and the code of the program file. `kept` and `steps` are the only
parts that the generated theorem chooses. -/
def acceptWritten (env : Kernel.Environment) (new : Std.HashMap Name ConstantInfo) (fn : Name) (r : Request) (h : WriteHeader) :
    IO (Kernel.Environment × Written × List Name) := do
  let some (address, words) := r.code | fail s!"the code of {r.symbol} was not compared with the program file. Report this to the tool owner"
  sameWords env fn r.symbol address words
  checkWrittenStructs env h
  let lib (n : Name) (args : Array Expr) := mkAppN (mkConst (memoryKinds ++ n)) args
  let num := mkRawNatLit
  let nat := mkConst ``Nat
  let none_ (type : Expr) := mkApp (mkConst ``List.nil [0]) type
  let prod (a b : Expr) := mkApp2 (mkConst ``Prod [0, 0]) a b
  let some (.defnInfo arg) := env.find? (claimKinds ++ `arg) | fail "the library has no Claim.arg. Report this to the tool owner"
  let .forallE _ _ (.forallE _ state _ _) _ := arg.type | fail "unexpected type of Claim.arg. Report this to the tool owner"
  let t := writeTerms h (mkConst r.model)
  let cert := fn ++ `certified
  let some (.thmInfo made) := new[cert]? | fail s!"{cert} is missing or no theorem. Report this to the tool owner"
  let stated := made.type.consumeMData
  unless stated.isAppOfArity (memoryKinds ++ `Certified) 17 do fail s!"{cert} is not a certificate of the library. Report this to the tool owner"
  let some kept := natural (stated.getArg! 7) | fail s!"{cert} does not name the first kept register as a number. Report this to the tool owner"
  unless kept ≤ 18 do fail s!"{cert} keeps too few registers: x18 to x30 belong to the caller. Report this to the tool owner"
  let code := codeTerm fn address
  let codeType := mkConst (claimKinds ++ `Code)
  let inputs := none_ (lib `RegBits #[])
  let meet := none_ (prod nat (prod nat (lib `Meet #[])))
  let ranges := mkApp (mkConst ``List [0]) (prod nat nat)
  let anyOf := none_ (prod (prod nat (prod nat nat)) ranges)
  let shifts := none_ (prod (lib `Root #[]) (prod nat nat))
  let zero := t.over state fun _ _ _ => num 0
  let stepType := under mkForall `s state fun _ => under mkForall `xs (lib `Ins #[t.blocks]) fun _ =>
    under mkForall `ys (lib `Rows #[t.arrays]) fun _ => nat
  let steps := mkApp2 (mkConst ``Option.some [0]) stepType (mkConst (fn ++ `steps))
  let args := #[code, none_ codeType, t.blocks, t.arrays, inputs, meet, mkConst ``false, num kept, t.answer, inputs,
    anyOf, shifts, t.over state t.allowed, zero, num 0, steps, t.over state t.value]
  let statement := lib `Certified args
  -- `Works` takes the same arguments without `anyOf`, `shifts` and `maxStack`.
  let works : Compared := { text := s!"{fn}", claim := lib `Works (args[:10] ++ args[12:14] ++ args[15:]).toArray
                            proof := mkApp (lib (`Certified ++ `works) args) (mkConst cert) }
  let accept (env : Kernel.Environment) (proof : Name) (type : Expr) (why : String) : IO (Kernel.Environment × Name) := do
    let name := `PageOneAccepted ++ proof
    match env.addDeclCore 0 0 (.thmDecl { name, levelParams := [], type, value := mkConst proof }) none with
    | .ok e => return (e, name)
    | .error _ => fail why
  let (env, first) ← accept env cert statement (s!"{cert} does not state the certificate that your certify line asks for with the model " ++
    s!"{r.model}. Report this to the tool owner")
  let mut env := env
  let mut names := [first]
  let mut changes := []
  for (area, changed) in t.changes do
    let proof := fn ++ Name.mkSimple s!"changes_{area}"
    if new.contains proof then
      let some (.thmInfo _) := new[proof]? | fail s!"{proof} is no theorem. Report this to the tool owner"
      let allowed := t.over state fun s xs ys => mkApp2 (mkConst ``And) (t.allowed s xs ys) (changed s xs ys)
      let type := lib `Satisfiable #[code, none_ codeType, t.blocks, t.arrays, inputs, meet, allowed, zero, num 0]
      let (e, name) ← accept env proof type (s!"{proof} does not show a call in which the model {r.model} changes {area}. " ++
        "Report this to the tool owner")
      env := e
      names := name :: names
      changes := changes ++ [(area, true)]
    else changes := changes ++ [(area, false)]
  return (env, { kept, changes, works, functions := mkApp3 (mkConst ``List.cons [0]) codeType code (none_ codeType) }, names)
where
  natural : Expr → Option Nat
    | .lit (.natVal n) => some n
    | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
    | .mdata _ e => natural e
    | _ => none

/-- One certify line. The header is read by `writeHeader`. -/
def writeRequest (text : String) : Except String (Request × WriteHeader) := do
  let get ← parts "the request" (← Json.parse text) ["symbol", "model", "header", "code"]
  let .arr #[address, .arr words] := get "code" | throw "the request does not hold the code of the program file"
  let r : Request := {
           symbol := (← (get "symbol").getStr?).toName, model := (← (get "model").getStr?).toName
           interface := get "header", shape := mkConst ``Unit, cases := []
           code := some (← address.getNat?, (← words.mapM (·.getNat?)).toList), scalar := none, reaches := [], widths := none }
  return (r, ← writeHeader r.interface)

/-- The modules that `Gen.Proof` may import from outside the run. `Gen.Types` gets only the first: the author's text is read with it in place. -/
def writeImports : List Name :=
  [`CertiFFI.Card.Entry.CallSafety.Works, `CertiFFI.Card.Entry.CallSafety.WorksRules, `CertiFFI.Card.Entry.CallSafety.WorksWrite] ++ libraryImports ++
  (["LoopArray", "PlatformOutput"].map (`CertiFFI.Card.Entry.CallSafety ++ Name.mkSimple ·))

/-- The author's file is read with the types module in place. Nothing in it may change how that text is read. -/
unsafe def checkTypesEntries (mod : Name) : IO Unit := do
  let file ← findOLean mod
  let (_, consts) ← constantsIn file
  let consts := .ofList consts.toList
  for (data, _) in ← readModuleDataParts (← layers file) do
    for (ext, entries) in data.entries do
      if entries.isEmpty || harmless.contains ext.toString then continue
      if ext == ``Meta.instanceExtension && entries.all (sizeOfOnly consts) then continue
      fail s!"the generated types add something to Lean that could change how your file is read ({ext}). Report this to the tool owner"

/-- What the statements beside the certificate need from the library. -/
def writtenImports : List Name :=
  [`CertiFFI.Card.Entry.CallSafety.Works, `CertiFFI.Card.Entry.CallSafety.WorksCleared, `CertiFFI.Card.Entry.CallSafety.OwnPlan, `CertiFFI.Card.Entry.CallSafety.StepLimit, `CertiFFI.Card.Entry.CallSafety.InterruptedClaim,
   `CertiFFI.Card.Entry.InterruptedTwin]

/-- If the code is loaded with any access plan, it is loaded with the one that `Claim.planOf` makes from the instructions. So the
condition of the interrupted claim on its access plan asks for nothing beyond the certificate. Name of the theorem, its statement (also from
the condition as the claim has it), and its proof from the library. The kernel computes that the instructions have distinct addresses. -/
def ownPlan (functions : Expr) : (Name → Name) × (Expr × (Expr → Expr)) × Expr :=
  let claims := Limits.claims
  let plan := mkConst `CertiFFI.Card.Entry.AccessPlan
  let E := mkConst `CertiFFI.Card.Walk.Region.Env
  let from_ (premise : Expr) : Expr := under mkForall `plan plan fun p => under mkForall `E E fun e =>
    under mkForall `loaded (mkApp3 (mkConst (claims ++ `Loaded)) p e functions) fun _ => premise.instantiate1 e
  let made := mkApp3 (mkConst (claims ++ `Loaded)) (mkApp (mkConst (claims ++ `planOf)) functions) (.bvar 0) functions
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  ((· ++ `own), (from_ made, from_), mkApp2 (mkConst (claims ++ `loaded_own)) functions yes)

/-- `accept` for functions that write a struct: three modules, `Gen.Types`, `Author`, `Gen.Proof`. -/
unsafe def acceptWrites (ns layout : Name) (request : String) : IO Json := do
  let (r, h) ← IO.ofExcept (writeRequest request)
  let (types, author, proof) := (ns ++ `Gen.Types, ns ++ `Author, ns ++ `Gen.Proof)
  -- Also if the generated modules do not import them: otherwise they could define these names themselves.
  let mut imports : Array Import := writtenImports.toArray.map ({ module := · })
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut mine : NameSet := {}
  let mut layoutNames : NameSet := {}
  for (m, inside, outside) in [(types, [], [`CertiFFI.Card.Entry.CallSafety.Works, `Init]), (author, [types], [`Init]), (proof, [types, author], writeImports)] do
    let (imps, consts) ← constants m
    for i in imps do
      if inside.contains i.module then continue
      unless outside.contains i.module do fail s!"the module {m} imports {i.module}, which this tool does not allow there. Report this to the tool owner"
      unless imports.any (·.module == i.module) do imports := imports.push { module := i.module }
    for (n, ci) in consts do
      if new.contains n then fail s!"{n} is declared twice"
      new := new.insert n ci
      if m == author then mine := mine.insert n
      if m == types then layoutNames := layoutNames.insert n
  checkTypesEntries types
  let library ← importModules imports {}
  let env ← library.toKernelEnv.replay new
  -- The types module holds the names of the layout line and the short names of the words, nothing else.
  let short := [`U8, `U16, `U32, `U64]
  let expected := short ++ h.structs.flatMap fun (_, _, s) => (structNames s).map (·.1)
  for n in layoutNames.toList do
    -- Lean adds helpers such as `Buf.len._proof_1`.
    let helper := expected.any fun e => e.isPrefixOf n && e != n && ((n.replacePrefix e .anonymous).components.head!.toString.startsWith "_")
    unless expected.contains n || helper do fail s!"unexpected name {n} in the generated types. Report this to the tool owner"
  for (n, bits) in short.zip [8, 16, 32, 64] do
    if let some ci := new[n]? then
      unless ci.value? == some (mkApp (mkConst ``BitVec) (mkRawNatLit bits)) || ci.value? == some (mkApp (mkConst ``BitVec) (mkNatLit bits)) do
        fail s!"{n} is not BitVec {bits}"
  let some (.defnInfo _) := new[r.model]? | fail s!"{r.model} is not a definition of this run"
  unless mine.contains r.model do fail s!"the model {r.model} is not in the author file"
  -- The author's file cannot use the proof: it does not import it. The model may use the names of the layout line only.
  checkWrittenModel library.toKernelEnv new r.model h
  let (env, written, names) ← acceptWritten env new (ns ++ layout ++ r.symbol) r h
  -- The certificate holds. Every uninterrupted run then has a limit, in a theorem of its own.
  let cert := ns ++ layout ++ r.symbol ++ `certified
  let alwaysName := `PageOneAlways ++ cert
  let (found, env) ← always env alwaysName written.works
  let limit := match found with
    | .ok l => json% { symbol: $(r.symbol.toString), constant: $(l.a), each: $(l.b) }
    | .error why => json% { symbol: $(r.symbol.toString), why: $(why) }
  -- What holds when Linux interrupts the call. Without this theorem the certificate still counts.
  let name := `PageOneInterrupted ++ cert
  let (own, statement, proof) := ownPlan written.functions
  let ready := env.addDeclCore 0 0 (.thmDecl { name := name ++ `own, levelParams := [], type := statement.1, value := proof }) none
  let (env, names, interrupted) ← match ready with
    | .error _ => pure (env, names, json% { symbol: $(r.symbol.toString), why: "the instructions of the function have no access plan of their own" })
    | .ok ready => match ← interruptible ready name written.works (found matches .ok _) (some (own name, statement.2)) with
      | .ok e => pure (e, name :: (name ++ `loaded) :: (name ++ `own) :: names, json% { symbol: $(r.symbol.toString) })
      | .error why => pure (env, names, json% { symbol: $(r.symbol.toString), why: $(why) })
  let (axioms, below) ← IO.ofExcept (axiomsBelow env (alwaysName :: names ++ mine.toList))
  for x in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains x do
      fail s!"the certificate or the author file depend on axiom {x}"
  return .mkObj [("limits", toJson #[limit]), ("interrupted", toJson #[interrupted]), ("certified", r.symbol.toString), ("model", r.model.toString), ("kept", written.kept),
    ("changes", .mkObj (written.changes.map fun (a, b) => (a, toJson b))), ("replayed", new.size), ("constants", below),
    ("axioms", toJson (axioms.map (·.toString)))]

/-! ### The user's text -/

/-- The words of a text, without comments and without the texts in quotes that name a place in a Rust type. A name with its dots is one word. -/
def headerWords (text : String) : Except String (List String) := do
  let mut rest := text.toList
  let mut out : List String := []
  let mut depth := 0
  let part (c : Char) := c.isAlphanum || c == '_' || c == '.' || c == '\'' || c.val > 127 && !"≤∧≥∨¬".contains c
  while !rest.isEmpty do
    match rest with
    | '/' :: '-' :: more => depth := depth + 1; rest := more
    | '-' :: '/' :: more =>
      if depth == 0 then throw "a comment ends in these lines, but begins outside of them. Put each comment on lines of its own"
      depth := depth - 1; rest := more
    | c :: more =>
      if depth > 0 then rest := more
      else if c == '-' && more.head? == some '-' then rest := more.dropWhile (· != '\n')
      else if c == '"' then rest := (more.dropWhile (· != '"')).drop 1
      else if c.isWhitespace then rest := more
      else if part c then
        out := String.ofList (rest.takeWhile part) :: out
        rest := rest.dropWhile part
      else if c == '/' && more.head? == some '\\' then out := "∧" :: out; rest := more.drop 1
      else if c == '<' && more.head? == some '=' then out := "≤" :: out; rest := more.drop 1
      else out := c.toString :: out; rest := more
    | [] => rest := []
  if depth > 0 then throw "a comment begins in these lines, but does not end in them. Put each comment on lines of its own"
  return out.reverse

/-- The struct line and the certify line, written from the request alone. Without `align N` if N is what a struct has by itself. -/
def headerText (layout : Name) (r : Request) (h : WriteHeader) (align : Bool) : List String × List String := Id.run do
  let structs := h.structs.map fun (_, _, s) =>
    ["struct", s.name, "size", toString s.size] ++ (if align then ["align", toString s.align] else []) ++ ["["] ++
      [","].intercalate (s.fields.map fun f => [f.name, ":", f.type] ++ (if f.count == 1 then [] else ["[", toString f.count, "]"]) ++
        ["@", toString f.offset]) ++ ["]"]
  let argument (n : String) : List String := Id.run do
    if let some (_, u, s) := h.structs.find? (·.1 == n) then
      return ["(", n, ":", if u == "read" then "roStruct" else "rwStruct", s.name, "@", s!"x{s.reg}"] ++ (if s.null then ["or", "null"] else []) ++ [")"]
    if let some a := h.arrays.find? (·.name == n) then
      let some (b, _, s) := h.structs[a.block]? | return []
      let field (o : Nat) := s!"{b}.{((s.fields.find? (·.offset == o)).map (·.name)).getD "?"}"
      return ["(", n, ":", if a.use == "read" then "roArray" else "rwArray", s!"U{a.size * 8}", "@", field a.pointer, "length", field a.length, ")"]
    if let some x := h.numbers.find? (·.name == n) then return ["(", n, ":", s!"U{x.bits}", "@", s!"x{x.reg}", ")"]
    return []
  let term : Term → List String
    | .field a f => [s!"{a}.{f}.toNat"] | .number a => [s!"{a}.toNat"] | .const n => [toString n]
  let rec condition : Condition → List String
    | .yes => [] | .and a b => condition a ++ ["∧"] ++ condition b
    | .le x y => term x ++ ["≤"] ++ term y | .lt x y => term x ++ ["<"] ++ term y
  let result := match h.result with | none => ["void"] | some (reg, bits) => [s!"U{bits}", "@", s!"x{reg}"]
  let apart := match h.disjoint with | [] => [] | pairs => "disjoint" :: pairs.flatMap fun (a, b) => [a, b]
  let needs := match h.condition with | .yes => [] | c => "requires" :: condition c
  return (["layout", layout.toString, "from", "image", "using", "AAPCS64"] ++ structs.flatten,
    ["certify", (layout ++ r.symbol).toString] ++ h.order.flatMap argument ++ ["returns"] ++ result ++ apart ++ needs ++
      ["frame", "0", "keeps", "abi", "models", r.model.toString])

/-- The lines that stand in the user's file and not in the file that Lean compiles, one text for each piece without a kept line inside.
All others must be the same, line by line, behind the one line with the import. -/
def headerLines (user author : String) (types : Name) : Except String (List String) := do
  let lines (s : String) := (s.replace "\r\n" "\n").splitOn "\n"
  let fault (what : String) := s!"{what}. This is a fault of the tool, not of your file. Report this to the tool owner"
  let first :: copy := lines author | throw (fault "the file that Lean compiles is empty")
  unless first == s!"import {types}" do throw (fault "the first line of the file that Lean compiles is not as expected")
  let user := lines user
  -- A new line at the end changes nothing.
  let ends (l : List String) := (l.reverse.dropWhile (·.trimAscii.isEmpty)).reverse
  let (all, copy) := (ends user, copy)
  let mut out : List String := []
  let mut inside := false
  for (mine, i) in all.zipIdx do
    let other := (copy[i]?).getD ""
    if mine == other then
      -- An empty line does not end a piece.
      unless mine.trimAscii.isEmpty do inside := false
      continue
    -- A comment behind a header line may stay.
    let rest := other.trimAscii.toString
    let whole := mine.trimAscii.toString
    let (mine, other) := if rest.startsWith "--" && whole.endsWith rest then ((whole.dropEnd rest.length).toString, "") else (mine, other)
    unless other.trimAscii.isEmpty do throw (fault s!"line {i + 1} of your file and of the file that Lean compiles differ")
    out := match inside, out with
      | true, piece :: more => (piece ++ "\n" ++ mine) :: more
      | _, _ => mine :: out
    inside := true
  unless (copy.drop all.length).all (·.trimAscii.isEmpty) do throw (fault "the file that Lean compiles is longer than yours")
  return out.reverse

/-- Does the user's text say what the request says? The tool read the two header lines with a program of its own. Here they are written
once more from the request, and the words are compared. Brackets around comparisons are left out: ≤ and < bind more strongly than ∧. -/
def checkHeader (pieces : List String) (layout : Name) (r : Request) (h : WriteHeader) : Except String (String × String) := do
  -- Each piece must hold words of the header and whole comments. Otherwise the tool could take away the marks of a comment, and text that
  -- the user had put into it would count.
  let words ← pieces.flatMapM fun piece => do
    let words ← headerWords piece
    let lines := (piece.splitOn "\n").filter (!·.trimAscii.isEmpty)
    let comment (line : Option String) := match line.map headerWords with | some (.ok []) => true | _ => false
    if words.isEmpty || comment lines.head? || comment lines.getLast? then throw "the tool left out a comment of your file. This is a fault of the tool, not of your file. Report this to the tool owner"
    return words
  let at_ := (words.findIdx? (· == "certify")).getD words.length
  let (structs, certify) := (words.take at_, words.drop at_)
  let show_ (ws : List String) := " ".intercalate ws
  let bare (ws : List String) :=
    match ws.span (· != "requires") with
    | (before, needs) => before ++ needs.filter fun w => w != "(" && w != ")"
  -- `disjoint a b` and `disjoint b a` say the same.
  let swapped (ws : List String) := match ws.span (· != "disjoint") with
    | (before, d :: a :: b :: more) => before ++ d :: b :: a :: more
    | _ => ws
  -- `from NAME` says where the program comes from and has no part in the claim.
  let source (ws : List String) := ws.set 3 "image"
  let (line, wanted) := headerText layout r h false
  let (aligned, _) := headerText layout r h true
  let byItself := h.structs.all fun (_, _, s) => s.align == (s.fields.map (·.size)).foldl max 1
  unless source structs == aligned || byItself && source structs == line do
    throw s!"the tool read your struct line as `{show_ aligned}`, but your file says `{show_ structs}`. Declare only the struct that the certify line uses"
  unless bare certify == bare wanted || bare certify == swapped (bare wanted) do
    throw s!"the tool read your certify line as `{show_ wanted}`, but your file says `{show_ certify}`"
  return (show_ structs, show_ certify)

/-- Read the user's own file for a function that writes a struct, with the rules that hold for every other form. `user` is the file as the
user wrote it, `author` the one that Lean compiles. The models are inspected as the other forms do it. -/
unsafe def readWrites (user author : System.FilePath) (ns layout : Name) (request : String) : IO Json := do
  let (r, h) ← IO.ofExcept (writeRequest request)
  let types := ns ++ `Gen.Types
  let header ← IO.ofExcept (headerLines (← IO.FS.readFile user) (← IO.FS.readFile author) types)
  let (structs, certify) ← match checkHeader header layout r h with
    | .ok x => pure x
    | .error e => return json% { refused: $e }
  checkTypesEntries types
  let ctx ← load author
  let start := (s!"import {types}\n").utf8ByteSize
  let env ← pristine types
  let cert : Declared := { symbol := layout ++ r.symbol, certify, model := r.model, proof := (0, 0) }
  match ← read env ctx start (some (structs, cert)) with
  | .error e => return located ctx start e
  | .ok reading =>
    unless reading.decls.any fun (n, stx) => n == r.model && !isTheorem stx do
      return json% { refused: $("the model " ++ r.model.toString ++ " is not a definition in your file") }
    let (_, consts) ← constants (ns ++ `Author)
    let out ← inspect ctx start env reading consts
    if (out.getObjVal? "refused").isOk then return out
    return (out.setObjVal! "header" (json% { layout: $structs, certify: $certify }))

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
    | ["read-write", user, author, ns, layout, request] => readWrites user author ns.toName layout.toName request
    | ["accept-write", ns, layout, request] => acceptWrites ns.toName layout.toName request
    | _ => fail "usage: syntax FILE START MODULE | model FILE START NAMESPACE | numbers FILE START NAMESPACE OLEAN | accept NAMESPACE LAYOUT REQUEST"
  catch e => pure (json% { failed: $(e.toString) })
  IO.println out.compress
  return if (out.getObjVal? "failed").isOk || (out.getObjVal? "refused").isOk then 1 else 0

end PageOne

unsafe def main := PageOne.main
