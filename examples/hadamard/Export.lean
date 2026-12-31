import HadamardQuasipoly
import Lean

/-!
Lean Linker index for the local reader. Run from the Lean project after lake build.
The syntax comes from Lean's parenthesized printer. Structures and equations
also retain their source syntax to avoid exposing compiler-generated recursors.
-/

open Lean Elab Command PrettyPrinter HadamardQuasipoly
open Matrix
open scoped Matrix.L2OpNorm RealInnerProductSpace
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.deepTerms true
set_option pp.proofs false

-- Recover the result type of overloaded division before converting to TeX.
private def operation (infos : SubExpr.PosMap Elab.Info) (si : SourceInfo) (k : Name) : String := Id.run do
  if let .synthetic ⟨pos⟩ _ _ := si then
    if let some (.ofTermInfo info) := infos.find? pos then
      let e := info.expr
      if e.isAppOf ``HDiv.hDiv then
        let args := e.getAppArgs
        if (args[2]?.getD e).isConstOf ``Nat then
          return if k == ``Lean.Parser.Term.paren then "Nat.div.paren" else "Nat.div"
  return k.toString

private partial def tree (infos : SubExpr.PosMap Elab.Info) : Syntax → Json
  | .missing => .null
  | .ident _ _ n _ => Json.str n.toString
  | .atom _ t => Json.str t
  | .node si k a => .arr (#[Json.str (operation infos si k)] ++ a.map (tree infos))

private def render (e : Expr) : MetaM Json := do
  let (s, infos) ← delabCore e {} Delaborator.delab
  let t ← parenthesizeCategory `term s
  return tree infos t

run_cmd liftTermElabM do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "../index.tmp" .write
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HadamardQuasipoly).isPrefixOf mod do continue
    let path := mod.toString.replace "." "/" ++ ".lean"
    let lines := (← IO.FS.readFile path).splitOn "\n" |>.toArray
    for c in data.constants do
      let name := privateToUserName c.name
      if name.isInternal || c.isUnsafe || c.isPartial then continue
      let some r ← findDeclarationRanges? c.name | continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "structure"
        | _ => ""
      if kind.isEmpty then continue
      let line := lines[r.selectionRange.pos.line - 1]!
      unless (line.splitOn " ").any (fun w => name.toString.endsWith ("." ++ w)) do continue
      let text := String.intercalate "\n" (lines.extract (r.selectionRange.pos.line - 1) r.range.endPos.line).toList
      let mut parsed := Json.null
      if kind == "structure" || kind == "def" then
        match Parser.runParserCategory env `command text with
        | .ok stx => parsed := tree {} stx
        | .error _ => pure ()
      let sig ← render c.type
      let mut rhs := Json.null
      if let .defnInfo d := c then
        rhs ← render d.value
      let refs := (c.getUsedConstantsAsSet.toList.filter fun n => (`HadamardQuasipoly).isPrefixOf (privateToUserName n)).map fun n => (privateToUserName n).toString
      let row := Json.mkObj [("syntax",parsed),("name",toJson name.toString),("mod",toJson mod.toString),
        ("line",toJson r.selectionRange.pos.line),("end",toJson r.range.endPos.line),
        ("signature",sig),("rhs",rhs),("refs",toJson refs)]
      h.putStrLn row.compress
