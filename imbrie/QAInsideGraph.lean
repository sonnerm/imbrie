import imbrie.QAInsidePrefix
import imbrie.QAInsideCriterion

/-! # Kernel-checked specialization of the two auxiliary masks

Use fresh names for the specialized declarations. Retain the existing model,
localization definition and every mask-independent dependency. The original
proof terms are used where they still typecheck. The mask calculations have
separate proofs. All generated declarations go through Lean.addDecl. -/

set_option autoImplicit false
open Lean
namespace QAInside
namespace Specialize

structure Work where
  seen : NameSet := {}
  used : NameSet := {}
  todo : Array Name := #[]

def target (n : Name) : Bool := n == ``QPRLT1.maskL || n == ``QPT2Cat.maskFn

def localName (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some idx => (`imbrie).isPrefixOf env.header.moduleNames[idx.toNat]!

/-- Traverse both types and proof bodies. An inductive can depend on a mask
through a constructor field even if its parameters are unchanged. -/
partial def visit (env : Environment) (n : Name) : StateM Work Unit := do
  if (← get).seen.contains n then return
  modify fun w => { w with seen := w.seen.insert n }
  if target n then
    modify fun w => { w with used := w.used.insert n }
    return
  if !localName env n then return
  let some ci := env.find? n | return
  let mut refs := ci.getUsedConstantsAsSet
  if let .inductInfo ind := ci then
    for name in ind.ctors do
      if let some c := env.find? name then
        refs := refs ++ c.type.getUsedConstantsAsSet
  for r in refs do visit env r
  let active := (← get).used
  if refs.toList.any active.contains then
    modify fun w => { w with used := w.used.insert n, todo := w.todo.push n }
    if let .inductInfo ind := ci then
      modify fun w => { w with used := ind.ctors.foldl (fun s x => s.insert x) w.used }

def rename (w : Work) (n : Name) : Name :=
  if n == ``QPRLT1.maskL then ``QAInside.rowMask
  else if n == ``QPT2Cat.maskFn then ``QAInside.classMask
  else if w.used.contains n then `QAInside.Proof ++ n
  else n

partial def adapt (w : Work) (e : Expr) : Expr := e.replace fun e =>
  match e with
  | .const n ls => some (.const (rename w n) ls)
  | .proj n i s => if w.used.contains n then some (.proj (rename w n) i (adapt w s)) else none
  | _ => none

/-- The proofs using the original behavior off the box need a separate
argument. Even these proof terms are specialized, for example because
the domain in the hypothesis of `ptD_of_dom` depends on the formal run. -/
def special (n : Name) : Option Name :=
  if n == ``QULcH0.maskAgree_T1 then some ``QAInside.agrees₁
  else if n == ``QULcH0.maskAgree_T2 then some ``QAInside.agrees₂
  else if n == ``QRCC0.maskFn_eq_maskL then some ``QAInside.agrees
  else if n == ``QUSw.mu_of_maskL then some ``QAInside.inside_of_true
  else if n == ``QRCSP.ptD_of_dom then some ``QAInside.ptD_of_dom
  else if n == ``QAPair.lower_at then some ``QAInside.lower_at
  else if n == ``QASourceAtoms.line then some ``QAInside.line
  else if n == ``QAProtected.Prices.book_floor then some ``QAInside.book_floor
  else if n == ``QUPreLine.prefD_line_soft then some ``QAInside.prefD_line_soft
  else if n == ``QAPair.geo_mask then some ``QAInside.geo_mask
  else none

def checkOne (w : Work) (ci : ConstantInfo) : CoreM Unit := do
  let name := rename w ci.name
  let type := adapt w ci.type
  let all := ci.all.map (rename w)
  match ci with
  | .thmInfo i =>
    let mut value := i.value
    if let some n := special ci.name then
      let .thmInfo patch ← getConstInfo n | throwError "Expected a proof of {n}"
      value := patch.value
    value := adapt w value
    Lean.addDecl (.thmDecl {i with name, type, value, all})
  | .defnInfo i =>
    Lean.addDecl (.defnDecl {i with name, type, value := adapt w i.value, all})
  | .inductInfo i =>
    if i.all != [i.name] then throwError "Unsupported mutual family {i.name}"
    let ctors ← i.ctors.mapM fun c => do
      let ctor ← getConstInfo c
      pure { name := rename w c, type := adapt w ctor.type : Constructor }
    Lean.addDecl (.inductDecl i.levelParams i.numParams [{name, type, ctors}] false)
  | .ctorInfo _ | .recInfo _ => pure ()
  | _ => throwError "Cannot specialize {ci.name}"

def replay (root : Name) : CoreM Unit := do
  let env ← getEnv
  let w := ((visit env root).run {}).2
  for n in w.todo do
    let ci ← getConstInfo n
    try
      withOptions (fun o => o.set `maxHeartbeats 1500000) (checkOne w ci)
    catch ex =>
      throwError "Specializing {n}\n{ex.toMessageData}"

end Specialize
end QAInside

