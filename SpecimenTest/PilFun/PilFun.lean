-- Import linter from batteries to suppress "missing documentation" linter warnings
import Batteries.Tactic.Lint

import Plausible.Arbitrary
import Plausible.DeriveArbitrary
import Specimen.GeneratorCombinators
import Specimen.ArbitrarySizedSuchThat
import Specimen.DeriveChecker
import Specimen.DeriveConstrainedProducer

open Plausible

namespace SnocList



inductive SnocList (α : Type u)
| lin : SnocList α
| snoc : SnocList α -> α -> SnocList α
deriving Repr, BEq, DecidableEq, Arbitrary

-- prefix:60 "[<]" => SnocList.lin
infixl:60 ":<" => SnocList.snoc


inductive AtIndex {α : Type u} : SnocList α -> Nat -> α -> Prop
| here : AtIndex (sx :< x) 0 x
| there : AtIndex sx n x -> AtIndex (sx :< y) (1 + n) x

end SnocList

namespace PilFun

open SnocList

inductive Ty where | Int' | Bool'
deriving Repr, BEq, DecidableEq, Arbitrary

inductive Lit where
| I : Nat -> Lit
| B : Bool -> Lit
deriving Repr, BEq, DecidableEq, Arbitrary

inductive Mut where
| Mutable
| Immutable
deriving Repr, BEq, DecidableEq, Arbitrary

structure FunSig where
  From : SnocList Ty
  To   : Option Ty
deriving Repr, BEq, DecidableEq, Arbitrary

infix:60 "==>" => FunSig.mk

abbrev Vars := SnocList (Ty × Mut)
abbrev Funs := SnocList FunSig

inductive Expr where
| C : Lit -> Expr
| V : Nat -> Expr
| F : Nat -> SnocList Expr -> Expr
deriving Repr, BEq, Arbitrary

inductive Stmts where
| NewV : Ty -> Mut -> Expr -> Stmts -> Stmts
| NewF : FunSig -> Stmts -> Stmts -> Stmts
| Assign : Nat -> Expr -> Stmts -> Stmts
| If : Expr -> Stmts -> Stmts -> Stmts -> Stmts
| Call : Nat -> SnocList Expr -> Stmts -> Stmts
| Ret : Expr -> Stmts
| Nop : Stmts
deriving Repr, BEq, Arbitrary

inductive WfLit : Lit -> Ty -> Prop
| WfI : WfLit (.I i) .Int'
| WfB : WfLit (.B b) .Bool'

mutual
inductive WfExpr : Funs -> Vars -> Ty -> Expr -> Prop
| WfC : WfLit l t -> WfExpr f v t (.C l)
| WfV (n : Nat) {_ : AtIndex v n (t, m)} : WfExpr f v t (.V n)
| WfF (n : Nat) {_ : AtIndex f n (fr ==> .some to)} :
    WfExprSL f v fr frE -> WfExpr f v to (.F n frE)

inductive WfExprSL : Funs -> Vars -> SnocList Ty -> SnocList Expr -> Prop
| WfLin : WfExprSL f v .lin .lin
| WfSnoc : WfExprSL f v st sx -> WfExpr f v t x -> WfExprSL f v (st :< t) (sx :< x)
end

set_option specimen.autoDeriveDeps true in
set_option specimen.multiOutput true in
-- set_option specimen.textOutput 3 in
set_option match.ignoreUnusedAlts true in
derive_mutual (fun f v => ∃ t e, WfExpr f v t e)

def concat : SnocList (Ty × Mut) -> SnocList Ty -> SnocList (Ty × Mut) :=
  fun sx sy =>
  match sy with
  | .lin => sx
  | sy :< y => (concat sx sy) :< (y, .Immutable)

infix:60 "++" => concat

inductive WfStmts : Funs -> Vars -> Option Ty -> Stmts -> Prop
| WfNewV :
  WfExpr f v ty init ->
  WfStmts f (v :< (ty, m)) retTy cont ->
  WfStmts f v retTy (.NewV ty m init cont)
| WfNewF :
  WfStmts f (v ++ fr) to body -> WfStmts (f :< (fr ==> to)) v retTy cont ->
  WfStmts f v retTy (.NewF (fr ==> to) body cont)
| WfAssign (n : Nat) {_ : AtIndex v n (ty, .Mutable)} :
  WfExpr f v ty newV -> WfStmts f v retTy cont -> WfStmts f v retTy (.Assign n newV cont)
| WfIf : WfExpr f v .Bool' cd -> WfStmts f v .none th -> WfStmts f v .none el ->
  WfStmts f v retTy cont -> WfStmts f v retTy (.If cd th el cont)
| WfCall (n : Nat) {_ : AtIndex f n (fr ==> .none)} :
  WfExprSL f v fr as -> WfStmts f v retTy cont -> WfStmts f v retTy (.Call n as cont)
| WfRet : WfExpr f v retTy e -> WfStmts f v retTy (.Ret e)
| WfNop : WfStmts f v .none .Nop

set_option specimen.autoDeriveDeps true in
set_option specimen.multiOutput true in
set_option match.ignoreUnusedAlts true in
derive_mutual (fun f v => ∃ t s, WfStmts f v t s)

set_option specimen.autoDeriveDeps true in
set_option specimen.multiOutput true in
set_option match.ignoreUnusedAlts true in
derive_mutual (fun f v t => ∃ s, WfStmts f v t s)

#eval ArbitrarySizedSuchThat.printSamples
  (fun s => WfStmts .lin (.lin :< (.Bool', .Immutable) :< (.Int', .Immutable)) (.some .Int') s) 5

end PilFun
