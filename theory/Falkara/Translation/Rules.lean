/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Aesop.BuiltinRules
import Falkara.Cli.Filename
import Falkara.Presentation.Rational
import Falkara.Simulation.MonadicResumption
import Falkara.TranslationRule
import Mathlib.CategoryTheory.Types.Basic

/-!
# Rules

The module lists every rule by which a translator reads the constants of Lean that the theory builds
on: the formers of the types of the core, the structural parts of the categories and the functors
that the theory states its systems by, the structural parts of the terms of a theorem, and the
primitives of a target, each at the number of arguments that an application of its constant takes.

## Implementation Notes

The rules lie in one module, so the list of every constant of Lean that a translator gives a meaning
is audited in one place, and a translator names no constant of Lean but by its rule, wherever the
constant lies, so the module imports modules of the theory of several packages.

A condition on a string, such as a portable filename, reads its argument as a list of characters,
which no rule reads, so the package implements the condition by hand in its module of checks, and
its rule `check` names it beside the functions of Effect that a translator trusts, without a vector.

A list and an array take the same former, as a target writes both as an array.

The arithmetic of the rational numbers holds at `Rat` alone, as the operators of Lean are generic
over their types and a target implements the arithmetic of the rational numbers alone.

The function that a morphism of a concrete category gives is the morphism, applied or not, as a
morphism of the category of types is a function in every target. The morphism of the category of
types that a function gives is a structural part rather than an erasure, so that a target that is
Lean, the round trip of the translator, gives the morphism back wherever the theory makes one.

The accumulating map and the scan of a stream are the combinators of the theory, `Stream'.mapAccum`
and `Stream'.scan`, which Mathlib lacks, and so are the streams in a monad and their combinators,
`MonadicStream`, the resumptions, `Resumption`, which face the final coalgebra of Mathlib, and the
resumptions in a monad, `MonadicResumption`, so the module imports the modules of the theory that
state them, and no other. The prefix of a resumption is structural, as the evaluation of a vector
alone reads it, and no target writes it. The checked quotient of two rational numbers, `Rat.div?`,
is a combinator of the theory as well, as Mathlib divides by 0 and gives 0, while the binary map of
two options is that of Mathlib, `Option.map₂`, which a target implements as the function of its
own that takes both options and a function of two parameters.

The operations of a monad, `pure`, `<$>`, and `>>=`, hold at a monad that is a parameter, as the
theory states every function in a monad for every lawful monad, and at `ReaderT`, the monad by
which the theory states the computations of Effect, at which their vectors compute, and at no other
monad, so the map of the options is never read as the map of a monad. A failure holds at every
monad, as its first argument is the failure rather than the monad.
-/

-- The formers of the types of the core.
translation_rule Rat 0 type rational
translation_rule String 0 type string
translation_rule Bool 0 type boolean
translation_rule PUnit 0 type unit
translation_rule Option 1 type option
translation_rule Array 1 type array
translation_rule List 1 type array
translation_rule Stream' 1 type stream
translation_rule Stream'.Seq 1 type sequence
translation_rule Prod 2 type product
translation_rule Sum 2 type sum
translation_rule ReaderT 3 type reader
translation_rule Except 2 type except
translation_rule Id 1 type identity

-- The structural parts of the categories and the functors.
translation_rule CategoryTheory.Functor 4 structural functor
translation_rule CategoryTheory.Functor.obj 6 structural functorObject
translation_rule CategoryTheory.Functor.map 8 structural functorMap
translation_rule CategoryTheory.Functor.toPrefunctor 5 structural toPrefunctor
translation_rule Prefunctor.obj 6 structural prefunctorObject
translation_rule CategoryTheory.Category 1 structural category
translation_rule CategoryTheory.types 0 structural types
translation_rule CategoryTheory.ofTypeFunctor 3 structural typeFunctor
translation_rule CategoryTheory.Functor.id 2 structural identityFunctor
translation_rule CategoryTheory.CategoryStruct.id 3 structural identityMorphism
translation_rule CategoryTheory.CategoryStruct.comp 7 structural composition
translation_rule Quiver.Hom 4 structural hom
translation_rule TypeCat.Hom 2 structural typeHom
translation_rule Opposite 1 structural opposite
translation_rule Opposite.op 2 structural toOpposite
translation_rule Opposite.unop 2 structural fromOpposite

-- The structural parts of the terms of a theorem.
translation_rule Prod.mk 4 structural pair
translation_rule Prod.fst 3 structural first
translation_rule Prod.snd 3 structural second
translation_rule DFunLike.coe 6 structural coercion
translation_rule DFunLike.coe 5 erase 4
translation_rule CategoryTheory.ConcreteCategory.hom 9 erase 8
translation_rule TypeCat.ofHom 3 structural morphism
translation_rule Stream'.head 2 structural head

-- The primitives of a target.
translation_rule OfNat.ofNat 3 at Rat primitive rationalLiteral
translation_rule Neg.neg 3 at Rat primitive rationalNegate
translation_rule HAdd.hAdd 6 at Rat primitive rationalAdd
translation_rule HSub.hSub 6 at Rat primitive rationalSubtract
translation_rule HMul.hMul 6 at Rat primitive rationalMultiply
translation_rule Option.some 2 primitive optionSome
translation_rule Option.none 1 primitive optionNone
translation_rule Stream'.map 4 primitive streamMap
translation_rule Stream'.Seq.map 4 primitive sequenceMap
translation_rule Stream'.zip 6 primitive streamZip
translation_rule Stream'.cons 3 primitive streamCons
translation_rule Stream'.tail 2 primitive streamTail
translation_rule Stream'.Seq.destruct 2 primitive sequenceDestruct
translation_rule Stream'.const 2 primitive streamConst
translation_rule Stream'.Seq.nil 1 primitive sequenceNil
translation_rule Stream'.Seq.cons 3 primitive sequenceCons
translation_rule Option.map 4 primitive optionMap
translation_rule Stream'.corec' 4 primitive streamUnfold
translation_rule Stream'.Seq.corec 4 primitive sequenceUnfold
translation_rule Sum.getRight? 3 primitive sumGetRight
translation_rule Sum.inr 3 primitive sumRight
translation_rule Sum.inl 3 primitive sumLeft
translation_rule Functor.map 6 at Sum primitive sumMap
translation_rule Stream'.mapAccum 6 primitive streamMapAccum
translation_rule Stream'.scan 5 primitive streamScan

-- The operations of the monad that a function takes as a parameter, and of the model of Effect,
-- at which their vectors compute.
translation_rule Pure.pure 4 at parameter primitive monadPure
translation_rule Functor.map 6 at parameter primitive monadMap
translation_rule Bind.bind 6 at parameter primitive monadBind
translation_rule Pure.pure 4 at ReaderT primitive monadPure
translation_rule Functor.map 6 at ReaderT primitive monadMap
translation_rule Bind.bind 6 at ReaderT primitive monadBind
translation_rule MonadExcept.throw 5 primitive computationFail
translation_rule Option.getD 3 primitive optionGetD

-- The checked quotient of two rational numbers, and the binary map of two options.
translation_rule Rat.div? 2 primitive rationalDivide
translation_rule Option.map₂ 6 primitive optionMap₂

-- The streams in a monad.
translation_rule Falkara.Simulation.MonadicStream 2 type monadicStream
translation_rule Falkara.Simulation.MonadicStream.unfold 6 primitive monadicStreamUnfold
translation_rule Falkara.Simulation.MonadicStream.unfoldOption 6 primitive
  monadicStreamUnfoldOption
translation_rule Falkara.Simulation.MonadicStream.mapAccum 8 primitive monadicStreamMapAccum
translation_rule Falkara.Simulation.MonadicStream.scan 7 primitive monadicStreamScan
translation_rule Falkara.Simulation.MonadicStream.map 6 primitive monadicStreamMap

-- The resumptions, and the resumptions in a monad.
translation_rule Falkara.Simulation.Resumption 2 type resumption
translation_rule Falkara.Simulation.Resumption.corec 5 primitive resumptionUnfold
translation_rule Falkara.Simulation.Resumption.take 4 structural resumptionPrefix
translation_rule Falkara.Simulation.MonadicResumption 3 type monadicResumption
translation_rule Falkara.Simulation.MonadicResumption.unfold 7 primitive monadicResumptionUnfold

-- The conditions that a package implements in its module of checks.
translation_rule Falkara.Cli.isPortableFilename 1 check
translation_rule Falkara.Cli.hasLeadingHyphenMinus 1 check
translation_rule Falkara.Cli.hasTrailingPeriod 1 check
translation_rule Falkara.Cli.isReservedName 1 check
translation_rule Falkara.Cli.isFilename 1 check
